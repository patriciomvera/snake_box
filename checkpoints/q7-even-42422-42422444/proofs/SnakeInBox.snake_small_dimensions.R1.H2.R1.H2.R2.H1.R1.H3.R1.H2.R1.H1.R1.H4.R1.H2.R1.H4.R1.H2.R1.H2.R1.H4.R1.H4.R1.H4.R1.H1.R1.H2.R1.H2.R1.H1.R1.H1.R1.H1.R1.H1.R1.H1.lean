import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s38313 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506485) (lf 936859780147445834) (lf 155653)) (node (lf 125905424130181) (lf 8486322021404397453352) (lf 125905424130181) (lf 125905424130181)) (node (lf 1468220762757849154) (lf 123159664394326) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 15772442787) (lf 855760899175251980) (lf 15772442787) (lf 15772442787))) (node (node (lf 647185) (lf 3408225) (lf 647185) (lf 647185)) (node (lf 102815948431523) (lf 128654404042796) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 139652607492186) (lf 7449731143) (lf 7449731143)) (node (lf 15772434634) (lf 792724797103849492) (lf 15772434634) (lf 15772434634))) (node (node (lf 100065759912082) (lf 85772107743256) (lf 100065759912082) (lf 100065759912082)) (node (lf 12282405043) (lf 125356405981236) (lf 12282405043) (lf 12282405043)) (node (lf 52232641372183) (lf 9150612001129799385178) (lf 52232641372183) (lf 52232641372183)) (node (lf 958517) (lf 7453340374375221149722) (lf 958517) (lf 958517))) (node (node (lf 87971467575436) (lf 9150638986443679940632) (lf 87971467575436) (lf 87971467575436)) (node (lf 105015911276699) (lf 112162668904506) (lf 105015911276699) (lf 105015911276699)) (node (lf 122060489179290) (lf 118755511042136) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260681) (lf 7453367402570055188518) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409359877) (lf 3326271) (lf 1409359877) (lf 1409359877)) (node (lf 127004935774371) (lf 136350717116456) (lf 127004935774371) (lf 127004935774371)) (node (lf 12175256455500821782594) (lf 139653010145376) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 15369781412) (lf 693631315408535564) (lf 15369781412) (lf 15369781412))) (node (node (lf 5436088337) (lf 3342697) (lf 5436088337) (lf 5436088337)) (node (lf 26941055082509) (lf 8855355984270085161004) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396716465226540220432) (lf 131957099724906) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 69826572574827) (lf 909835981346619412) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 18143619751945) (lf 100065759117336) (lf 18143619751945) (lf 18143619751945)) (node (lf 12148162724) (lf 9371900851529957670964) (lf 12148162724) (lf 12148162724)) (node (lf 9076798002144061571270) (lf 9372063007504822370404) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783975) (lf 7453223284083444187168) (lf 17114783975) (lf 17114783975))) (node (node (lf 53328528777233) (lf 8264952078723155656732) (lf 53328528777233) (lf 53328528777233)) (node (lf 1432213954964668446) (lf 126456320278586) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 105785658228184424664121374) (lf 7010438362724686807048) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3227925) (lf 882798992432857130) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122313) (lf 3342667) (lf 1122313) (lf 1122313)) (node (lf 3288670247) (lf 8412679160297501147176) (lf 3288670247) (lf 3288670247)) (node (lf 1053962173398221003) (lf 117661435084876) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 135255434215590) (lf 7453340366678639755276) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 1812127763) (lf 3482023) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 8634103141776224976940) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 9150611993433217990732) (lf 5839167571) (lf 5839167571)) (node (lf 62129856913457) (lf 7453205264187376533526) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 972865490711134344) (lf 123155503644696) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 855784546461073558) (lf 9150422830154240180278) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526963769369) (lf 114357464334356) (lf 66526963769369) (lf 66526963769369)) (node (lf 2040024) (lf 7969876233336327274528) (lf 2040024) (lf 2040024))) (node (node (lf 2885984291) (lf 139648446742556) (lf 2885984291) (lf 2885984291)) (node (lf 97322144410151951708749891) (lf 9371999934020294885434) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1144037465621446862) (lf 7969741112153366380552) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3490077) (lf 8191246178216592326704) (lf 3490077) (lf 3490077)))) (node (node (node (lf 42334217805837) (lf 3408215) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318121824421) (lf 100067101294636) (lf 97318121824421) (lf 97318121824421)) (node (lf 112713566560397) (lf 136353669906516) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282160193960349040680) (lf 909809593067159572) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 83418980732527781374738436) (lf 3219847) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132503030849705) (lf 9150422829054728552500) (lf 132503030849705) (lf 132503030849705)) (node (lf 46734814781461) (lf 9371981933915436531796) (lf 46734814781461) (lf 46734814781461)) (node (lf 1007699) (lf 7969903249436533407766) (lf 1007699) (lf 1007699))) (node (node (lf 119857237680274) (lf 139648178307096) (lf 119857237680274) (lf 119857237680274)) (node (lf 1405152774043533336) (lf 119858981978166) (lf 1405152774043533336) (lf 1405152774043533336)) (node (lf 1117015867454570648) (lf 972868787232243750) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 17114579134) (lf 7969849213937586257956) (lf 17114579134) (lf 17114579134))) (node (node (lf 55528357437477) (lf 9371972895929856196636) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111747289283) (lf 125358016593996) (lf 117111747289283) (lf 117111747289283)) (node (lf 1013431976446263456) (lf 7674755336560062316552) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3326247) (lf 909831585313407038) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548883) (lf 3227961) (lf 111058057232458) (lf 548883)) (node (lf 8412490009117514285188) (lf 8633913988392851816488) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027736550504854511682) (lf 131955757547606) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 57731139264581) (lf 936825693675880460) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1695889) (lf 3375461) (lf 1695889) (lf 1695889)) (node (lf 837765199746654370) (lf 112161729380396) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 14027448519) (lf 131956428636256) (lf 14027448519) (lf 14027448519)) (node (lf 129207784521898) (lf 972870983906312212) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 117659959222418) (lf 7895963151853741735960) (lf 117659959222418) (lf 117659959222418)) (node (lf 12550856883) (lf 136351522422836) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748119) (lf 9371999951612480929882) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147479) (lf 882790196339834906) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375612447) (lf 92369446043676) (lf 6375612447) (lf 6375612447)) (node (lf 1532077) (lf 125356808634426) (lf 1532077) (lf 1532077)) (node (lf 53332690034775) (lf 6493884492663606050824) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195149) (lf 7969903258232626429990) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 125355600674856) (lf 127005875298467) (lf 127005875298467)) (node (lf 113813212455107) (lf 136354743648356) (lf 113813212455107) (lf 113813212455107)) (node (lf 65428391796839) (lf 7969714092754625363980) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 11879456909) (lf 3457387) (lf 11879456909) (lf 11879456909)) (node (lf 11068532857727317475340) (lf 8486457131592242069548) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 132505178595533) (lf 139654083887216) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826438324327) (lf 999910174259494932) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 5972893717) (lf 9150404799263056248856) (lf 5972893717) (lf 5972893717)) (node (lf 4228309015) (lf 9371954894725486215220) (lf 4228309015) (lf 4228309015)) (node (lf 9076798002144061472918) (lf 9372063008604333998182) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577781943) (lf 747685506053357600) (lf 16577781943) (lf 16577781943))) (node (node (lf 10625756950164884619280) (lf 102265050841116) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 140200551866543) (lf 139650460008506) (lf 140200551866543) (lf 140200551866543)) (node (lf 123710025195727) (lf 7969687068957837836296) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211543) (lf 8191264189316566958122) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1188972293469052932) (lf 3408207) (lf 1188972293469052932) (lf 1188972293469052932)) (node (lf 7046766631) (lf 9150611973642008690728) (lf 7046766631) (lf 7046766631)) (node (lf 44535388921925) (lf 126457528238156) (lf 44535388921925) (lf 44535388921925)) (node (lf 1108012517094375590) (lf 7453367388276404027404) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 14161207443) (lf 3424627) (lf 14161207443) (lf 14161207443)) (node (lf 12819226795) (lf 9150620983040286703660) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 9150639015030982262860) (lf 6107619411) (lf 6107619411)) (node (lf 13577312605488510992432) (lf 7453250300183650320406) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 32437539397651) (lf 131951596797976) (lf 32437539397651) (lf 32437539397651)) (node (lf 1107989974220062870) (lf 117659958689846) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441764505) (lf 972862189759823898) (lf 119311441764505) (lf 119311441764505)) (node (lf 1007675) (lf 8191264183819008819232) (lf 1007675) (lf 1007675))) (node (node (lf 11476967587) (lf 123155772080156) (lf 11476967587) (lf 11476967587)) (node (lf 15235326147) (lf 1753174) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018337) (lf 765686710423339016) (lf 53332690018337) (lf 53332690018337)) (node (lf 3244321) (lf 909823888732012592) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9887797121271134814221) (lf 3391835) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 792726454291169416) (lf 102266124582956) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 114362968260748) (lf 125358687682646) (lf 114362968260748) (lf 114362968260748)) (node (lf 1925227) (lf 909811792090447892) (lf 1925227) (lf 1925227))) (node (node (lf 30238650343447) (lf 3441021) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030800529) (lf 117659824472116) (lf 132503030800529) (lf 132503030800529)) (node (lf 12544308434414017740820) (lf 8412724221582542372950) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 679987) (lf 7010483408616565243930) (lf 679987) (lf 679987))) (node (node (lf 1286173) (lf 8043744270026546003992) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 131953610063926) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 972870986255499306) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195139) (lf 8191264186018032074788) (lf 3195139) (lf 3195139))) (node (node (lf 88253503491431971867082756) (lf 94569274638376) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 117111747289221) (lf 136353133035596) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181475939) (lf 909801898902110216) (lf 7181475939) (lf 7181475939)) (node (lf 3260715) (lf 8191327250706466537534) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 116559507521576) (lf 56628540153895) (lf 56628540153895)) (node (lf 117661570228418) (lf 126458467762266) (lf 117661570228418) (lf 117661570228418)) (node (lf 57731139018789) (lf 76973196083212) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1140957193) (lf 3506533) (lf 1140957193) (lf 1140957193)) (node (lf 1053944579064422562) (lf 128654404042796) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14966972615) (lf 128658162139236) (lf 14966972615) (lf 14966972615)) (node (lf 7315742765) (lf 882809985133166612) (lf 7315742765) (lf 7315742765))) (node (node (lf 1677910037) (lf 94568200896536) (lf 1677910037) (lf 1677910037)) (node (lf 12550824083) (lf 8633995059783214399540) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 9371972933313251541088) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 7969903251635556663322) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228112407) (lf 7895981168451274506268) (lf 4228112407) (lf 4228112407)) (node (lf 1417373) (lf 136351925076026) (lf 1417373) (lf 1417373)) (node (lf 69825498701855) (lf 720650709317615624) (lf 69825498701855) (lf 69825498701855)) (node (lf 3162383) (lf 972868785957175334) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630814725) (lf 3227975) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981128999074) (lf 136350717116456) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 129206375243971) (lf 139653412798566) (lf 129206375243971) (lf 129206375243971)) (node (lf 57731273252903) (lf 7969741114352389636108) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14026940553) (lf 3260783) (lf 14026940553) (lf 14026940553)) (node (lf 11611234469) (lf 9371900847131911159852) (lf 11611234469) (lf 11611234469)) (node (lf 132505178579089) (lf 8634031101774372962380) (lf 132505178579089) (lf 132505178579089)) (node (lf 13503584177088541573222) (lf 118754235842580) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 5972893705) (lf 7822257240352062128152) (lf 5972893705) (lf 5972893705)) (node (lf 93696104730988573316399126) (lf 8855473082258443518004) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 66526426882133) (lf 909801899371872264) (lf 66526426882133) (lf 66526426882133)) (node (lf 66528440295513) (lf 7453277327278972731424) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 123705863905425) (lf 112160655638556) (lf 123705863905425) (lf 123705863905425)) (node (lf 139650796044462) (lf 8412697184591615311930) (lf 139650796044462) (lf 139650796044462)) (node (lf 140202833862863) (lf 7453205256490795139080) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326231) (lf 972870984980430890) (lf 3326231) (lf 3326231)))) (node (node (node (lf 92919001391241) (lf 3293521) (lf 92919001391241) (lf 92919001391241)) (node (lf 57727649128485) (lf 7527082324569524437036) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388872717) (lf 139651667968076) (lf 44535388872717) (lf 44535388872717)) (node (lf 66528037642343) (lf 8191264172823892541452) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 15944596496403) (lf 3252619) (lf 15944596496403) (lf 15944596496403)) (node (lf 62125695672337) (lf 9150666019036560490540) (lf 62125695672337) (lf 62125695672337)) (node (lf 14295916739) (lf 9150548947436481200212) (lf 14295916739) (lf 14295916739)) (node (lf 16174940336) (lf 7453340372176197894166) (lf 16174940336) (lf 16174940336))) (node (node (lf 10404224882845128286226) (lf 116558433779736) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8120623157) (lf 126456051843126) (lf 8120623157) (lf 8120623157)) (node (lf 136904298930389) (lf 909815093914058784) (lf 136904298930389) (lf 136904298930389)) (node (lf 69826975227999) (lf 972865487422292000) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 12013854883) (lf 136349911810076) (lf 12013854883) (lf 12013854883)) (node (lf 14161633475) (lf 1884262) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457315872) (lf 7231979435594699227144) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3195173) (lf 96764406071344) (lf 3195173) (lf 3195173)))) (node (node (node (lf 112710479093893) (lf 3539291) (lf 112710479093893) (lf 112710479093893)) (node (lf 96768365985928) (lf 1409068) (lf 96768365985928) (lf 96768365985928)) (node (lf 5436465227) (lf 136353804124246) (lf 5436465227) (lf 5436465227)) (node (lf 59930564976683) (lf 909815090625380372) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 10256777031044749778962) (lf 3359103) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 1080961229026295952) (lf 126455917625396) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14497259730) (lf 9371972927815693402198) (lf 14497259730) (lf 14497259730)) (node (lf 2023603) (lf 7969732114849716273178) (lf 2023603) (lf 2023603))) (node (node (lf 18143888187405) (lf 8265123213309972791320) (lf 18143888187405) (lf 18143888187405)) (node (lf 11585104751532957909034) (lf 9150503894947532996662) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12765696388194831515674) (lf 972881980969123902) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3293443) (lf 972867686848200740) (lf 3293443) (lf 3293443))) (node (node (lf 99517145063587) (lf 8412490009113151242280) (lf 99517145063587) (lf 99517145063587)) (node (lf 954875284410613892) (lf 123159530176596) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15504023779) (lf 74774173515784) (lf 15504023779) (lf 15504023779)) (node (lf 3522861) (lf 104460987465790) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1597603) (lf 3211583) (lf 1597603) (lf 1597603)) (node (lf 10847144912192706764834) (lf 125355600674856) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1035945575865442498) (lf 125359358771296) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 107598678076771388835266596) (lf 7010456379322219577356) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 2214731785) (lf 3457383) (lf 2214731785) (lf 2214731785)) (node (lf 59926672416811) (lf 7822338316140471222316) (lf 59926672416811) (lf 59926672416811)) (node (lf 62127843434573) (lf 128658296356966) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315693645) (lf 104460584468500) (lf 7315693645) (lf 7315693645))) (node (node (lf 48930482233367) (lf 7822230218754297856024) (lf 48930482233367) (lf 48930482233367)) (node (lf 29140480991253) (lf 8043735278220454035508) (lf 29140480991253) (lf 29140480991253)) (node (lf 135804653068487) (lf 9371981942711529554020) (lf 135804653068487) (lf 135804653068487)) (node (lf 17114800375) (lf 936833391868379162) (lf 17114800375) (lf 17114800375))) (node (node (lf 18144022470681) (lf 9371720694350722990108) (lf 18144022470681) (lf 18144022470681)) (node (lf 69823216705567) (lf 117660227125306) (lf 69823216705567) (lf 69823216705567)) (node (lf 69825364451359) (lf 909801896485748744) (lf 69825364451359) (lf 69825364451359)) (node (lf 3293455) (lf 7453340383171314171946) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074117765) (lf 3162443) (lf 11074117765) (lf 11074117765)) (node (lf 26940786663461) (lf 7896161319033439420456) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314800843) (lf 136355548954736) (lf 129207314800843) (lf 129207314800843)) (node (lf 108203214755541699262988326) (lf 7453277316283856453644) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 7674638256168252833928) (lf 3375473) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390243469) (lf 9150566939844758159404) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080978823360118928) (lf 8855401037858544992332) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 13503584176538450182222) (lf 7453178242589612261398) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 119307817394313) (lf 112160387203096) (lf 119307817394313) (lf 119307817394313)) (node (lf 105015642742935) (lf 9372026952319524274228) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882073) (lf 738667312957390860) (lf 66526426882073) (lf 66526426882073)) (node (lf 13872496543863466164312) (lf 7969849211738563002400) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 123156108116112) (lf 126454307012636) (lf 123156108116112) (lf 123156108116112)) (node (lf 4765294659) (lf 8634103149472806371386) (lf 4765294659) (lf 4765294659)) (node (lf 140202699579599) (lf 6272640657369000624136) (lf 140202699579599) (lf 140202699579599)) (node (lf 3277083) (lf 7453367408067613327408) (lf 3277083) (lf 3277083)))) (node (node (node (lf 92369178402948) (lf 3424597) (lf 92369178402948) (lf 92369178402948)) (node (lf 3288670217) (lf 8633886968994110799916) (lf 3288670217) (lf 3288670217)) (node (lf 12249124496039062568972) (lf 125358553464916) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 62129454227497) (lf 972854492306014220) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 46732801155093) (lf 3449251) (lf 46732801155093) (lf 46732801155093)) (node (lf 1369155862660448272) (lf 9150404814656219037748) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 14430134419) (lf 8634103163766457532500) (lf 14430134419) (lf 14430134419)) (node (lf 974947) (lf 855766399954960406) (lf 974947) (lf 974947))) (node (node (lf 10404369013426501148690) (lf 126454038577176) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 3557105689) (lf 139650191573046) (lf 3557105689) (lf 3557105689)) (node (lf 1117015867454570708) (lf 972867687720615972) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 14093884496544902398014) (lf 7969759141945038684196) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8338730055520019054755) (lf 8634058096983858167836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042021443) (lf 2080894) (lf 55531042021443) (lf 55531042021443)) (node (lf 123709622460577) (lf 855758702970912776) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211559) (lf 7453376422963449479230) (lf 3211559) (lf 3211559)))) (node (node (node (lf 918828891648401540) (lf 3277151) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1342130966025822242) (lf 119858310889516) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 5302214727) (lf 126458467762266) (lf 5302214727) (lf 5302214727)) (node (lf 109412288176133265261609002) (lf 909817289648668692) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 100615582834835) (lf 3506559) (lf 100615582834835) (lf 100615582834835)) (node (lf 3959857203) (lf 139650057355316) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 9372062999808240975958) (lf 1761367) (lf 1761367)) (node (lf 135255098540210) (lf 7969759136447480545306) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1279039888305586188) (lf 9371954879332323426328) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12819325099) (lf 8855464076158700388406) (lf 12819325099) (lf 12819325099)) (node (lf 122610245001371) (lf 972886379418288198) (lf 122610245001371) (lf 122610245001371)) (node (lf 3514795) (lf 7969786164642314584102) (lf 3514795) (lf 3514795))) (node (node (lf 95119098552453) (lf 100066832859176) (lf 95119098552453) (lf 95119098552453)) (node (lf 1026937276964839556) (lf 131955623329876) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15772475619) (lf 738667307118788620) (lf 15772475619) (lf 15772475619)) (node (lf 3260721) (lf 107759522349124) (lf 3260721) (lf 3260721)))))) (node (node (node (node (node (lf 286725) (lf 3522869) (lf 936859780550099018) (lf 286725)) (node (lf 125905692565637) (lf 8633895973994342301736) (lf 125905692565637) (lf 125905692565637)) (node (lf 1468229558850871362) (lf 125358687682646) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 8634112179769926238370) (lf 882782497342128140) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 647199) (lf 3440993) (lf 647199) (lf 647199)) (node (lf 129204227498147) (lf 131952938975276) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 125359358771296) (lf 7449862223) (lf 7449862223)) (node (lf 15772434602) (lf 909818389160312852) (lf 15772434602) (lf 15772434602))) (node (node (lf 117657945956498) (lf 9150287705672744402968) (lf 117657945956498) (lf 117657945956498)) (node (lf 12550840499) (lf 126455917625396) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215151174) (lf 9371972930014716657754) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 7969849208440028119066) (lf 2023543) (lf 2023543))) (node (node (lf 2214846491) (lf 9150666008041444212760) (lf 2214846491) (lf 2214846491)) (node (lf 105015911211163) (lf 116560715481146) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410617757850) (lf 118755511091288) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293449) (lf 882796793409601574) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483101701) (lf 3350935) (lf 2483101701) (lf 2483101701)) (node (lf 100617059377319) (lf 139649252048936) (lf 100617059377319) (lf 100617059377319)) (node (lf 12175328513094859710530) (lf 126459138850916) (lf 12175328513094859710530) (lf 12175328513094859710530)) (node (lf 125909249589412) (lf 6125039685380314759180) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 5436219409) (lf 3359083) (lf 5436219409) (lf 5436219409)) (node (lf 59926672416781) (lf 9150503889449974857772) (lf 59926672416781) (lf 59926672416781)) (node (lf 101553901350691461298487312) (lf 136355146301546) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 69826572574823) (lf 972886377069330452) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214797333) (lf 8412535036313332006936) (lf 2214797333) (lf 2214797333)) (node (lf 1499191) (lf 8634058110177997701172) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 8855491124144743727206) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783959) (lf 7969732118148251156512) (lf 17114783959) (lf 17114783959))) (node (node (lf 10625473221738958618640) (lf 9150395794262824747036) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 11732696719070832541726) (lf 128655343566906) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 105785658228184424395685918) (lf 7453160220494521352200) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3277077) (lf 7453376411968333201450) (lf 3277077) (lf 3277077)))) (node (node (node (lf 9740061028098951421956) (lf 3391821) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 26940786663433) (lf 9150548923247225389096) (lf 26940786663433) (lf 26940786663433)) (node (lf 1053962173263995074) (lf 119860458373196) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 127008761233574) (lf 7969849200743446724620) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 5570256915) (lf 3506545) (lf 5570256915) (lf 5570256915)) (node (lf 11879702695) (lf 8855464070661142249516) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 9371972922318135263308) (lf 6107603027) (lf 6107603027)) (node (lf 62129856716849) (lf 7453223278585886048278) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118757994471560) (lf 125354526933016) (lf 118757994471560) (lf 118757994471560)) (node (lf 1107989974220161190) (lf 1490998) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12691900403601495457816) (lf 118755510910996) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 1040507) (lf 7453376406470775062560) (lf 1040507) (lf 1040507))) (node (node (lf 2886000675) (lf 112160655638556) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 9372062984415078187066) (lf 13356277955) (lf 13356277955)) (node (lf 1144036915530088654) (lf 747672311913824264) (lf 1144036915530088654) (lf 1144036915530088654)) (node (lf 3522845) (lf 7674755358550294872112) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9887652997286160605188) (lf 3490135) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 92919941079177) (lf 7527091331768779194412) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912724033677) (lf 139652204838996) (lf 114912724033677) (lf 114912724033677)) (node (lf 13282196222757368004648) (lf 972859988789870612) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 83418980840614172431630340) (lf 3375485) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97318390276241) (lf 1474612) (lf 97318390276241) (lf 97318390276241)) (node (lf 48933972254741) (lf 8412697199984778100822) (lf 48933972254741) (lf 48933972254741)) (node (lf 1007667) (lf 8191327228716233981974) (lf 1007667) (lf 1007667))) (node (node (lf 119859250954395) (lf 9150503878454858579992) (lf 119859250954395) (lf 119859250954395)) (node (lf 11511308763640348606488) (lf 123157516910646) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 1117015867454554264) (lf 855777395541000234) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 140204243140798) (lf 7453367401470543560740) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 55528894308389) (lf 9150620974244193681436) (lf 55528894308389) (lf 55528894308389)) (node (lf 125907840311491) (lf 126457528238156) (lf 125907840311491) (lf 125907840311491)) (node (lf 123709555343520) (lf 7969903241739952013320) (lf 123709555343520) (lf 123709555343520)) (node (lf 3162411) (lf 909831585716060222) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 548899) (lf 3277113) (lf 999917871512141912) (lf 548899)) (node (lf 8412526037914533249156) (lf 9371783751342576058408) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 127007486173379) (lf 136353804124246) (lf 127007486173379) (lf 127007486173379)) (node (lf 59930162520133) (lf 972854491231715340) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1695919) (lf 3391845) (lf 1695919) (lf 1695919)) (node (lf 1053937981860438178) (lf 116559775957036) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 14966989007) (lf 136354475212896) (lf 14966989007) (lf 14966989007)) (node (lf 7584194667) (lf 909823886718533652) (lf 7584194667) (lf 7584194667))) (node (node (lf 1253401) (lf 8264898033328603856920) (lf 1253401) (lf 1253401)) (node (lf 12282388643) (lf 7822338320538517733428) (lf 12282388643) (lf 12282388643)) (node (lf 122610110881991) (lf 9372026973210245202010) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147447) (lf 7453376403172240179226) (lf 8121147447) (lf 8121147447))) (node (node (lf 2080595991) (lf 92369446043676) (lf 2080595991) (lf 2080595991)) (node (lf 1532061) (lf 126456320278586) (lf 1532061) (lf 1532061)) (node (lf 53332690034767) (lf 7453115184498247565320) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244301) (lf 8191264187117543702566) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 126455112319016) (lf 127005875364007) (lf 127005875364007)) (node (lf 120410416455883) (lf 139653278580836) (lf 120410416455883) (lf 120410416455883)) (node (lf 61029942616135) (lf 7453223273088327909388) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 14026940557) (lf 3162479) (lf 14026940557) (lf 14026940557)) (node (lf 11068532859376786243596) (lf 8634031084182186917932) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 132506252353743) (lf 139654620758136) (lf 132506252353743) (lf 132506252353743)) (node (lf 61030076833871) (lf 111058056986644) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2214797321) (lf 9371765728147973521432) (lf 2214797321) (lf 2214797321)) (node (lf 3691307031) (lf 8634103146174271488052) (lf 3691307031) (lf 3691307031)) (node (lf 9076798001593970114710) (lf 9150666053121420951658) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577650871) (lf 7010528447911373914144) (lf 16577650871) (lf 16577650871))) (node (node (lf 88521223381137) (lf 7822257242551085383708) (lf 88521223381137) (lf 88521223381137)) (node (lf 140200551833775) (lf 9371864826031473524794) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202833862875) (lf 6125039683181291503624) (lf 140202833862875) (lf 140202833862875)) (node (lf 3227927) (lf 909820590197129258) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1188972293469110281) (lf 3178833) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 57727112241161) (lf 9150620980841263448104) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921869) (lf 128656551526476) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454243941) (lf 7453376395475658784780) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 12013756563) (lf 3473779) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 8855491092258906521644) (lf 12819226791) (lf 12819226791)) (node (lf 6107586627) (lf 9371999943915899535436) (lf 6107586627) (lf 6107586627)) (node (lf 13577312604388730732592) (lf 7969759134248457289750) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 50031738724379) (lf 136349643374616) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653868811560468630) (lf 119858981978166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930391) (lf 972862190162477082) (lf 136904298930391) (lf 136904298930391)) (node (lf 1007725) (lf 909815092638990368) (lf 1007725) (lf 1007725))) (node (node (lf 12013838499) (lf 125354795368476) (lf 12013838499) (lf 12013838499)) (node (lf 13624729795) (lf 1785946) (lf 13624729795) (lf 13624729795)) (node (lf 53332689952801) (lf 7453277314084833198088) (lf 53332689952801) (lf 53332689952801)) (node (lf 3277089) (lf 909823889134665776) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9887797121271134789636) (lf 3440987) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 96768366002340) (lf 8043618180232095678508) (lf 96768366002340) (lf 96768366002340)) (node (lf 112713499443340) (lf 126458199326806) (lf 112713499443340) (lf 112713499443340)) (node (lf 61030211084363) (lf 972862187813158932) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 47830836387863) (lf 3473789) (lf 47830836387863) (lf 47830836387863)) (node (lf 797232803100295312) (lf 119858847760436) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12544308436063486509076) (lf 8855446079352376918102) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 111830139851395718072385586) (lf 7453205266386399789082) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 18143888236565) (lf 8265105198911463276568) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576115739) (lf 136351656640566) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765696389844703002698) (lf 909831586185822270) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3227907) (lf 909817291662245924) (lf 3227907) (lf 3227907))) (node (node (lf 88255274378863047984037892) (lf 94569274638376) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311429) (lf 139651667968076) (lf 125907840311429) (lf 125907840311429)) (node (lf 7181492323) (lf 8191327221019652587528) (lf 7181492323) (lf 7181492323)) (node (lf 3309867) (lf 972881980096708670) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 1597573) (lf 1597573)) (node (lf 56628540137507) (lf 117659019165736) (lf 56628540137507) (lf 56628540137507)) (node (lf 126457663250626) (lf 128657491050586) (lf 126457663250626) (lf 126457663250626)) (node (lf 107598678076773038304280644) (lf 7453160222693544607756) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 2214731789) (lf 3359079) (lf 2214731789) (lf 2214731789)) (node (lf 1417261) (lf 131952938975276) (lf 1417261) (lf 1417261)) (node (lf 999913480378728646) (lf 131956697071716) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 7584194661) (lf 909831583300042772) (lf 7584194661) (lf 7584194661))) (node (node (lf 48929945346069) (lf 9150359763266782461976) (lf 48929945346069) (lf 48929945346069)) (node (lf 6863008549520194945170) (lf 8855355988668131672116) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122609976631495) (lf 9371981940512506298464) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798679) (lf 909811794104107034) (lf 7986798679) (lf 7986798679))) (node (node (lf 6375596055) (lf 8043555121041219354652) (lf 6375596055) (lf 6375596055)) (node (lf 102266662387868) (lf 139650460008506) (lf 102266662387868) (lf 102266662387868)) (node (lf 52232909938767) (lf 747672307484491784) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211535) (lf 91266847932454) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9463472261) (lf 3260743) (lf 9463472261) (lf 9463472261)) (node (lf 1035927981531660455) (lf 139649252048936) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 129207314784459) (lf 131957099724906) (lf 129207314784459) (lf 129207314784459)) (node (lf 61029808136231) (lf 747674510937079820) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11879587985) (lf 3285391) (lf 11879587985) (lf 11879587985)) (node (lf 95119232770189) (lf 8634040091381441675308) (lf 95119232770189) (lf 95119232770189)) (node (lf 132506252353681) (lf 8855392030659290234956) (lf 132506252353681) (lf 132506252353681)) (node (lf 13503521126143666995278) (lf 118754638495764) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 88520954929289) (lf 8633913979596758794264) (lf 88520954929289) (lf 88520954929289)) (node (lf 105015642841255) (lf 9150620987438333214772) (lf 105015642841255) (lf 105015642841255)) (node (lf 48934106603545) (lf 909801899774525448) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147497) (lf 7969786161343779700768) (lf 8121147497) (lf 8121147497))) (node (node (lf 88521156264080) (lf 116558702215196) (lf 88521156264080) (lf 88521156264080)) (node (lf 139650796011694) (lf 8634058113476532584506) (lf 139650796011694) (lf 139650796011694)) (node (lf 122610245099727) (lf 7969714090555602108424) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162395) (lf 972870985383084074) (lf 3162395) (lf 3162395)))) (node (node (node (lf 756688309946753156) (lf 3342673) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 2751766537) (lf 7822230229749414133804) (lf 2751766537) (lf 2751766537)) (node (lf 59928551661581) (lf 117661971955796) (lf 59928551661581) (lf 59928551661581)) (node (lf 62129454243881) (lf 909804097522712588) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 46731190509587) (lf 3375481) (lf 46731190509587) (lf 46731190509587)) (node (lf 1369121227708629008) (lf 9372026947921477763116) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 14295916691) (lf 8412724220483030745172) (lf 14295916691) (lf 14295916691)) (node (lf 16174940336) (lf 7969849206241004863510) (lf 16174940336) (lf 16174940336))) (node (node (lf 10404368998033204142098) (lf 117657945423896) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3691323417) (lf 128655075131446) (lf 3691323417) (lf 3691323417)) (node (lf 123709622493337) (lf 936836691678330912) (lf 123709622493337) (lf 123709622493337)) (node (lf 69826438225983) (lf 972865487824945184) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 15235080355) (lf 8043735265026314502172) (lf 15235080355) (lf 15235080355)) (node (lf 15235375299) (lf 1917034) (lf 15235375299) (lf 15235375299)) (node (lf 123710025179345) (lf 7453340364479616499720) (lf 123710025179345) (lf 123710025179345)) (node (lf 3227941) (lf 7453367415764194721854) (lf 3227941) (lf 3227941)))) (node (node (node (lf 112711552835717) (lf 3162463) (lf 112711552835717) (lf 112711552835717)) (node (lf 1400875) (lf 112161729380396) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 139652339056726) (lf 5436465223) (lf 5436465223)) (node (lf 61030076604459) (lf 972865486348091412) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10256777044238889312274) (lf 3383707) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 1080961228892078224) (lf 128654940913716) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 118761551708356) (lf 9150621006130030886998) (lf 118761551708356) (lf 118761551708356)) (node (lf 1859795) (lf 7453232287984164061210) (lf 1859795) (lf 1859795))) (node (node (lf 1279039888305635348) (lf 8634058094784834912280) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11585104751532957909018) (lf 9371864823832450269238) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825607806998102042) (lf 972881981371777086) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3318163) (lf 7453250308979743342630) (lf 3318163) (lf 3318163))) (node (node (lf 125905424130211) (lf 8633850937998068514856) (lf 125905424130211) (lf 125905424130211)) (node (lf 1026932878448541828) (lf 125358553464916) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15772459235) (lf 675616911396077580) (lf 15772459235) (lf 15772459235)) (node (lf 3178801) (lf 891820485338775620) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 106663500726404) (lf 3244351) (lf 106663500726404) (lf 106663500726404)) (node (lf 1324114369164148775) (lf 126455112319016) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 1663051) (lf 126458870415456) (lf 1663051) (lf 1663051)) (node (lf 107598678076773038304034852) (lf 7453178237092054122508) (lf 107598678076773038304034852) (lf 107598678076773038304034852))) (node (node (lf 3288473609) (lf 3178857) (lf 3288473609) (lf 3288473609)) (node (lf 24741897609229) (lf 8412634126500250615852) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192783) (lf 131956831289446) (lf 62128917192783) (lf 62128917192783)) (node (lf 7315693613) (lf 104460987121684) (lf 7315693613) (lf 7315693613))) (node (node (lf 1677910025) (lf 8043591147639215128600) (lf 1677910025) (lf 1677910025)) (node (lf 3557072917) (lf 8412670159695316156468) (lf 3557072917) (lf 3557072917)) (node (lf 122609976533143) (lf 8855491123045232099428) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130791) (lf 8191327230915257237530) (lf 16712130791) (lf 16712130791))) (node (node (lf 53328528793629) (lf 98966515908636) (lf 53328528793629) (lf 53328528793629)) (node (lf 1432179320012849182) (lf 119859250413626) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 69825364418639) (lf 972852292208459784) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326223) (lf 7969849217236121141290) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221601413) (lf 3195211) (lf 13221601413) (lf 13221601413)) (node (lf 2751782949) (lf 8265096200508301541416) (lf 2751782949) (lf 2751782949)) (node (lf 129207314768067) (lf 139654083887216) (lf 129207314768067) (lf 129207314768067)) (node (lf 127008828350631) (lf 7969786150348663422988) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1204243) (lf 3408241) (lf 1204243) (lf 1204243)) (node (lf 11879686285) (lf 8412724198492798189612) (lf 11879686285) (lf 11879686285)) (node (lf 1080987069898670224) (lf 8486529206778466173004) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1974385) (lf 7969687076654419230742) (lf 1974385) (lf 1974385))) (node (node (lf 87971199107208) (lf 116558433779736) (lf 87971199107208) (lf 87971199107208)) (node (lf 135802505322663) (lf 9372062981116543303732) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526963769429) (lf 855760903269236748) (lf 66526963769429) (lf 66526963769429)) (node (lf 2040054) (lf 8191210140623480274976) (lf 2040054) (lf 2040054))) (node (node (lf 123156108083344) (lf 128653330300956) (lf 123156108083344) (lf 123156108083344)) (node (lf 5033730115) (lf 8855464078357723643962) (lf 5033730115) (lf 5033730115)) (node (lf 1008928926708973774) (lf 6494001586253917896712) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3293467) (lf 7969876242132420296752) (lf 3293467) (lf 3293467)))) (node (node (node (lf 92369178460297) (lf 3490133) (lf 92369178460297) (lf 92369178460297)) (node (lf 7046832169) (lf 8855247897879028072492) (lf 7046832169) (lf 7046832169)) (node (lf 12249124497688531337228) (lf 126458065109076) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 66527500738601) (lf 972854492708667404) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 46731190509573) (lf 3473785) (lf 46731190509573) (lf 46731190509573)) (node (lf 11216124826914660876304) (lf 102266661453876) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14698569923) (lf 8855464092651374805076) (lf 14698569923) (lf 14698569923)) (node (lf 974931) (lf 7453367393773962166294) (lf 974931) (lf 974931))) (node (node (lf 120407060603027) (lf 128653061865496) (lf 120407060603027) (lf 120407060603027)) (node (lf 8120606761) (lf 112162400469046) (lf 8120606761) (lf 8120606761)) (node (lf 1008925627905638552) (lf 792724801734443046) (lf 1008925627905638552) (lf 1008925627905638552)) (node (lf 17114775774) (lf 7453277329477995986980) (lf 17114775774) (lf 17114775774))) (node (node (lf 1351717) (lf 8412724189696705167388) (lf 1351717) (lf 1351717)) (node (lf 55531042086981) (lf 116561923440716) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709958062288) (lf 7453367386077380771848) (lf 123709958062288) (lf 123709958062288)) (node (lf 3227943) (lf 7674755366246876266558) (lf 3227943) (lf 3227943)))) (node (node (node (lf 918828892453732493) (lf 3293535) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1342130966965354539) (lf 123156845821996) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 6375989323) (lf 128657491050586) (lf 6375989323) (lf 6375989323)) (node (lf 109412288176133265261412394) (lf 936838887815544852) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 118207768879251) (lf 3539327) (lf 118207768879251) (lf 118207768879251)) (node (lf 3557187619) (lf 112162266251316) (lf 3557187619) (lf 3557187619)) (node (lf 52232775721031) (lf 8412724223781565628506) (lf 52232775721031) (lf 52232775721031)) (node (lf 991349) (lf 7453277323980437848090) (lf 991349) (lf 991349))) (node (node (lf 88521223397517) (lf 9150611964845915668504) (lf 88521223397517) (lf 88521223397517)) (node (lf 12819325083) (lf 8855473083357955145782) (lf 12819325083) (lf 12819325083)) (node (lf 120410684874907) (lf 936859781019861066) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 792724800862027814) (lf 3178761) (lf 3178761))) (node (node (lf 125905692598437) (lf 100066832859176) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630279) (lf 136353669906516) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 747674506507747340) (lf 15504007363) (lf 15504007363)) (node (lf 3309873) (lf 909835983359918150) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 548869) (lf 3408183) (lf 8191327257303536304202) (lf 548869)) (node (lf 125906229436549) (lf 9150404808059149271080) (lf 125906229436549) (lf 125906229436549)) (node (lf 1468229559387742274) (lf 126458199326806) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 1876069) (lf 891789696731086860) (lf 1876069) (lf 1876069))) (node (node (lf 148439304486928) (lf 3490145) (lf 148439304486928) (lf 148439304486928)) (node (lf 129205167055019) (lf 136350985551916) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644900102929465414) (lf 126458870415456) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772237994) (lf 91266444738580) (lf 15772237994) (lf 15772237994))) (node (node (lf 963870386017198226) (lf 92369177608216) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12148170915) (lf 128654940913716) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151126) (lf 9371981937213971415130) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523817079) (lf 8191210137324945391642) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214846487) (lf 9372062965723380514840) (lf 2214846487) (lf 2214846487)) (node (lf 855786745484361882) (lf 119859250413626) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999919527894007962) (lf 630578715964833800) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326217) (lf 7453376409769309945894) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630585349) (lf 3547567) (lf 4630585349) (lf 4630585349)) (node (lf 127005338443943) (lf 112161460944936) (lf 127005338443943) (lf 127005338443943)) (node (lf 12175328519692063703115) (lf 128658162139236) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 15369535652) (lf 7010483400919983849484) (lf 15369535652) (lf 15369535652))) (node (node (lf 9731940489) (lf 3391851) (lf 9731940489) (lf 9731940489)) (node (lf 11068532859376786292772) (lf 9371864818334892130348) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12396716473473078771728) (lf 139653681234026) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 62129856897103) (lf 936859778536783892) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1677893641) (lf 8486322012608304431128) (lf 1677893641) (lf 1677893641)) (node (lf 3691405351) (lf 9150566944242804670516) (lf 3691405351) (lf 3691405351)) (node (lf 9076798002144061571222) (lf 9150639029324633423974) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17114783927) (lf 6494001599448057430048) (lf 17114783927) (lf 17114783927))) (node (node (lf 87046200935750735069642768) (lf 100066027552796) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015911309487) (lf 131953878499386) (lf 105015911309487) (lf 105015911309487)) (node (lf 105785658223678075989245982) (lf 7969669054559328321544) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3293461) (lf 7674755355251759988778) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1188963496839159812) (lf 3457357) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 57727649128487) (lf 8412724196293774934056) (lf 57727649128487) (lf 57727649128487)) (node (lf 1053962173398212802) (lf 123158993305676) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1108012517094375590) (lf 8191210129628363997196) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 10403111059) (lf 3359091) (lf 10403111059) (lf 10403111059)) (node (lf 12819243183) (lf 9150611975841031946284) (lf 12819243183) (lf 12819243183)) (node (lf 5704933443) (lf 9150621000632472748108) (lf 5704933443) (lf 5704933443)) (node (lf 62129454063665) (lf 7969732112650693017622) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1269787) (lf 126454038577176) (lf 1269787) (lf 1269787)) (node (lf 1107989974220161174) (lf 112162400469046) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 123709622509781) (lf 909811794976522266) (lf 123709622509781) (lf 123709622509781)) (node (lf 1007723) (lf 7674755349754201849888) (lf 1007723) (lf 1007723))) (node (node (lf 6644097059) (lf 116558702215196) (lf 6644097059) (lf 6644097059)) (node (lf 13624713411) (lf 1671244) (lf 13624713411) (lf 13624713411)) (node (lf 1843297) (lf 747672312316477448) (lf 1843297) (lf 1843297)) (node (lf 3178785) (lf 7969903263730184568880) (lf 3178785) (lf 3178785)))) (node (node (node (lf 9887797112474236461060) (lf 3277145) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 97318121824393) (lf 8412535047308448284716) (lf 97318121824393) (lf 97318121824393)) (node (lf 114362968260804) (lf 119861129461846) (lf 114362968260804) (lf 114362968260804)) (node (lf 13282196226605860044840) (lf 747682203089190932) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 83418980840616371454885892) (lf 3391869) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 132503030833321) (lf 112162266251316) (lf 132503030833321) (lf 132503030833321)) (node (lf 12544308436063486623812) (lf 8855419057754612645974) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 811091) (lf 972859989864153110) (lf 811091) (lf 811091))) (node (node (lf 981886983818403986) (lf 8043735262827291246616) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1405189058061467672) (lf 125356540198966) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 1794139) (lf 909820591069544490) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 7674755351953225105444) (lf 3162371) (lf 3162371))) (node (node (lf 55528894341157) (lf 9371981903129110954012) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182403) (lf 128656551526476) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859683) (lf 8191264170624869285896) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 8191291221909447508030) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1161964990027153412) (lf 3359035) (lf 999917871914795096) (lf 1161964990027153412)) (node (lf 8412526040113556504708) (lf 1376296) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127008023044291) (lf 139652339056726) (lf 127008023044291) (lf 127008023044291)) (node (lf 59930162520101) (lf 999876089398591500) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 13825851536) (lf 3424613) (lf 13825851536) (lf 13825851536)) (node (lf 1053944579064430763) (lf 125355869110316) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 13893198023) (lf 139653010145376) (lf 13893198023) (lf 13893198023)) (node (lf 7315742821) (lf 972874282441244692) (lf 7315742821) (lf 7315742821))) (node (node (lf 18143619768341) (lf 9150341748868272947224) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388627) (lf 8412634130898297126964) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881943) (lf 9372063002007264231514) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800679) (lf 7969885237237047148570) (lf 8523800679) (lf 8523800679))) (node (node (lf 4228112411) (lf 8633832917002489233436) (lf 4228112411) (lf 4228112411)) (node (lf 1482925) (lf 128655343566906) (lf 1482925) (lf 1482925)) (node (lf 69825498701915) (lf 630578721601978376) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260685) (lf 909818391173873702) (lf 3260685) (lf 3260685)))) (node (node (node (lf 2483200005) (lf 3162439) (lf 2483200005) (lf 2483200005)) (node (lf 819750800968704162) (lf 128654135607336) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 129206509478091) (lf 128658296356966) (lf 129206509478091) (lf 129206509478091)) (node (lf 61029942616103) (lf 6494001588452941152268) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 10805715081) (lf 3211631) (lf 10805715081) (lf 10805715081)) (node (lf 97318390292645) (lf 8855392013067104190508) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353741) (lf 8412670172889455689804) (lf 132506252353741) (lf 132506252353741)) (node (lf 69826438324303) (lf 972891874627551252) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 48930482233353) (lf 102264782405656) (lf 48930482233353) (lf 48930482233353)) (node (lf 7986405415) (lf 9150611980239078457396) (lf 7986405415) (lf 7986405415)) (node (lf 1777753) (lf 9372063010803357253738) (lf 1777753) (lf 1777753)) (node (lf 9372063017957162926262) (lf 7453250305681208459296) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 123705863938201) (lf 9371783744745506291740) (lf 123705863938201) (lf 123705863938201)) (node (lf 105015844192430) (lf 8412670162993851039802) (lf 105015844192430) (lf 105015844192430)) (node (lf 123710025162959) (lf 6493974564656153624584) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277079) (lf 909820590599782442) (lf 3277079) (lf 3277079)))) (node (node (node (lf 92918464454789) (lf 3211601) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288670245) (lf 9150666016837537234984) (lf 3288670245) (lf 3288670245)) (node (lf 42336231399437) (lf 131955086458956) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500755045) (lf 7674755338759085572108) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 14161240211) (lf 3506547) (lf 14161240211) (lf 14161240211)) (node (lf 1450033) (lf 9150638997438796218412) (lf 1450033) (lf 1450033)) (node (lf 14430150867) (lf 9372062994310682837068) (lf 14430150867) (lf 14430150867)) (node (lf 1974480) (lf 7453277321781414592534) (lf 1974480) (lf 1974480))) (node (node (lf 32437673615379) (lf 139648178307096) (lf 32437673615379) (lf 32437673615379)) (node (lf 3691421737) (lf 123157516910646) (lf 3691421737) (lf 3691421737)) (node (lf 123709622509721) (lf 855771897982861344) (lf 123709622509721) (lf 123709622509721)) (node (lf 208915397509228) (lf 909815093041643552) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 15235063971) (lf 126454307012636) (lf 15235063971) (lf 15235063971)) (node (lf 14161600707) (lf 1835104) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 7969786148149640167432) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293473) (lf 8191327243009885143088) (lf 3293473) (lf 3293473)))) (node (node (node (lf 112710479126669) (lf 3473755) (lf 112710479126669) (lf 112710479126669)) (node (lf 92919873962120) (lf 9150422824656682041388) (lf 92919873962120) (lf 92919873962120)) (node (lf 114362968211596) (lf 128657222615126) (lf 114362968211596) (lf 114362968211596)) (node (lf 61030211084331) (lf 747685501624123412) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 47832447000599) (lf 3506557) (lf 47832447000599) (lf 47832447000599)) (node (lf 1080961229026328744) (lf 123157382692916) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 119311307530437) (lf 9150593984532266614870) (lf 119311307530437) (lf 119311307530437)) (node (lf 2023651) (lf 7969714100451206758426) (lf 2023651) (lf 2023651))) (node (node (lf 18143888236557) (lf 9150548914451132366872) (lf 18143888236557) (lf 18143888236557)) (node (lf 34638576050203) (lf 139650191573046) (lf 34638576050203) (lf 34638576050203)) (node (lf 12765696389844703002650) (lf 909831586588475454) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3252619) (lf 909817292064899108) (lf 3252619) (lf 3252619))) (node (node (lf 88255274414891845003001860) (lf 7527046293573482151976) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377182341) (lf 117661971955796) (lf 125908377182341) (lf 125908377182341)) (node (lf 6913024067) (lf 972852293282758664) (lf 6913024067) (lf 6913024067)) (node (lf 3375405) (lf 972881980499361854) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1335443) (lf 3522875) (lf 1335443) (lf 1335443)) (node (lf 1324087979945549858) (lf 119858042454056) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 126458200121538) (lf 136354072559706) (lf 126458200121538) (lf 126458200121538)) (node (lf 107598678076773038304280612) (lf 7969669056758351577100) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 3288473613) (lf 3408231) (lf 3288473613) (lf 3288473613)) (node (lf 26941055131685) (lf 136350985551916) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 136354743648356) (lf 1712209) (lf 1712209)) (node (lf 7584194637) (lf 972881979022753812) (lf 7584194637) (lf 7584194637))) (node (node (lf 18143619768329) (lf 6862999526919656341528) (lf 18143619768329) (lf 18143619768329)) (node (lf 1482805) (lf 9150503893848021368884) (lf 1482805) (lf 1482805)) (node (lf 122609976631447) (lf 9372026976508780085344) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986798647) (lf 909811794506760218) (lf 7986798647) (lf 7986798647))) (node (node (lf 6375858207) (lf 8412490002516081475612) (lf 6375858207) (lf 6375858207)) (node (lf 1564735) (lf 112162668904506) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 792708304429285384) (lf 69825364451415) (lf 69825364451415)) (node (lf 3244303) (lf 7453277332776530870314) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11074084997) (lf 3293511) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981531652258) (lf 8633995053186144632872) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410416439491) (lf 136355146301546) (lf 120410416439491) (lf 120410416439491)) (node (lf 108203214782563847118798918) (lf 7453250294686092181516) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 14027071633) (lf 3309935) (lf 14027071633) (lf 14027071633)) (node (lf 11611234445) (lf 8855401020266358947884) (lf 11611234445) (lf 11611234445)) (node (lf 1080987069898670284) (lf 9150539935839179931724) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 13503584177088541573198) (lf 7382827028) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 119307817394327) (lf 9150422813661565763608) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015642841239) (lf 8855491096656953032756) (lf 105015642841239) (lf 105015642841239)) (node (lf 66526963769431) (lf 76973665845260) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147481) (lf 792721502327144480) (lf 8121147481) (lf 8121147481))) (node (node (lf 1008894837687255184) (lf 117658213859356) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1144019321196298414) (lf 9150566947541339553850) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 140202699612375) (lf 720650714149552136) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195163) (lf 7453340386469849055280) (lf 3195163) (lf 3195163)))) (node (node (node (lf 83572548509828) (lf 3375445) (lf 83572548509828) (lf 83572548509828)) (node (lf 7046766629) (lf 7896017206044386557996) (lf 7046766629) (lf 7046766629)) (node (lf 12249124497688531386436) (lf 119860995244116) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 66527500754985) (lf 909804097925365772) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 29139004497941) (lf 3408249) (lf 29139004497941) (lf 29139004497941)) (node (lf 1369155862660481064) (lf 100067638165556) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 14698602707) (lf 8855446078252865290324) (lf 14698602707) (lf 14698602707)) (node (lf 16174940336) (lf 8191210135125922136086) (lf 16174940336) (lf 16174940336))) (node (node (lf 10404369013426501156891) (lf 123155503644696) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 8120623145) (lf 131953610063926) (lf 8120623145) (lf 8120623145)) (node (lf 136903762026649) (lf 909817292534661156) (lf 136903762026649) (lf 136903762026649)) (node (lf 14093884496544902529118) (lf 7453232293481722200100) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013887651) (lf 9150539909450900865052) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 1966192) (lf 1613893) (lf 1613893)) (node (lf 123710025179297) (lf 7969849198544423469064) (lf 123710025179297) (lf 123710025179297)) (node (lf 3309861) (lf 882809987549134910) (lf 3309861) (lf 3309861)))) (node (node (node (lf 774704907479523460) (lf 3211615) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 58827831877675) (lf 116559775957036) (lf 58827831877675) (lf 58827831877675)) (node (lf 6376005711) (lf 123159932829786) (lf 6376005711) (lf 6376005711)) (node (lf 58830516477995) (lf 882795691481792532) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 10256777044239291973655) (lf 3408255) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 1466419) (lf 131953475846196) (lf 1466419) (lf 1466419)) (node (lf 14295908548) (lf 9371981935014948159574) (lf 14295908548) (lf 14295908548)) (node (lf 1859763) (lf 7969741122048971030554) (lf 1859763) (lf 1859763))) (node (node (lf 1279039888305635340) (lf 9150566928849641881624) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11585104751532957843482) (lf 8486466144289054965814) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 122610245066955) (lf 104461859881022) (lf 122610245066955) (lf 122610245066955)) (node (lf 3350935) (lf 765703203097755686) (lf 3350935) (lf 3350935))) (node (node (lf 125905692565667) (lf 98967321215016) (lf 125905692565667) (lf 125905692565667)) (node (lf 1026937276495052932) (lf 126458065109076) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369789635) (lf 693631310173995020) (lf 15369789635) (lf 15369789635)) (node (lf 3211569) (lf 936856481612562500) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1089541) (lf 3277119) (lf 1089541) (lf 1089541)) (node (lf 1324114369164140578) (lf 128654135607336) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 50033081294923) (lf 128657893703776) (lf 50033081294923) (lf 50033081294923)) (node (lf 125909316706469) (lf 7674539165976971395084) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5435957257) (lf 3228009) (lf 5435957257) (lf 5435957257)) (node (lf 59926403964965) (lf 8486421102795223040044) (lf 59926403964965) (lf 59926403964965)) (node (lf 62128917192781) (lf 136354877866086) (lf 62128917192781) (lf 62128917192781)) (node (lf 7315497005) (lf 909834881834975252) (lf 7315497005) (lf 7315497005))) (node (node (lf 48929945346057) (lf 9150395792063801491480) (lf 48929945346057) (lf 48929945346057)) (node (lf 11363716796102272647188) (lf 8486457135990288580660) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135804653068439) (lf 9150639028225121796196) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130775) (lf 972862188887408666) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888220177) (lf 98966515908636) (lf 18143888220177) (lf 18143888220177)) (node (lf 1432213954964701238) (lf 123157785346106) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 69825364418591) (lf 74773770174472) (lf 69825364418591) (lf 69825364418591)) (node (lf 3178773) (lf 855777395071238186) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221798021) (lf 3244363) (lf 13221798021) (lf 13221798021)) (node (lf 22542605918217) (lf 9150539916047970631720) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982156300482) (lf 139654620758136) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 135805189808295) (lf 792710507210866700) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1543675923) (lf 3441009) (lf 1543675923) (lf 1543675923)) (node (lf 11611185293) (lf 9371954890327439704108) (lf 11611185293) (lf 11611185293)) (node (lf 1080987069898653840) (lf 8634103159368411021388) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 62129856946281) (lf 8191048005539336503318) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 118757994471574) (lf 117657945423896) (lf 118757994471574) (lf 118757994471574)) (node (lf 135802505322647) (lf 102266795671606) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287332377) (lf 909804098395127820) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712122584) (lf 855771897110446112) (lf 16712122584) (lf 16712122584))) (node (node (lf 1335331) (lf 131951865233436) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 9371972912422530613306) (lf 5033746499) (lf 5033746499)) (node (lf 1144037465621479638) (lf 7010510420318724866056) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3375389) (lf 7453376415266868084784) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1155085) (lf 3539285) (lf 1155085) (lf 1155085)) (node (lf 57727649128457) (lf 9150395803058917769260) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912724082885) (lf 128657088397396) (lf 114912724082885) (lf 114912724082885)) (node (lf 66528037642281) (lf 720658405899026452) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 46732801187861) (lf 3506553) (lf 46732801187861) (lf 46732801187861)) (node (lf 97318524526761) (lf 7822257255745224917044) (lf 97318524526761) (lf 97318524526761)) (node (lf 14698569875) (lf 9371972926716181774420) (lf 14698569875) (lf 14698569875)) (node (lf 974899) (lf 882787997316579350) (lf 974899) (lf 974899))) (node (node (lf 120409073868947) (lf 131951596797976) (lf 120409073868947) (lf 120409073868947)) (node (lf 8120606745) (lf 116560447045686) (lf 8120606745) (lf 8120606745)) (node (lf 9150593986187843240088) (lf 909818392046288934) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 17114775742) (lf 7969786163542802956324) (lf 17114775742) (lf 17114775742))) (node (node (lf 29139809902627) (lf 8634085118581622439964) (lf 29139809902627) (lf 29139809902627)) (node (lf 55531042021381) (lf 117661435084876) (lf 55531042021381) (lf 55531042021381)) (node (lf 123709958062240) (lf 7453376393276635529224) (lf 123709958062240) (lf 123709958062240)) (node (lf 3260711) (lf 7969903271426765963326) (lf 3260711) (lf 3260711)))) (node (node (node (lf 918828892453707908) (lf 3318163) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1342130966965346338) (lf 125355869110316) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 7449731147) (lf 131956025983066) (lf 7449731147) (lf 7449731147)) (node (lf 109412288167125515646877738) (lf 972867685371379732) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 118209782161559) (lf 6862891440528599253016) (lf 118209782161559) (lf 118209782161559)) (node (lf 3557187603) (lf 116560312827956) (lf 3557187603) (lf 3557187603)) (node (lf 52232775720983) (lf 8855446081551400173658) (lf 52232775720983) (lf 52232775720983)) (node (lf 958565) (lf 7969786158045244817434) (lf 958565) (lf 958565))) (node (node (lf 10805813403) (lf 9150620972045170425880) (lf 10805813403) (lf 10805813403)) (node (lf 12550824107) (lf 9372062982216054931510) (lf 12550824107) (lf 12550824107)) (node (lf 122060489244874) (lf 936859781422514250) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211529) (lf 7453340380972290916390) (lf 3211529) (lf 3211529))) (node (node (lf 99517145063557) (lf 7822239234749645635624) (lf 99517145063557) (lf 99517145063557)) (node (lf 47834057990211) (lf 139652204838996) (lf 47834057990211) (lf 47834057990211)) (node (lf 15504007331) (lf 765688905285664780) (lf 15504007331) (lf 15504007331)) (node (lf 3326257) (lf 909835983762571334) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 286739) (lf 3178809) (lf 972888577569128522) (lf 286739)) (node (lf 6641602578041397330052) (lf 102265856147496) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1468229559387799623) (lf 128657222615126) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 59930430972003) (lf 909804095509004300) (lf 59930430972003) (lf 59930430972003))) (node (node (lf 1433745) (lf 3514795) (lf 1433745) (lf 1433745)) (node (lf 129205167022243) (lf 139649520484396) (lf 129205167022243) (lf 129205167022243)) (node (lf 14027448523) (lf 128657893703776) (lf 14027448523) (lf 14027448523)) (node (lf 129207784521898) (lf 909820588183601172) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 117659959230615) (lf 92369177608216) (lf 117659959230615) (lf 117659959230615)) (node (lf 12148170899) (lf 131953475846196) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 9150639022727563657306) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147495) (lf 7969876230037792391194) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228128799) (lf 6715371533333206204444) (lf 4228128799) (lf 4228128799)) (node (lf 1532085) (lf 123157785346106) (lf 1532085) (lf 1532085)) (node (lf 1826911) (lf 6124949611188743929864) (lf 1826911) (lf 1826911)) (node (lf 3178765) (lf 7674755353052736733222) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409392645) (lf 3457347) (lf 1409392645) (lf 1409392645)) (node (lf 127005875314855) (lf 119858042454056) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175328519692063694914) (lf 131956697071716) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1892455) (lf 7453205258689818394636) (lf 1892455) (lf 1892455))) (node (node (lf 10805715085) (lf 3441003) (lf 10805715085) (lf 10805715085)) (node (lf 11068532859376786292748) (lf 8412670155297269645356) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 123709085573325) (lf 136355548954736) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826572574799) (lf 972888576092618772) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 48929945329673) (lf 8855256894083166552088) (lf 48929945329673) (lf 48929945329673)) (node (lf 4228309031) (lf 8634085131775761973300) (lf 4228309031) (lf 4228309031)) (node (lf 9076770979996205891734) (lf 9150666050922397696102) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 7453232291282698944544) (lf 16577781975) (lf 16577781975))) (node (node (lf 10625756950164884652048) (lf 100066027552796) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 140200551866551) (lf 136351925076026) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025195735) (lf 7453178234893030866952) (lf 123710025195735) (lf 123710025195735)) (node (lf 3162391) (lf 7969903260431649685546) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1188972292932182020) (lf 3490125) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 2751782921) (lf 9150593959243499175976) (lf 2751782921) (lf 2751782921)) (node (lf 1679437) (lf 125358016593996) (lf 1679437) (lf 1679437)) (node (lf 135255433986214) (lf 855760902396821516) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 12013723795) (lf 3391859) (lf 12013723795) (lf 12013723795)) (node (lf 11745452199) (lf 9371972904725949218860) (lf 11745452199) (lf 11745452199)) (node (lf 5704933395) (lf 8855491109851092566092) (lf 5704933395) (lf 5704933395)) (node (lf 13577312605488510992464) (lf 7453232285785140805654) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 32437673631771) (lf 128653061865496) (lf 32437673631771) (lf 32437673631771)) (node (lf 1107986125593821334) (lf 116560447045686) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 136903762043093) (lf 909811795379175450) (lf 136903762043093) (lf 136903762043093)) (node (lf 1007707) (lf 7969903254934091546656) (lf 1007707) (lf 1007707))) (node (node (lf 11208532131) (lf 117658213859356) (lf 11208532131) (lf 11208532131)) (node (lf 14161584323) (lf 1736788) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018385) (lf 7453250292487068925960) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211553) (lf 8191264192615101841456) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9887797121270329483268) (lf 3359067) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97318121808009) (lf 8633895976193365557292) (lf 97318121808009) (lf 97318121808009)) (node (lf 936861435992506508) (lf 123159664394326) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 13282196226605860028456) (lf 855768595756695572) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (node (lf 132503030833297) (lf 116560312827956) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544308436063486623764) (lf 9150566962934502342742) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 811059) (lf 6125039693076896153626) (lf 811059) (lf 811059))) (node (node (lf 119859250946194) (lf 9150539907251877609496) (lf 119859250946194) (lf 119859250946194)) (node (lf 1405189057927249944) (lf 126456051843126) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 52232909905947) (lf 909820591472197674) (lf 52232909905947) (lf 52232909905947)) (node (lf 3187075) (lf 7969903257133114802212) (lf 3187075) (lf 3187075))) (node (node (lf 55528894275589) (lf 9371999917527620468764) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377247941) (lf 131955086458956) (lf 125908377247941) (lf 125908377247941)) (node (lf 6913040483) (lf 909801898499457032) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 936853183480332350) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204357) (lf 3391803) (lf 118754638626904) (lf 1204357)) (node (lf 1368103) (lf 112161460944936) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 125358956118106) (lf 127008023109831) (lf 127008023109831)) (node (lf 59930430971973) (lf 76972793430028) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 1187857) (lf 3457381) (lf 1187857) (lf 1187857)) (node (lf 1053944578930204834) (lf 126455380754476) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14966972619) (lf 126459138850916) (lf 14966972619) (lf 14966972619)) (node (lf 7315742797) (lf 96764002959380) (lf 7315742797) (lf 7315742797))) (node (node (lf 13745439023113) (lf 94568200896536) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550824099) (lf 8486421107193269551156) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 9150612004428334268512) (lf 135804250415303) (lf 135804250415303)) (node (lf 8523800663) (lf 7674755346455666966554) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375596059) (lf 94568469331996) (lf 6375596059) (lf 6375596059)) (node (lf 1482909) (lf 131953878499386) (lf 1482909) (lf 1482909)) (node (lf 69825498701911) (lf 675614712372822024) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293453) (lf 909818391576526886) (lf 3293453) (lf 3293453)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 4630683653) (lf 4630683653)) (node (lf 1035923583082487970) (lf 131952670539816) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 120410282221763) (lf 136354877866086) (lf 120410282221763) (lf 120410282221763)) (node (lf 65427989127207) (lf 7453232280287582666764) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 11879456905) (lf 3244399) (lf 11879456905) (lf 11879456905)) (node (lf 11879686315) (lf 9150539918246993887276) (lf 11879686315) (lf 11879686315)) (node (lf 123709085556881) (lf 8486457149184428113996) (lf 123709085556881) (lf 123709085556881)) (node (lf 69826438291535) (lf 999917870841004052) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 5972959257) (lf 102264782405656) (lf 5972959257) (lf 5972959257)) (node (lf 34638307581975) (lf 8634112153373526245428) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348821) (lf 9372063014101892137072) (lf 53332287348821) (lf 53332287348821)) (node (lf 2039929) (lf 7969759139746015428640) (lf 2039929) (lf 2039929))) (node (node (lf 123705863938193) (lf 1277980) (lf 123705863938193) (lf 123705863938193)) (node (lf 139650796044470) (lf 9371900854828492554298) (lf 139650796044470) (lf 139650796044470)) (node (lf 140202833862871) (lf 7010483398720960593928) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293463) (lf 8191327239711350259754) (lf 3293463) (lf 3293463)))) (node (node (node (lf 92919001325701) (lf 3244369) (lf 92919001325701) (lf 92919001325701)) (node (lf 26940786647049) (lf 98967589650476) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551710733) (lf 136353133035596) (lf 59928551710733) (lf 59928551710733)) (node (lf 57731273498665) (lf 7969903243938975268876) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 945853788618670227) (lf 3539315) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 62125695672361) (lf 9371999926323713490988) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698586323) (lf 8855401042256591503444) (lf 14698586323) (lf 14698586323)) (node (lf 1974448) (lf 7969786155846221561878) (lf 1974448) (lf 1974448))) (node (node (lf 50031738740763) (lf 112160387203096) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691421721) (lf 125356540198966) (lf 3691421721) (lf 3691421721)) (node (lf 136903762043033) (lf 909815093511405600) (lf 136903762043033) (lf 136903762043033)) (node (lf 2089087) (lf 8191327234213792120864) (lf 2089087) (lf 2089087))) (node (node (lf 11476983971) (lf 131951865233436) (lf 11476983971) (lf 11476983971)) (node (lf 15235342531) (lf 1867876) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401457315920) (lf 792708308187611144) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3178789) (lf 972874283515314224) (lf 3178789) (lf 3178789)))) (node (node (node (lf 112711552868493) (lf 3490139) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768366002312) (lf 9371783753541599313964) (lf 96768366002312) (lf 96768366002312)) (node (lf 1695823) (lf 131955757547606) (lf 1695823) (lf 1695823)) (node (lf 59930565173291) (lf 855771894291628052) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 10256632915856673923090) (lf 3539325) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 1080961229026328720) (lf 125356405981236) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118761551708356) (lf 8486529212276024311894) (lf 118761551708356) (lf 118761551708356)) (node (lf 2023635) (lf 7453223280784909303834) (lf 2023635) (lf 2023635))) (node (node (lf 15944730714125) (lf 9371909843336049639448) (lf 15944730714125) (lf 15944730714125)) (node (lf 32439015923739) (lf 8633995060882726027318) (lf 32439015923739) (lf 32439015923739)) (node (lf 12765696389844702937114) (lf 936853183950094398) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3260675) (lf 8191327236412815376420) (lf 3260675) (lf 3260675))) (node (node (lf 95119098552483) (lf 8264916056523206393896) (lf 95119098552483) (lf 95119098552483)) (node (lf 1026937276964839618) (lf 119860995244116) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6913024035) (lf 972852293685411848) (lf 6913024035) (lf 6913024035)) (node (lf 3457325) (lf 999903577860980798) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1597587) (lf 3162431) (lf 1597587) (lf 1597587)) (node (lf 1324114368224616482) (lf 123156577386536) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 126458200178887) (lf 139652607492186) (lf 126458200178887) (lf 126458200178887)) (node (lf 107598678058756990325784612) (lf 6125012663782550487052) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 5435957261) (lf 3424615) (lf 5435957261) (lf 5435957261)) (node (lf 26941055131661) (lf 139649520484396) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412365) (lf 139653278580836) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194605) (lf 999903577189629972) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214797335) (lf 98966247473176) (lf 2214797335) (lf 2214797335)) (node (lf 3557187605) (lf 9371864822732938641460) (lf 3557187605) (lf 3557187605)) (node (lf 118211661586583) (lf 9372063005305799114848) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 7969930273233320935450) (lf 7986667575) (lf 7986667575))) (node (node (lf 1318945) (lf 8633850931400998748188) (lf 1318945) (lf 1318945)) (node (lf 69823216705591) (lf 116560715481146) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825364451407) (lf 855758700151996424) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260687) (lf 7969786166841337839658) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13221568645) (lf 3342663) (lf 13221568645) (lf 13221568645)) (node (lf 1384489) (lf 9150503887250951602216) (lf 1384489) (lf 1384489)) (node (lf 129206509461699) (lf 139653681234026) (lf 129206509461699) (lf 129206509461699)) (node (lf 108203214782563847118798886) (lf 7969759128750899150860) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14027202705) (lf 3342703) (lf 14027202705) (lf 14027202705)) (node (lf 11879686309) (lf 8412697176895033917484) (lf 11879686309) (lf 11879686309)) (node (lf 1008921229322190992) (lf 9371900864724097204300) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 13503584177088541540430) (lf 7010456384819777716246) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 119307280507017) (lf 1245208) (lf 119307280507017) (lf 119307280507017)) (node (lf 100617327796375) (lf 9371999930721760002100) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332287348761) (lf 76974068498444) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121032793) (lf 7453340377673756033056) (lf 8121032793) (lf 8121032793))) (node (node (lf 123156108116120) (lf 125354795368476) (lf 123156108116120) (lf 123156108116120)) (node (lf 1597507) (lf 9371927876426256826426) (lf 1597507) (lf 1597507)) (node (lf 140202699612367) (lf 7453223270889304653832) (lf 140202699612367) (lf 140202699612367)) (node (lf 3244315) (lf 7969849220534656024624) (lf 3244315) (lf 3244315)))) (node (node (node (lf 92368641532036) (lf 3391829) (lf 92368641532036) (lf 92368641532036)) (node (lf 57727112224777) (lf 8412526040109193527340) (lf 57727112224777) (lf 57727112224777)) (node (lf 12249124497688531386380) (lf 123159530176596) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 66528037642341) (lf 8191327223218675843084) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 46731190542357) (lf 3424633) (lf 46731190542357) (lf 46731190542357)) (node (lf 11216124826914660876304) (lf 100067638165556) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 14430134467) (lf 9150593983432754987092) (lf 14430134467) (lf 14430134467)) (node (lf 1007735) (lf 855766399552307222) (lf 1007735) (lf 1007735))) (node (node (lf 10404369013426366930962) (lf 125354526933016) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 8120623129) (lf 136351656640566) (lf 8120623129) (lf 8120623129)) (node (lf 136904298930329) (lf 909817292937314340) (lf 136904298930329) (lf 136904298930329)) (node (lf 14093884496544902529086) (lf 7453250307880231714852) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15235113123) (lf 8412697168098940895260) (lf 15235113123) (lf 15235113123)) (node (lf 46734412128323) (lf 2031736) (lf 46734412128323) (lf 46734412128323)) (node (lf 123710025113761) (lf 8191210127429340741640) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162407) (lf 882809987951788094) (lf 3162407) (lf 3162407)))) (node (node (node (lf 918820095555379332) (lf 3244383) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1342104577746755618) (lf 117659287601196) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 7449747535) (lf 125358956118106) (lf 7449747535) (lf 7449747535)) (node (lf 109412288176133265261609034) (lf 891802890870751252) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 10256777044239291965458) (lf 3441023) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 3691421747) (lf 136351522422836) (lf 3691421747) (lf 3691421747)) (node (lf 14497259716) (lf 9372026971011221946454) (lf 14497259716) (lf 14497259716)) (node (lf 1728691) (lf 7453250302382673575962) (lf 1728691) (lf 1728691))) (node (node (lf 1279038238836817932) (lf 9371927857734559154200) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11585104749883086422042) (lf 9371909859828724056118) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 122610245066907) (lf 972885279906660420) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 7453277330577507614758) (lf 3482023) (lf 3482023))) (node (node (lf 125906229436579) (lf 6863008542915004121128) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412670172895966150788) (lf 128657088397396) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789603) (lf 720652908340871180) (lf 15369789603) (lf 15369789603)) (node (lf 3244337) (lf 972885278631592004) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 872488965) (lf 3309887) (lf 872488965) (lf 872488965)) (node (lf 100616656707747) (lf 131952670539816) (lf 100616656707747) (lf 100616656707747)) (node (lf 58829979623499) (lf 136354475212896) (lf 58829979623499) (lf 58829979623499)) (node (lf 15369781444) (lf 7969687071156861091852) (lf 15369781444) (lf 15369781444))) (node (node (lf 3288604689) (lf 3309929) (lf 3288604689) (lf 3288604689)) (node (lf 59926403964941) (lf 8633995055385167888428) (lf 59926403964941) (lf 59926403964941)) (node (lf 12396644407632502292496) (lf 139653412798566) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 62129856929895) (lf 972885277557686292) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5972893719) (lf 100065759117336) (lf 5972893719) (lf 5972893719)) (node (lf 12148170917) (lf 9150539922645040398388) (lf 12148170917) (lf 12148170917)) (node (lf 135804116066455) (lf 9372026978707803340900) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130743) (lf 972862189290061850) (lf 16712130743) (lf 16712130743))) (node (node (lf 53328528777241) (lf 8043591149838238384156) (lf 53328528777241) (lf 53328528777241)) (node (lf 1432213954964701214) (lf 125356808634426) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 105784551419033653416149022) (lf 5903633718300100444168) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3195157) (lf 7453367404769078444074) (lf 3195157) (lf 3195157)))) (node (node (node (lf 882795696314450053) (lf 3260747) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 57727112241189) (lf 8265105207707556298792) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053955576194228418) (lf 116561923440716) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 135255434215622) (lf 7231979437793722482700) (lf 135255434215622) (lf 135255434215622))) (node (node (lf 1812111379) (lf 3457393) (lf 1812111379) (lf 1812111379)) (node (lf 792728653582860428) (lf 8486529189186280128556) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1728595) (lf 8855464088253328293964) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 7010483406417541988374) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 118757524684936) (lf 119856968712216) (lf 118757524684936) (lf 118757524684936)) (node (lf 135801968320663) (lf 8633913996089433210934) (lf 135801968320663) (lf 135801968320663)) (node (lf 66526426865689) (lf 909804098797781004) (lf 66526426865689) (lf 66526426865689)) (node (lf 16712122584) (lf 7453367399271520305184) (lf 16712122584) (lf 16712122584))) (node (node (lf 2617548835) (lf 136349911810076) (lf 2617548835) (lf 2617548835)) (node (lf 6644359235) (lf 8634112156672061128762) (lf 6644359235) (lf 6644359235)) (node (lf 1144037465621479630) (lf 7453232278088559411208) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3440925) (lf 7969885249331675054128) (lf 3440925) (lf 3440925)))) (node (node (node (lf 42333143932933) (lf 3359063) (lf 42333143932933) (lf 42333143932933)) (node (lf 7046766601) (lf 100067101294636) (lf 7046766601) (lf 7046766601)) (node (lf 114912724082829) (lf 131955623329876) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282196226605860044900) (lf 855766396733407252) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 83417800140907063963435012) (lf 3187075) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132503030849709) (lf 8043618184630142189620) (lf 132503030849709) (lf 132503030849709)) (node (lf 8043744303020015894674) (lf 9150621005030519259220) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1007715) (lf 7674755344256643710998) (lf 1007715) (lf 1007715))) (node (node (lf 102265051635858) (lf 136349643374616) (lf 102265051635858) (lf 102265051635858)) (node (lf 8120508441) (lf 117659958689846) (lf 8120508441) (lf 8120508441)) (node (lf 1117012018962530456) (lf 909818392448942118) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 140204243140798) (lf 7453340379872779288612) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 55528894275619) (lf 8634103132980131954716) (lf 55528894275619) (lf 55528894275619)) (node (lf 11953940561512599404548) (lf 123158993305676) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123709957996704) (lf 7969885227341442498568) (lf 123709957996704) (lf 123709957996704)) (node (lf 3309863) (lf 8191264200311683235902) (lf 3309863) (lf 3309863)))) (node (node (node (lf 253969) (lf 3342687) (lf 253969) (lf 253969)) (node (lf 129204361732267) (lf 126455380754476) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989319) (lf 136354072559706) (lf 6375989319) (lf 6375989319)) (node (lf 129207851638955) (lf 999889283538255892) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 118209782145171) (lf 85772107743256) (lf 118209782145171) (lf 118209782145171)) (node (lf 3959873587) (lf 117659824472116) (lf 3959873587) (lf 3959873587)) (node (lf 48934106488855) (lf 9150593986731289870426) (lf 48934106488855) (lf 48934106488855)) (node (lf 958549) (lf 792718203792261146) (lf 958549) (lf 958549))) (node (node (lf 10805813389) (lf 9371981900930087698456) (lf 10805813389) (lf 10805813389)) (node (lf 12550758555) (lf 1523770) (lf 12550758555) (lf 12550758555)) (node (lf 122060489244826) (lf 111058527043658) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227913) (lf 855775195645329446) (lf 3227913) (lf 3227913))) (node (node (lf 125906229469349) (lf 8264961092519480180776) (lf 125906229469349) (lf 125906229469349)) (node (lf 56630151012419) (lf 119861129461846) (lf 56630151012419) (lf 56630151012419)) (node (lf 15772442819) (lf 792710503452540940) (lf 15772442819) (lf 15772442819)) (node (lf 3424565) (lf 7969930299621600002122) (lf 3424565) (lf 3424565)))))))
set_option maxRecDepth 524288 in
private def p38313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x414a8eac25d0ed9474e3c88084a2c302143c888df22c1437e86f8216a3a3046c87c51bba3760212463c8e7118e1baa8e7c23d0046010a8e6c36d0735472e8b487f6a393435402551c7878610428e2c0250089470e2e584a4a3831aec17850f9a25a21f43ef8215000e000c87c512d8f061ebc896511fa23e086a8dfc753074146f604283a123771e5c40ec8b3103943f604290fd035146e614982eaa36f03040c5836d065e05448d391230f6d44160068085220a1da28dac87d0fd546ce2868102a36306348d8482b91a220aa41bc823106d46c61cd8151235f207c43e87baa287450c04251ad8f260212829c085094a414c3c8517d804202640b5804522fa037a8b5d16b034546ae0488063008a46a68b4878aa34f030407751a586da09da8d1c4c90b1215b28d0c5891a21467e16283b0a33b23d4407c8e7101d466e89187c8a33322cc3f4519784f2465603187eb10fa1e3a8c9c0a905720baa8c8c0dd17ed463e05482b922911dce3b98852a31b0b0c116518b8e9a235447388e48ef31de442d50d185864342434c8e710d1462689187e691af236446b51878f320212431c863110e23e242bc8e710ad46163f1908305a5460e11183428eb31c3c2c78758a30300cc0529136a2ff0bfc1cb837291e323cc478906ea2fb1e7c470877ca2f704cc02c5179863607a28bbc0a5223545d613c9173810a44143f2517191be1f8a8b7c1c30c6608728b6c8d10fb545ae3e4916991a21dfa8b3c24322b1459608a81a2a2c7021489080f6a2c31fcc16c480d91e620328afc0b522bb17640dd515b8fca44a416b51598042010a8abc8e10f11455686b82d6a05f1bac3a6902f1189454e3c887e3010a053c13e5151a29a1d628a7c6fb20de45363a6902f11e1452e80f8888a1e31bac8788888a29300e403a5147838644e413c87d9228b23843f2511fa23e1f6a8a1c79111be1e1a88dc03300e91dd641b8773810a1dd43cd47678fae1f7c3b387730ef620d488d48318f2a02123b6c0850f221e543b3876d0ef620c488dd11b008d45064688830a27f1f5c89c513d8fbe21f441a513b891e170a89cc1c3042d44de0858054a26b0ef42808408a267007c04891318236444a897c09b04b2046c04287910f2a1d9c3b6877b0f5644b6021800101dd44ae03182d30f1244a647087f4a24f121c0465125a242021288ed11d0109448e46887aaa2431eac88fc8d10f2944763cb907701dd1fee3b987faa23700142015119863604441b080ef100e445e46f87a6a22b008c04c81152227010c86ac08521aa1dea888c8b30f7143d687a87d6a21f062c077510d91be1f5a885c8e10f69442646f882ca20f02143da910591c21e4a881c09f21fd4406120821503461f5c46f87c4a1ff068c04290fda1aa1f1287dc7ad11661f7287cc0ef008643de3d390f591be1dea879c8e10f3d43c647988c4a1df00cc876c13300a9424e3189092a1d70704874c31b005a07a2873c7730fbd43961d890e385960d1a870c8f5114b239c45250df8fbe02143b98798a1bb070c10a50db818a059a86cc2d321af02143f990d591be1e42869c2cb21a3071c11650cf859643360e3822e917f1b243bbc777117d432e38287572043408439c50c9802600641035047806e411a863c49508c9431624885c2a187151c39e50c183a2074c37c47798ef2237285fc19f0ba142f607e8346a17701b423650b9829605ca837c70520dd42de05a81b8a16b1c7c39e50b38396006a858c7110eb142be266854909e141be3a187588fff1d3483787fea15b125436648c991921baa855c4b10da51efe3df885991b22162433c86711e61ef2854c7190eb9429e38d873aa14b21bc4438812a1472154850c8f310cd427e05982ea90bf23cc42f509d8c061be284dc8d90ffd180e00a80170c0542661648288a12f0b1c145509588661192849c7430eaa1b1c47888f31171220e2e784bd91ae236444144b5896a022425e5091801e005c1f8508f83920ac4144508989224222846c51b0a26033a845c0af04ce014a828c3cb20a1422628585baa10f12341e58444a10b0b5c3eb908391be1fca840c4910a3616ea83fc8df102d41f604481b4a0f7104c3938410a0f320cc83bc8b30f5941d62dd87230b7d41ce37e861b20e31d34446906f91b223a20e5c1cb039a1be2291c7270a461234209506d891a1042835c48f0889417e05a905ea0d302b409981b2a0cf1bb43798524a0cb122c2dd5063815a04cc0da5061815a417e09c805490e7237c439505d950a0e245c8505b8e321cf282cc71b0e79415e057826700ad415605982eea0a7237c4255051891a10f2294c5290dde148a827c1ff0c4940f61e2903ca09b1224825c3c30825412624484baa08f02c402b50458bae410e24585bea0831224209503f8162015281ec45d2077121c21e50398912104281bc20503ee006a81ac747083e1a3c819c56b20631d34433902f91e6238a816c1cf051140ae46a888b91ce222a814c2a5204f1d343f788c111d5409637b86ef044e0d1a2b9c7470b2e15cc23e8754a0471d1c20f8570a043234c80fc8f311e140762ab873c99ab03340b04ccf999e33542988cea999f14d429d8ccea0371344269801aa033073c1638234a02f1d1c2c484c90ad5405634a8454a0272f2429a8bcca02340441aa8b490a6a2d32808ca130a6a285a39cc6fb0e71) (ReplayFast.packedGroup 6 0x49ae3da81a2a4930ff492481c324c6042c93488d10fce09f41b692679b4e39a493290f524cd49a63ed9267864e48e486e52658136459a931c17f24c3029c0d95249814e0ff40878dbf1de6026c0c6836d2492042c7418259004202fc021877b11be1ecc3f1815102d24522924c1011d06096401080bb001e0db40c6809b014e49240e08f5524ba05a40a891df0f6d497605382bd00e9492605d800f06da09f489487e502d2238403a87f524150ff61fe8efb24923dda92bc133020149267ca91cd838620661b6827d0fca238440c818d064e47321fec10f24920ff2926c01d006a3d5c11c82a1225549261938b42a45f1f9c91787e4a487025414b816d0fd548ce919816d02d6381a919ce2702de39c23f5c36d04fa1fac43e878f225200040315137848243743ed88d1226e4952906c7e711a21f6c8fa51ed813e0b4a8cdc2790fd621f43c7920d00c54656193923aa25306341b687bba49205421fecf731de606341b683fd1e4e027c88d8e2f052e05b413d87eb10fa1e3c3dd9260a237027c1b6818d014a00cc8948293223605a43da913703451ed63e587c7116623843f487b523d944a61b6809f031a09ec3f288e10f8e1fd440c82d3239a0d4c0d187df82d63a0a3d6d1290fc90ff60998101001e0ff23d3d19504f50ff60999224821f043c1fe8f7d1f6a3e643ccced11e0203040c5832b048243743ee88b30f5a03bc0888e9287fb0ff477d8f771f2a3b340c6836d03860cbc92643fda4b249749198ef71d9238d40c680c1065e02541fe8f570f323cb40b68117031a469c8cd81a28f3300d40569137065e469c3d387ad11be22cc3f988070fba495a1fec095037e08e41508029042a1f7c3eb887d11be1e643b8878f0f5e1fcc042800d00ce03dc16b83b707fa126427c8fa320723e92919c1c32466490c75c526180c600040a8523383860cbc92f832f03860db4919827ca4bf386c14b8279246748cc3f3525d9ee63bcc7638e2f031a0db4060829704f61fac43e87bb02a2496e0b78e82a4b31eac9288ef71d92496492d81171e59496e019811f20c23e9a92cc32f031a00cc05291a70f4e1eb446f88b30f8a1fcc40387dd24ae3cb404f81a302d2446c149921305a5495e12083650436494c0518fa520be3e9c39b8faaa4a70b643288faaa4a3494475c9253022239a2929c32f0322494a919c8d10fb648ca92ac0a50f921f9c0d1827902d20a4c88d5253848243743ef887d0f5e03bc05e8e68a4a3070c921c36d04fa1f9c46887db246a48ce12090dca34f063419791a68f5700cc0528f731de63b1c1b6818d2466028c04f8f871e4e417c7c49243226e1eaa921cec701820db4052925122911eae06087e70fd6234443e87ab0f7603c40ac84f909fa15947c590658bae4192919cec701823dcc1b692330216490c928c169246a46c2921c033014a014c11b911b22920a4c8c252339d8e06347b9836d014a490c0b4914924661f9a921cec7018206341b681510f6e48ce46887ab246a469a087c10f24863c028ddd1bb083247463bd8627227f237c89f51bb808600948e38fd2a1f3005c209410fa46643e47bb8f731b7e3bcc7639235021d452613e827b03820a4c8a48f54821f03040c6809b06da043c0ac815102d246ec7c59251022a3c9c05391d0a4a306348d387ab11a2206c8e651d1821604740da8f88a377164c8b180f70b2e1ebc40f83a28b2716542c991bb0745043e3db88d10f56469c0878e82a1f348d48e88da71df63ae404d8243032243e40878e68a49f0a4c13c51d1831a47441b681c3249b09f43f288e1103247328e8d1d11f2906d62ea81b4a49717540db51d1831a3b246e3824323a149263dc827ca48f16fc2e0919989aa160a3dcd1990f71491605a84b8a46748cc921818d246a49147bb8f731b7e3b1c12c809b02364734896881f90fa207a922c18d247249146e58ecd1c72046c04890f8a48b063491d8ec91b8e474604d91d0a47706348e6923b21b948e61209238a4873df47da8dd31da2026c121811b2483062c91fc32b21f148f60c6836d21ba0e8c91dc7db11a2206a91cc2471b9548de91a8581169548d619383291d8d48ce7798f011b4e3bec75c8243065e026c08d819121f121064118840a11700d4845523191be1eca917c8d111c21f4c3ed87f503d6085c32582d6a45b005c1fb5119817a446282bc03520ad48ae07c80cea453071c1045227a2e609f281fc037207d489605680548f2f1e5c04252238a9a0152910c16902a1487e05b921d8912023290dc0b72433122c0465143a286019a909c23700ad1e8e45987a28f2b02143c8879511be23443bd87ab0086484c07752178d86128290ac5d50a4d484e11b832304594846884877aa41f1dd48f3520d82d206ca905c29305a548261de91d8a40f000c10a511fa23e0212902c82f1077238441d520385820232900c327043947fe042879111be1dec023800321bd0b9e173808ca3fb1d4c2d25121810a448407851fb808a420e0028400905b420c41651f986720ed28fbc2c3011947be0c691eea3eb0c9c86e51f38916170a8f8c32f21f147be060832f22c547b613e800702a147ae34f8ca4a3d345a43f351d5813611e48ea51e788e247961de8402a3c3478404251e3909612828f0c79523bf45a4023479b8f3602128eec7530745476e08a80f0a3b319cc21351d78b96)) (q (ReplayFast.packedGroup 6 0x1e661208798a16302fc8944799838643743ec914504fa09e41b682931e6e45dc0c181690f3e042c4794349806609ec04283230f323ed477d8f9506da070c13e87e722da085411b917b06830d0437883488f3300cc05287991f3243b492c5015a27a100a48cc4e312311e6601980a521da1e623d5c73706c91e6613d92510f3109ee04283231de63df47b98f7706da1eac717829704f61fa440e91528f573bcc7be8f7306da3ddc04283230f5636fc04d90b11e4e405474150b19de6026c0c6836d2162042c741825900420e6c0219169103542c674190b124c1432e3f4881d073542c677980bf06da05a48d847ab9de63df47b9836d1eee021419187ab22363c9c83481691d0602fc8d85015830649b22c9c1950b2523ce04f910091df1d0c8a848ed88f2483a475c1852229148e291852491d311d48e148e7890647f2472c47b2269238605f917c91bf1d0c8a748d9a0262f5a468c18523b5233e239840291931d248bf48c18e86432a45bc743216119ee3a2867a8cfb1d1433e46798e8a19e233bc7450ced15be3a3856e8ad71d1c2b546178dfa185a30cc6fd0c3122d624e9014863b1c0418e44eb8dfe13aa274c6ff09d1139e37f84e68eab1d0c3aa43718e920dc22b8c7470ae115b63a3856c86ef1d241bb43758e920dd21b9c74906e5139637f84e48eaf1d0c3ab461b8dfa186a309c6fd0c25185637e861491672364464489791b2225a446c8d9111922ae47388ce9087239c421476b91a21daa44ec8d11139202646888088fa723443e947a191a21e82443c8df23a51d9646f87649073237c455482591be20e240ac8251029200e41288028fe320943f847c3904a1f0a442c887110921be443886e90b7221c42d4847910e211a3e0c8870f810f0646083c091532304454489991822262422c8c11089223e460888e8ee323cc3b848a391e6228a449c8f31125208e41188b69143208c450487f904621fa429c82310a521f643e88b4913f21f444f47d590fa1f5243cc8b310f121964598864901722cc40547cb91661f2a3b4c8e10ed11f4647087d08e9b23bc3a648e391da1d32467c8e50e992336471874c919723ac3a648c591d21d32375c8cf0dd5212646686ea904f232c3754771918a1baa242c84909090f0641383c0801b1dc4006476f8ede00323b5c76b00191da63b4800c8ecb1d94006479181321e428a9c36d031a0e6a887c18324e5430e060910ea113060c933506d814a00cc02950618e8e468a3acc7430eb1412638e90c28fc7175484447d7816241221fec3cb20d9049e01b9060821f1b047c74085821e02147be8fb51f32070c0938f37013e0ff472082970f67090440b43fd9f6a049c79b8f011f3235b46b591531ba63a4c121809f0306070c05f812102d600848b3877b11be1d943d987d70fc600341fe9266a2a71e7c09b8fdd1fc21d0439b8bd68f3f00cc0528054824f3e640e18f011f6a3a4c0938e41012a0a5c013816f232d049e7808e93017e3e640e18fb51ada35ac053839f1ba6026c1218021024e042c8b3877b0efa237c47087650fae1f8c3cf800d2272437413c85ed0e2a0c94149829505323d7c01c87b980ea05a43bfc0e1098a40ba093ce931e020e7c6e980211f6a026c05f8f99038604040838015001e0324063926102d2160c3bf8083031e3f7c286851d1fba1be409391670ef61df446f88e10fc6454c3cf827912e6037c14982950be60c541068f5e8eff0084121809b0efe049c7ee85110a1a3f649248fde8eff0084121809b017e070c6b68d6b22ce1dec46f87650f661f5c3f1800d02a20ff60a9913921ba09e42f684cb06de1c5414c902e873f029c877408587fa0e7c93b80850efe3bcc6d38e1b1dee3bac12182970f4f070c3c4c2790f5a47b23bfc18d0efe1e246e38e351e5a026c121801f02da04ac3c8d16b00851e261b681c304fa1e24121920c8f1336c49218d8a8eff3dcc6df8f271c5e0db404d816d003e0a5c3d340858f723bdc71a8dc71d0e04940b78f731b8e090c04d818d0042459c3bd877d0efe237c47088d10f221e243fb808500ca0b64223846f0d7612649228fa48f731ee47798da71c36070c04d8243230b0a5c40bd18504f11ee60c6836d102e1ee293ccd9902de362a3dcce2f1d060a5c05f816f04f61ee40a8439f87fa0e7c93bcefb1eee49a69348f94902f070c40b5267817e05ac0a8439f87fa043c1cf8ef71ee6371c0c692671e5a49cc74352758bfe006a939c09b024205ac8b59166a4cf3dcc121809b014e499c0858e87064e459c3bd877f11be23443eb87f7042a0b4c0df82931eae00e4938c17f00e9499e7b98e870042041c121818d24ce3e9c0938327123d499e04d85110a1a3e8c7d4924988fe47823f7c77b008d1e4e46087ee873f0ff4924879302160e7c933926983860db440bc27d0fce2344934439f821636fc7798f2704b2026c0c6836d24e209f4003800300861dec3bf88df11a21e443d988170f9202140ac839f035211bc2b2874f0b2e17142df8f8aa4e3096404d926f8fce1f96468877f00951e4e93787931b4e3bac193812b123d1e4e3c981c306da09f43f388d10efe02fc894816b1b621f6e04d82430042011a3c9c1c306da09f43f288e10fea1e4c3f388d10fb606346cc809b0486021489c82d90d4a3aaa937cdbf1de63c9c04d818d06da3a0c936c12102d6) (q (ReplayFast.packedGroup 6 0x49943bd877d22d244348b8876521e6085489c827d0bda0cb4192877f0c4e0edc23783ff0826392a3bfc831028e1dfa8cdc51b083135460858d508f73043c0e182d12336150c93d87b8a337026c14b801f233549ee0928e068f731a144a3454385a2150c93187b8a3d315948f45263824a39c28f4c16902a546161b7902e9af744348b88d57842a494413e4d518136070c6a7d26f04f11ee62a182d11afa3c8401c8d511a9e026c08781c31ce202fc93280210ef61df488691710eca43cc10a913904f209f42f6871505260a641b787b90efd3556080801510cb09bc10347b982d2051c03a888701563d1423b8f4c8a870b440878543024a026c8fe91351cf1150e93191351afa070c9338ec3026a3d9c6bd8e7905260a6405f926500421dec3be87810eca44348798865042a44e41918715064a17b43dc800f007604247b184f909c6038c1a885428f73355c6aa80a70f7135f604d829523d135ee04d81c323d209e473c87e722d24992006cd7b1afa3a947b280bf00190b4608781c305a249ec8c28e27052e025440b51858216461404780951b1645ac9415185838649fc8c28d8aa4ff042c056916b24fd49ee168810b24f61e7c6d85151a2a21f9a94bd28d075d400e800862d200549ee168927b2527029c858c10b06310b4608790b1011e02541688e271b164a4c01a90ed25094a561dc8402a5270254941ce2b1f6a381a168d0b10102043c9419293228e44e416887e110461acc7a652939e9618b47a65283a50649ea948c6b51bd14a0e087913525054a3e9338edea51b1c8c3ad5283a50604cc945d2671d863ed473052838066023c02a50b1821e070c85892831c4e0a5c13c91b50f1e389c919927d1ce14a0e0e192831b160a5c13c91b50f1e4a266c5927924fa3662943c7dd10160d82941c0ad24fe00d402a8133250a0a5c9415285a4ce384a941c1c304f246d43c792671cc2384c940c02702de018a93fc1c323fa205c14b8e2aa4fb009c03150b1821e070c8588db1014a00cc93e915b052601e43cf92671d8204dc7a38e711e961d0439b927f08c63cfc27b84e318c149fe36a8ca6a2b7456c13c527d9e961b047a6400d83860a548a3800d04f142c6858927b9b323ed489a8db6a45f1a145fb400d83861f9c8b682150e2a45143fa82d70fa61e848da802d245e0032858d0b124ef0a4c939c17f22ed49b68388618a4d33984933c32b24bf437487d90c2a163043c0e18816863300cc02a400d805a00340f481eb01c217b418c869307b2184c26290f0821f42c4087525da14215aa929c0a500ad4946191924986d20eb28e1d0a10b1615aa087d1c31e4e027c0878dbf2492027c0c1812b23fa3d5401c92510526494c0b4807501563e1c02592598ef61e043c188870f961fec0d4849b05b1494e095809f03461f943e4525185a6205c3fb800322d2010a926c46300f147a60e0802304f247a4021410fa3863c9c04f810f249338bc0b682972256000c40b5197805207048cb410f8f3e042c793809f03063a0c0b581a30f9a1fec16c810f1f19483e149816922ed47f614a920ea387470c7178297012a49248fe8237015a3a0c0b780bf004e018c3c587870f42448c8b8827903823d5401a917b00a63b1c08590c3069a037a924ce2f012a0a5c741816f004e44aa922c035244944ce0c59133248711dc7c7520f8382205a8e1d0b1238547f612c8dbea3b70f241e386f8a3a7010c87b90c2a387470c89a8f54a3873ed474151b18e4616bc3ad50b184b63e327dac29511e700b4242c1c1063609e41a4c1e904f71f4c3f3408584f60d240428efb1f2a121471c4799a29a1d52242cfb503863a2c0d3c16f216102161a4827b010a0c8c24287991dee3e6471a8f2d031a05b412081a71b8e007c0958790834f38d47968ef702da02540c68d651ace4934479910102da090404a800322560a8c003818d0436447c3ec87dd221a455c88587cb0fe601940a981a703460b642c5849d025e45f647188850b9d44067d590cb8c5a3eb2479c241042a23cc3ee90e7221a042c02a87cb230e1fcc05881a722020b62242c27b0482021413d87991dee0d2471a8341012a0c8c8be8dc7003e432c7cc8e351b8e0c8c10a821b000e468c7438095031a049424290d524c9468e0b78e86a2ff1154849c84711c5121600f809522560a8c0c68d651ace011c3bd877d0f0648c483f91570ff6054c1d0806505b21c343578597090a1264849517d815a04cc8b3d1671eae45ae01a8054a2cf025401481bf054208543ec915700c605a4834448585b20e8424c8597115612123ccc27b0692021419181c324be070c3cc87e722da090410a5151a2da43723ccc27d04f20db414b8e40869309ec1a487991f6a49a477d511b822a430a3ccc34904f602143cc8ef71b8e446c796914fa21e3a1a88dc323223606fc89bcf57226b00e40bf925ca2373a1c010809b04860854865d0e70f06011a3ccc27b06921e6404247db8216012a3ccc3230f32374c12190dd21ce1e0c3ed8e928f330c8c91c81c321ba1f6487391450f0609f41b68da70fb639a21a4c27b010a0c8c1a48fb51df63e541b6818d0386432c13e4349869209ec04283230f323cb4120809f1dee060c3cf810b1d0e05ac0d187c90f9a45b440487fb222b086c9298364a203126c7d24799806602940e187991e023bac0c3809f226d) (ReplayFast.packedGroup 6 0xb6416982a3066a0c8c19282d0866b05b409b8e871f4e02fc013929f00ca0384408849909c6211422a42d19dee3cb40b681831aca359c08080bb02a20aa69478370853309040c1809f05323a1c0b581a30f9245b435242998482060c04f8d651ace0e541928e87017e05ac0d187c90f8e1f348b6910b0ff6422416982d906e21a5c40887931f5a0aa4016879e8427060c04f87af222e1fec3e282d303460a4c0b4816d22ee38d20e2c10f001a090477b81c5011e025404d8e3505a2371a0e2c085021e00341208ef7038a371c9208ec9053238d400f80430ef61df4884910d22ae43cc3c88083031e3ea419a81351f4e3a1c05f816f01be038403183150636138c1498f571f3e00f41098215037a2192109c2410f663e8c1098d45842e1ee600584028427084c7d647b389223a7219ac2411b8e007c021877b221a44249208ec9066a003c081810109f2146c1918fa3042a002c20043358482371c00f80430efa43cc8ab877b221a49047648335042a06f400381bf1eae3a1c6e3801f02de037c0318315052621923c8c2411b8e007c021877d21e6455c3bd910d246249047648395110e1ee43d9800f020604043c888178646086a3dcc1351f4e3a1c05f816f02a6054406f80e100ca018c261831709c61a741b8881110262114437845508ea15aa3d9c2411b8e007c021877b110e11bc886923124823b2419a82150436001c31387910206005c20c8e871f4605bc239847f02a63e947d4856520c91e463c88fa909063eb23c8c51b1f4618c47d543359b8e007c02187830ff61df48798323020202ec743816f01be0c6c3c88f56853300340878ef7048207146e392411d92021414c818f1f523eb4743802124ca1dec3be910d0f66086c31386331f46124428d8419002e0f3c1e68109067a0cd437c47b39dee02fc1208d651ace1e7c89b42138c4e084c31987691f460edc248919a8f4f18b436086b28f3f0c9419687d121e606fc18d81ed042e1da407185e707b218cc26283c1104d1dfe248877e8f230c54191920b1aa9126e00e80390076010c7438f571f3e1df405f81bf063643cc3e8876901c60a861ec81ec8533029c12092411d923a1c05f92650ef648c4443846f0f4e3e947d6848309023ea47d185d70a3647a42dd41c5801a3bdc056849b1c6a0a8414c81c48543007401a8e871eae02fc0b782a10636018c06f87a10f150716006849b1c6a043c77b8085072a48940998ec9038a3a1a317d0fb04350716013816f017e09046b28d670656430c3d487af21e6442c87380df01c2054c0a8821504363eac18b84c306e207143178788893702b4087800d04823bdc168c03305a2126c14cc18b0531126e74380bf0066126c352d1010435126e05687dd20ee03bc14c42d1806602b41958299a1da3b22006c10f0386003414b80950f650036087800d1c36090414c810b09360b44095879f1b4d126e08580a71cd2049418c8da68533043c00682411c36070c0428d51013e126c0c28eb90d4a369c12081c3013e205c14c83951cd249943bd910d22e2437413e832506e620346a38d4511991a9640b829322ee47f47778039071e1ee44a38f13026e3c443a08e4a8937027c12091fd1dde00e40e1881705261a946d38e69013e008493287910ef61e043c18169110e1f2c3fd807503520b64055849b1e1d1a9612081c3013e205c149917724aa05a48b69103034644e43e687fb05b21a9478a4d51801a386c775810f1cd209047da91351ddd1dfe28d8416801b043c3bf800d1aa2048c7034d518306065c9198241013e440c0d187c90f9a45b43fd913905b21a9472a400d8efe043c00692a50256354274ec3c3253535f624884109aa3090c6be8183013e070c88788171cf20a4c01c8d5101563a9492c928a9aa301d403c816922061e446a8802508c63a72952d2a52553048c6cc52a583064a94953c16b1b314a1e94390dca54b090404f910303461f243e6916d0ff644e416c86a51bd14a8e803848320094a8619590c2801b029408782410019465e14d9196a53f02fc84480df253b0be41b8410f9de6043c7b9529b8a3610426a7c0ab038600740128fb908c601e41498d4ea533122425b51e9a3d206e2947c80d11994a2e047804aa5070f0c2858410a4ff0f0c1f8526380320fca841c8870f361dec41b908285a30b4477551e383960822841d083008d421631686c1210a085a801c50101ed400623b8fca9ec718b47e54d7b910e478a3d3c4771f591e2640a86ea801b00cc3bf810f063200343d38293052a01d403c816908c60e3c3c487b917a51e26085809f0306070c73c8f63251602fc0179255026e1e847b384e301c1003608581c30066060c3c4829300ea05a41c791030386042c3c48293013e060c00687b9200211dc80187c90f9a45b43fd91391af60b62801c09f03454006085928f200204dc3a08fff1c971cdc61a400d83861e2414a809f001a11dc7b64d7ba0061b148044d519d4a11dc75547b98d0e17cc300820c8eff043c12082d08a870f0c20c42d1821e070c168809b0a861dfc7138297003e09e43f3916924c6010a3bfc54305a2043c042877f010e1ee40e1927b052e35448b882789aa31dec04d801f008d1ee63dc877b1a7f070c6bd47b981364994021801f1c0d1dfe2a182d10136043c0e187b90216354414c82971a7a34fc70380bf0042)))) (q (q (ReplayFast.packedGroup 6 0xcd47178d511de636fc74180bf0166496c1628091003e465c7bb877b0efa1e0c3c2883922ae43cc44f885300c601940708293053e0bac17782370d763e346ae8f871f1e1f8c041818f0d6a3e2c3a785d70916491a3f1d2311d0602fc4438153090612042b28f8b1f0a175c3f181bb210204fa6aec0911abe357489984511d8e3e0404184a50b8a06ec09a8f890a7623143338665111a179c30c4f81a486221a7bbd25b0122465c7aa82c5003e02cc0218f31846e3cc27adc477106135460428dbf066a38bc048801f1ee63bcc7be8d510f6e1dec0224d519de63dcc0428dbf066a38bc048801f1aa20112798c2b705d53bee2b281589aa305b47938f7d031a0db4048877b246245c4443827d000e05642b28d509c73175c0dc4d5188de3e3c23b84831f0e3e2c2eb87dfa08a41d43ae4335810a36fc0068335046e1f7c162825323263d523efcef31ee635447938f7d0fbe02146df80991aa935460bf8d508fbf0cd400680851b7e05a43ef4d51810a36fc19a800d0fbf463c1298f54866b003405480851b7e3bcc7b983351e4e02643ef88731efa0b146a880211d05354604c8183008645a4046846f106121ce3db877b0086000400191288f6f0db4918917107b2001c13e4335801a02a40428dbf1ee63bcc19a87b71efa0b1489a8f5500463a0c242829304da0baa3dbcdbf1d0602fc01083d91aa21eda1ecc36d031a054219ac00d015202146df8f731de605a48c78f5500463bec7be82c50372171419a807f010202747c3921f0bae17647c28f8b1f1213ec024877b22e221cc71c9148866b008c0e080431d061df43e890f30ef602fc18d876503d207b4071829307b20cd277dcdbf231e3d5401180a906da45246e5c7e71aa345a4024433580ea00ec7c04085801a021419a8d509aab0db46aa433584aa3e32042cef31ee60cd479380851c5e00346a8809302da060c014829b00c6353e3c687cb034502160068ef31ee60cd479380851efa0c646e580a11f0e1f7c7458f55038200cc0578ef31d0602fc016831b021e12143d282930faa01e40f684631a9e3e02766c2c52435372e7458dcb1ea93a2e16288649b97372c74181c10066060c0578d5f1aba02fc016831b021e12143ce87a521e60a4c14e911724621f543e3807902a607b40d288cd21423e3480b861101e23e047638463026e3e1c2e68f889b970b140c180af02d245dc8c782931eaa07046e54e398296167a6e5c279057345148d6846f011909ee0e0827904f607aa042c36d010a38bc0b680931aa902163ef8e8300660db405f9089057244a43db8f55037a000c3d08267010935560c1926a930f0ee42004335801a3dcc19a89871c5e3a0c6a886a5804e1a926a8d0571ea9353e3088f8c930f0b1474187b31eaa219613391928f6700b43c8d27709090c660578318866b3dcc779800d1efa0db419a8e2f0f223d54133803522f63a0c1a0923502de27dc1c589868f2307040d38e82866b3bcc7be818d1ee60db4006833502663b1c91a8e83018203bc15c87a91eaa442c910918e866b3dcc7798f7d001a422c7aa8e830573070405f802d2252483c242408581be0ae418a8206801b003477d8085066a372c0928e8a866b3ddc4328335011e042c7ca91810f210cd67ca91811c720cd479881231d150cd619a810b2449071641187e0810b003477d8f951eee02140e28dcb2472499c7668d551e62060c04c87b31c72007c0b680430ef61df43c0888722ae1f2c69f846f00ca069404384470b8a125c25b8fc28f6702640c18d4f1f7a1ecc8e44d4f8132060c7ad8fc31a9e010c7e5877b1aa2221a7adc099030640048e44d559f2a499c7668d55011e020404e80911f8638e47e58f5b1f7a18cc89c90e70f063a2c7b1c02100913d6e7e58f9503863d6c31391390fb21f848a288231d1609f435c80bf00420da43a78769076e05fc81c81b301fa0eba7adc489209a104c20b8fb9079e0f3428886891f8a3a2c2798e9d89c63172725c03d07e1355672586271aaa3f1c3bf8fcb0c663ef26aac18f1aaa120c7e54d55910e1dec6aa4e4ba272439c3c18d55a2b23a2a6a8c4831a9e3f1c02191d10efd07160068f77038a21961248fc8838b00340e28f311eee3e5477d92671d9a219404780931c7200cc02a81371f8a3f2439b86850e82328a6a3c627082521967bb8efb24ce3b3479881831d1602fc74581c31f92351c43287b31f79351e7b190de90cb070c8008fc31f96120c7e3877f0a36189c81c9139076e0f0c3ec8769005e3ee23d9c4811f951e7e081801708211e4e8ab87c6838b00347bb80ad038a08dc11d8f5b093300d402b41c5815a00347ca8f771df6499c7668133093207143c8ce39012e3f0c81f8fb90056015474580351eb61a9614d8484893300347ca8f771df6499c7668133015a071471c8055066b00d47458f5b042705bc8cb41c5801a3e547bb8efb24ce0e7c766410f805a0c6c06f400d821e00340e28213064b371c0928e8685a3476c1fa421384260a8e79681231d0d084e9498e35015a042c12082131d92459c056810b0646495c14cc00f00a9084e0888e86838b043c0068ef7010a07147968213229e371a109cf2d1dee060c04f8241072a0a640b681a30f921f348b688090ff6445477b8f2d013e090410992a11d92060c0b681a30f921e843e3915722161f1444387cd0ff6) (ReplayFast.packedGroup 6 0x44e413e871506de051c0a680650eca3a4c2f680e1098a0f5c41383c10c623f820e2c18d1aa2070c74980bf0042010c3bd877d22e243cc13e8147021e44d47af4155801a02140618155038a070c74980bf0042010c3bd910d110e1d9489c846f076e0ffc7ec91bb1fc6146c2418fde838b070c1b6926f04f905560e192411da20db4439827d02d21f9c8b491cf00863b0c00f918f1c25030e042800d018605546d388f3038a020c05781c31e261e1c89c862d1e2923ce11d90571ddd1e1e16287d90fc24514411827d04f20da414983b105de1d3c35d86b51e29071605788f282ab0b140aa80af016602dc6d88de11a9e060c3db84771bd105560aa8d4f02aa07147a48db0838b05547798da3058a038c2718d8b232e36dc79881551bce0554479818f1bca020c1628d3f0f0e138c0e286bb05de0a4c94441c59a7e212c6ed81b90fd61d3c6f4862d0d62071489c4ddb8b8a175c2528de089c70b1489a808d1b6e11bc11d87b7031e37942488de91bba18cc8a3913905261f8417788230d761aca071c2c502d206cc09a8d9924f2378c05f918f1b6e08ec016831b1a7e12143ce829301c601d4271803b1bb53bce9338d4f8492379a0aac2c502aa01747858ef3232e3ed46a7818320ae3c826a7d19720ae08dc7908e79004e353c8dc80629f6b26347a48f20931b099c0c0868513193e562f9861e9ed3499c7614f0b858a3c2c0999069037605a43f591971ed208dc7c5c39105d53da684582c5011a11bc2d887b7031e3da2785c2c503863c2c11b82eb052609e43f391b522461e3c9408f77a5423982785c2c51a7e1e1c728919703463b0c13382eb1cc20a4c93e4e5182de49a20aac1551ca23c2c0aa8e511c4e3d260c188f29ca30b140e1808d08de3d2411b8e510306461c8da91b904f13d26162808d08de23cc0c1818f1e923b342488f4d1e8a3d0c31991390fc2208c35986bf1e953c2e11d90571c5539467458d5f84763c826abc23b1d8523ce162808d08de1eda0aac2c502aa04cc834908b03760e7c71587eb0476023423785b10f6e063c72847eb87160ec23dbc1c31062461c8b691b51aad0556162815502d2068c70991351cc23b0c05f823b0f6b043c15ccd3f0f39068e16281c3031603043dd8369075a0c8c92f81a32185055616281551c2639848c791771d860a4c11d88f282ab070c0c58155250a4a840d1c2370f520bac8a2924e82ab45dc046829308de45d2061c0850386003406180af015202cc05b8da71ba636c46c58d511bc20db40b687b50f7609f43db81a5000245143c391ad092e0192061c085001a030c7808da702aa3bac0c387eb1c36357c19381a305721f226afc1711cd11fae0aa8eeb030e070c1939255057345b43f5415582aa05a46af8e1b0572465c75c8eef0266422a6afc169006639a41938d5f1d7204cc8bd908b046e3bbc86e8f1306361f643ee90f31016043c1b180bb0e6e040c0dd92231e21357e1938e69032202f407787af21ce1fae86e829f84923c4a0aac1c3053e386c15c8eb90266422c777829b02a90ae619781911cd2070c01380bd01de1ea43d790770ed2439c3cb83b7043a11bc1ff862708263c2a14fc1c3231e45dc777829302ab08ec9068278818702140e1800d0572357c6a88ef31eee34c46998dd31b620db489487eb0f6a09f4061829f034a1fa48a29111235a23348e181549eef465c7bb90571ebd3dde0e181a71f153bce02e92329abf070c6aa8d5f1ba6069c6cc4d5fa32e357c7af8267006a45ec7794d5f8386069c8db8e610266422c73c4d5580ba05a40b792790b173a4c0e1836d04fa1f9c89191a720d2398215cc08503860ae46af8d511aaa374c6d8836d236e1ed413e8da3034a1fa48a285c5222246b40aa85650b1637948408ddd090237a26aacf771c8235547134f77810a00347ca8fe31f2a3a4c05f803300ae08dc1338f769de73bcc7684f95838644a405f8f8b9aaa39c26afc2b9010a070c6af8f879ba644a405f8d989abf0ae404281c31abe390489480bf1c0d357e0bf8d5e9eef3d7c7f0810f0c5a44fc3ce4ef3a426499a763c0bf0f42448c0878d5d1ebe099c8bd433583860db489491b704fa02fc3f38e6122da3bcc8bd42b9810a070c19a8ec71aa23ddc6e9836d05713dde9198f771f033cdc0b58e929eef05a48bb82930066015c0e182790fce45b4779c23723e93b1e19a8169010a070c6af8dd306da063415cc2b904f9357e04281c3001a357c720836d04fa1f9c89191a720d2384a6afc1c3231e45dc14982790fce448c8b690691aba469c91a8ec3047643726aed2a11da10cd60b48085001a0cd46ae8d8b05761f8a6aed23302d235726a8c18d03063cda3f1c16922ee164e9538db0866b070c0dc83350bae164c6e98de91bca0db40c68483244d164e00681b90bae41a41a08d5d1c8239547288e1306da48d491b84830b2647ba19ac00d066a35446ae8dd30fc637a26aed17700660b7402b4335801a393415d83349aa3390472a87e386da063423b9226866b37848bb8e4c810b003477980851b7e0cd471787e31e4e060c92d8091003e354405b8f87008a1dec3be8781110e455c3e58065092e06926a8cef3010a36fc19a8e2f24b602443f18f270306007c6a8877b0efa1e0444391570f9611bc03281a5088e171424b84b71f0d3546048801f00891f8e0068f73010a)) (q (ReplayFast.packedGroup 6 0x18cc89c91470fb20a4c3b483b91e7e00ec92641a3858a34fc3bd8f63034509e619e875a834744d473c80230091055e8ed83f081c3030c0358099010a070c03f800d01c23cdc738836d017e008413e87bb0fce05a48b4918f1e4208f402440e180d6021412380c300d6023c042800d01c2043c010849b034600ec0bf81568347023c0bf918f00ea162c7af41579fa606cc09a8fdd09ee1a1474e410f83861df474940e181c2008408792671da1043e0e1836d1b9609f2070ce9302ae3982035c0c300fe0214006806b1b4e038470d80931dd60a7c73486a503463bbc1958267006a45ec75c40e1821e3c040198e6904f2038477580a11e1e043c7808e8b1dde39a401682c5011e121414987e3011909e67458eef005a08ec3c841a38d4a437477787dd04ce00d483b917b1d7202f4077410f9cd2415c7778327063608ec943406b81860214006806b021d038e26684ee81c3023c909406b858a070c03f80e300d6366493c80bf0f760da41d683b106461d3c15c916d1a9e4372035c1c300fe01ac9198335017e1eec3a4836f01c226340aa80931a7a38ac0168361090a1e7414e9231221a1d940a990dd2272132c38a85ed205d055671386a51e41038607080930492394a070c2491e9501ae16281c30102023c035813320d2422c3f5874f07220e2c82a82eb075a1aec11b832321ba1f643f09145104609e435a8e5505363db2035c2c50386023c0aa823705d60a4c13c87e7236a1e84891878f1eee02fc1df809702de009c0d180e10ed601ac76f83d7208e3b6a1dfd2a11c25055604792851ca2068c73086a520ae3b0a071c2c50386020403f808f02aa34c46998d99017e038c2c98db10f7602841b78de11a9e3b3490f8de91bca37743199139228e1f643f0910b106e208c0a986b30d7216542b386970ea210241df902e8573020404787e7115e09e414982ef0d764a42071c2c5226a36dc11d8d3f24ce1e746d180e306c1055604780332426023c0aa82c5038602343da80a10f4a0ae490f87e3052609e48a387e70fd245b488890dd06460eb41b4908910311f8e01982c500f212a417742b9858a3a947458f6505720d823d2c2c50fc605ac3d28293243e451c40cceab0c663a823dac2c51ce23a2c05f8f21005a121414987e30f691e960b580a11d4905560bf88f2829b20646e9410f810a070c061808f001a05347c381550f4a47347498f37017e02847ed90571ebe08ec01981c3005a121408782930f3a01e4886876508c644e41db8fd30c4e41041dc8fd88f4b0cd405f91291c82024c79b43359ce2024c7034155810a070c006814d1f0e0cd40aa813321161e8c3c680bf225208ec7af47a389363a4c72086a51ebd126e0e1877c82ab0554768926704923f8219ac1c300660cd47498ec70fce49dc13c4155838646dc0aa414d82d2053424d9233231e1e340b58d5e8f1b08ec73c449b829a08dc0b481c31aaa126c3c68d8b1c8245ec11d8035034d1e3611b918f0f1a08ec6db478d806645ea24dc1c30f1a126c0e1918f22ee0a4c13c87e7224635748d38d568937390424d8e128f1b070c6e98da309370db48d3918904f905360b4878d093635540a68267006a463c8bd92848937070c3be8f80829b1e340b48d55029a41a424d478d8386374c3bec36d064e454413e449b9ed2126c942802d22ee162e14984848937374c6d18157865e497a0a6c58b1b31030e061800d010a05343c68e87048e0e5477b82cd017e0084021877b0efa48c48ab90f309360d8406f80e1062e1e8c71a806300ca1a7415287ed101a42841b8815102ae063c261856a8f473bdc123802100861df4879849b06c23d5c8b482c5015244d40468f2d08de060c418449b848e0084021877d0fa205a40b78e350152126c8c780751eae0a4c0df91788f1b053406180851f563e647438247064e0084021877b221a432c10d4787837e473c87a8214829b030c042800d1b8e05343c382c51b8e02bc77b8a031c6a1e3417591a3072226223c6c2671eae3eac7438029037e02fc18d816f06c21e743d287a30eca1f543c683b703da01943028611088e3e7c01b83f29407371c0578ef71406060c0c58f2d21de3b22501cdc71d163d5c16280af011a280c743846f017e043c443879c940705a4479c2bb22ed053600680c31b8e02140a6878784761e7a0a6c0c3001a371c042814d018638d47cc8085001a0c9c77b8fad0f0e3d5c13388651e5a05b40c0898890cb00d4133917b06821a145014787831a06fc01482150fb21f748739077230e469c23b848309023b247d28fa91f46146c81c83b71d0e02fc3b4414d9b8e3e6477b8787029a21947ab47879b8e1e1c3cfd0571ead1e1e7d6808b1b8e00cc193818d015e06fc10a87d90fba439c8799077230e469c24184811d923ea47d1851b0f3e015c09982dd1d0e1f8c1b0c0bf021d053619381bf042a1f74405836106363a1a061c085001a030c3c3814c90e7124420c47ff8ffe0c723c3c2470f0e1dec0e1917104fa0da488690dd06460b141d64787848e012a1ffc23d046e092c8c98f6a829b030c0a680851e02091c19390dd21ce1e0c02180211cd10f0639185af0ebd05360618085048e05320e2c78510a612920d3ce2b034e39e20aace13034e39820a6c0c3010a070c0aa818d1ad635b40e28e41003e010c3bd877d221a45c48ab90f321ba) (q (ReplayFast.packedGroup 6 0xb9e16f82e6835f06bc046478f81ba05da3c6c80d0f791e2e2f986208f13233417c880d06ed1df68c587388ed70be41bb475191ae229a109c213246a0cac7be4593891612cc046458b898615c22b3c47d110d138e053808c899700ec03b43a386da0e8a24dc441088a0f1423643ff8936062c1ff449b89363adc0c98f04893706440c681951d79121605a8e3887ff063c0c68ed4879b0ef41dfc403073f484402341558922144c0aa8577035e16ea19ac0b524310cb628088e520f203da192c0250136097402343198bf21a02151d187103e0e6a150c02508060a7e908804484f300cc03b4213a46a3b420f6c0c524ad069e2d984d50af905fe062815e82ab15dc66a41518d7e18ac359414d8e461d72094c32901dd043e031879303490396065830302bd038626a85a70af9037e08081090a1a050a033c09700561144033406b8e6e1992032c15f02c603342be4021852a07048ad400d801a00840358f73064a0a8c08580df1f4a019404b83191c69037e08580af1d0e04a48ae8fa680cb042c8458f57037e3bdc7d2823b1d0e042c8458f57017e04a4016831b1f4e049c7cf83191c6a05bc22880650f161e843e9876b05420392035c02101c2023c0358091077e042c1cf927a80d701ac0708021001a042c1e6908b011e042c02d8055046e00cc19a81a701260552035c06b0042042c00680df1b4e39a4845821281bf0384047806b0042042c00680df021e0ffc13c810f02160534845817f0f46054414f878c82ff0ffc0e1810b20da41a411b81690659043e085915c81bf0384047806b0042042c00680df012e043c0d981ed02fe362a0f6c10b011e0b140e1908b073e381c7158129005a0c6c11d8e4f1a7e049c3e78e4903da1844729439f82fe06ca087c0e1001a008403580df012e042c0a6908b021e38ac11d87a2821f01ac0a6839f01c2008408780a1022e3b7a087c4850042043c76081111ce1043e070807f011e01ac0e180210216003406f8097021e0b1426581b309361faa265cda31cc2384c845906d1d8608dc3d9449b821606ec2ea81b302d203043dd836906c1043e085814d2116043c7688ec30476126a087c10f0222381a087c10b20da08dc088810e890b00841ffc3ff1d4e044477043ff8252047c73041a389f2168a070c1a301c20efc01043d78c0249d21dfc125025639c20d1c0e10042068c0928e6883470034010806b0346038213cc2c5036606ec3f585d7071609e41d641a38166042c0d182c5036606ec3f583bf24f6007c1c882eb046e34fc3f743bf858a023423785b1077e063c0928ea8877f0b141ff87b68347068c0928e9281c3008407083bf079b4aa46d843bf801a00841df8eeb024639a21dfc10b211602bc8589233034e465c73c81231e41069e70381231c4d03860358021001a069c07041e9858a0bba0d3c0b30216069c6cc81bb0bb204a46f141a78216422c0d38e691dde07a40b491971c3600cc82f81291e2107a608881291d723c442ec9062834f042c84580b303d205a40d382c50fd606ec2eb838b06c30eb4392875a834f070c08581a7006641b482f8237065b043c05f9129053f04a47ee414d8386053214ec5af0bb5038600680b300d6070c010810b01be03846d38d990252378c0f481691f0e0b1427181bb1b1617548cb8de51b6e0adc0c7847505d608dc3db40e1801a0084035810b2116038473482139dde00b411d84850d4a0a4c9398e1a81c30034010810b211601ac10980e1034e0b141c886cd20a9038600680e10041084e08581e9816606ca0d3c7a30f1a054472082131ebd05460e1823b034d038605990b081bf02cc0858de11d4a422c7b2802d047604a424286a51ffe0a4c726812700660efa061c3cf079a1be2035c02100d636fc0928e82810b20dc200406b80423a0c03581231e4d01ae00680210216422c7aa8e83015e01ac717829b03660c6c1c8838f149d01ae08583188043003404280c300d6037c6e38099013a02447968fa51c6a44dc7438021037e08f407082c5243e3e8c7d58631009243d410b40e1847a06fc74380211f320c9c14f821481bf01ac061807f010a003406f8f2d1dee35946b38e8720ae02fc0b58f57037e00b41b0879d246244343b2908902a6132c11d81bf042a085c2f682ff064e0cb43c4837081bf0214061806b01c238d40f48ef700fe0034743816f01be0b143cf80bf037e0d843ce9231221a0544928821483d309247d540df80d63bdc0708e351d0e05bc01380c3012e3e940478085001a037c7649069026606ec845903f0bb23d5c7cf8fa709ee0c6c1c7891881bf3e6405f832f234e1ea43d790f321ce037c10a8315037a06fc7ab8267006a0adc10340e1801a021403580e11dee3a1c14e8e8b1eae00b418d817f037e41a48bb8ec9052607a495040e1847603847ab43bf88ca01e214ecf99064e3a1c14e816910ca3d5c0df8361042a44343ce429da0d2463c8bb8ec91eae0a4c8d381bf005a0c6c0f4c1e90faa1eba070c17f231d01ae042800d00d60384734824700420efc162829c877f3c04010832721ba0a7e873878300910386061806b0122021400680e1053d0ae612390dc853f0a7c1258e52853f381c0d18e41058a008414ecd3f0ef601220d1c24709350386061806b010a00340708247058a027404c81c3011e068c7388f45017e008490f8f4d1e86) (ReplayFast.packedGroup 6 0x1ca42f8863ea47348e4328865d145548e65188653193948de571835d126d48d65808c5901ba272a47bc0dd11ed48ce395851b068d48c6325865719393a4e64a8e93191d018e00f8062a18b144c8624577819a15da916c083042a43ec07a52278c6208643ee87e120ee20dc07a8083080d09e60df8214814b029413c522383920822910c4cf0afd025e04b84772285483e2fe801aa0431c148108754a41b0f0c81c4421877611242105097839e425a905c327223d018e048806300854816056805aa3fb00c430883de86c30d841d851fb891e15e42df51f98bfe10c43404f8b81663e2c0d951f58c8618fc19f8727021147be0e382349ba7179c74e86a31ba547a601d8074a3130934874918905a5335e29985370a72335a8efc6990c2547763198216a3a3130c2724239837e08e28e7c5d30aca16ea8e6c379211d470e0c2809f224145ce8b98276a377137c37c51b982e205ac70f51b78326140407851b588ba40f46ab83f0a353070c3b451a78c3e468e37984f4a33717c430f47738b3e21fc3d844a38ee6128a8cbc6a30c69464e0e190de8f0f08f43c351898fa21fd28c0c029228508e611c90dea2f317c431051758de61bb429351678be2188a8aec83b0fb1191e2f386128c87191c3768642a2b737dc0c28df2a2b3007c88951518e0a1d528a7c4330d013b0e0c58ec2a293079434d861a877f002c00183be9e4b1a4c7304e5d8e3a1cea6cfc4c109c90a861dc82a09b1f045c6c74d919b3e04446c84dad8256049408d8e5c9b5736ac1228dac9d1f092c12e8f249b2b3a3c6ca824b1d01451e38c873aa27f17c4322513784160e3410451338f0220cc8fd5129830e0e6a892c11b247d1d9e3b38216a22b0a441c4828aa21f06fc10b5103a3be213a880c03700b113ce0098019203613ca794cf3504863ca287fc089026a06ea879c2cb23f143be1e2843ca1db061c87f50cb817e05bc0a950c38e4a1d722bbc57702cd42c6860822ca127096c16c5089871601d283cc56902b141d60ca91dca0db062c06080f6a0cb064c8c3506389ae41561e986f8a00315e48284fff8192145c0844fe3832203da7f0c42b034d3f7e46588a90ced21b6454886c9fb7126c234486791aa222c30941758ada219c0ba4fd98e421d6a7e9c7070e713f2e2668fc98e561be27e3c5e90c253f0e07e872b1f7b13542be8d8b0a553ee638287389f6b1b9427086189f5b10cc2354fab908e22426b2c6210c3e00f46b24fa98be63e9613f868288b71a7403088cb108a116a7d1c72b0a413e7e80d84f09f3316342b54f87a12622d27c0c69f0bd619da7bec00f24593dee2a98d569eef00ec03e4f7390be14127b6c7210eb93dae37f82ff072e38927a2c68f1e893da62f386fd205d3d961de91049cc339842e84f638fc6376a7afc54b1ab93d5e3918524909321247aac85b09c93d362a2898c8f471e8c3a64f4b8bd218527a4c4c309cd3d162f48275083e19f27a1c01f00853cfe2c3875e9e6f232c3bb86c6902322a440848bf917e232a798c8cb111e184a1e6c47907993cb62f886f89e4f45343ab4ef384ea3be2712c749055138667128e189dd33a540b78e429c4b3bcc737816f1c49386670c8ee89e43052c94783728ef31de42734e1d82e205ac70e4f158eee232a787c7e309c93c2e2d785dc9e031bec39c88d51def222c45586df0c29386673381711c313bce0b5816d1c013bbe0b78e289dd71c742a7873c9dbf0b1c0e7822e9db70b0c0e38261045d0aa63488275055107560ea81d70df135ae6b5839100ed3b4623c83bd081248142134ec988fa0ef431984089d8f18cc2034ec381824482760cdb70889047608e80f49d7b171c2d14eb98706057a75bc70d0ead3aae059808c9d530b041568dcf83920a226e1cdc31b9e091c7bd4dc384b6090412c8dc29d43195c64d4e9d8d263772749c6510c9a324a478c8f111a53a2e26b8519079e1be2743c5e90c313a0e22584491c050a7e14f84009cf3382c08e8df29ce302d40538e08873f11cc1cf84069cd319cc0104063a352018a730c88511c5395633986b49ca70b240464e518196059a727c03d003539360e0829b04ed39262fd8e418e521be271cc2d30f5a09da71ac4810c56100a717c08b011208bc715c01100ad389e36182d89c3703140844e138a1637a624884169b1712346c54de5830a449407a42f387060b241d642ed85e6021c1764de18aae1d026eec5e70c29376e260852f09cd374e31b8893111123de260852f0eb2139c42c88f69b97196c39c4dc78e3e1cea6dbc4d50afd36c635087569b4f1d3440a83749b47133c27745478a8e355a6ccc5511aad362e1e5841287f3223445343ef87de004c1fc4d6d91961ddc3654d6b815601e26b3c03b08c235961e283f09abf1bb43104d5d8e3a1cf26abc4cf09e1355621980e09aa3215c44586130dca13926a7c4cf09e919ee34888cd114619ea69fc72b0a5534f618088189a671cac1a24d31919622a433e4a4f8de6188430f803d078e0fc2501c1f30035263626684f092330c0419048f38866160a457c3e70c45219625685e290331cac07e83448fdf139c3f1c85b11c51f562f986808f7b10cc2be47bb8f82238a3dac8810b9d1ece39580fd0a9214923d2c5f700351e8e3e181768f4321ac42c84e68f3f0b241d8479d8bee17d400d4793899e15f23c8c6ef0af9))))) (q (q (q (ReplayFast.packedGroup 6 0xf4482a4521a6ca1bfc54f8ac1159e2b341ed874311c6216c27584e90a5a12fc260852115652dc69b286ff16e22f940308c370e86238c423845907b630925b8d36501ba1bfc54f8ac1159e0f6c3a188e306a2216c53384eb09d214b429884bf1f462aca153d34d054d2afe46588a91c991e8e8bc86430da248fc86842a7854e0e243d14a9d897e05142bf47a3a6d22a743a2936301ba2afc03087a3028a15fc1e892c2957f1bfc3a29363119622a4471885b0e9a200c994841b157e39345b981e5063a1ba417b86cd09ce121c296843f0e820f4c6628b710e5218fa5b9ccc1214e32ea55fc74526c61d344018ccd1986371c5b94a9d8dfe1d149b188cb1152106c54e8349158e2b1472690a7157d0d2637f8348953b1d149b188cb11524ca420d8aa51546393454e936d8e361b341e9933694cb4d8c37f8a64a6d34d8c20d936901ba1bfc3a2874d1006238c42d936b108e1f0c20d8be100c21e8c22b8179028a12540cb857f1b6e177c25f84e70a6214ec674536b8dfe0794993831d0dd21cdc2734a6594ca0d2453153698dfe4d8c539834914f94d8e346936286930f6c1a442a7854e4d3697d92c3a6c210fa726c5eb0d5219da586c6910d1e29421a4c74511c6211c58642a7854e0d22587c06108b10d2620d8b01269a1d1437f88e3108e0d241ed8b0da15a11521a4cb17162a429c587405f8dfe017c94442a78712106c153934d06d22bbc586805f87b617a43a286ff11c62314423888d08b249348ef806100be0704726865b06912c3620d93290dfe2c5c58786cd0c861b3c24380b723ed0a9e9a687450dfe4a243a688e3161a295c3f8884700c20a9c22b8ccb859a4b0a3ffca9f19962dbc0f2874305ee1ffa5b9caa516e6079417b831ca6cf1ca49385365a6ca1a6c34c8a9ea6cb2b0434e8cbca6c71a443478a9aa6c3121c366535f8dfe29645958b110d3a0f6c9aec06111c6211c22c535b87e2188a9accbfb26af4c2c5735355937e4afe95f899aa6a719347e95351844e19129a7c35b142d4d36347868d16194d2e0ed8624a6931c246064b0f961a2c3c9a3c6a926454d1624a85daa6870d544fa53419a7e3e8c07e8562a67f05146db533d86b6283a99dc4870da54ce626e815d0afd4cde243843ea66b076c83948019002200c42d874d0dc213a2999c53118d91f8e3f184eaa6630f6c6cf532f8e4e18fa996c3091c914cae2c78e60a6530f2c246843ea64f1d142f4868d264b41c430a53238e8a17a43468fdea6431c8c37c47519f021d4497a531f8e1226d298ec70f0b2a23ba98dc445090e11b298cd27b00354aa695489b6a62f15044ab44bd8ba212f439c4ce38b1e338a98ac65719454c4e1f484f4a6231bec37e8b2ca14b42941bb47b590d21ed2987c35b14454c361ae893aa6170d445a3530986ba2522983c3511695251e1ae8946a60b089c3215303874e4c0a290c71d0a414c0e3928762a60308ec31b52ff89d24bf642d8890a5f70f4c1e2861ea5f314ec64652f78a76321a97ac6511fa54bce29d8c88a5e31bcc376852091831a8c32888c0a5df03140b050a3a02e428c6ed52ed8cae1b22975c52d0a414ba67cc84c30a761e82973c5e70c961a4c79852e583f61892971c7e309d14b868188f98a5bf229445d86c6a5bb1c343518754a5b73e6463d471b8e3618fa96cc6a10d52326a598c6a10d522cc296bc53518a53e662618f98a5ab006c18892d389b21be2968c7190eb54b3e295852101f6158a47bc8f718394b360518d7aa59712b424d5265a4ca0502964c8b3114e19f2963c85b11ba3ee2920d24119414b162088648a587125436952c181ce141247bc9bb180e23dc61b52bf86a2269295ec3eb0406188a95dc6fb0dfe2c7a75bc6a31d6d4ae62ed85df0aae06ca95bc3eb08d934c63a28d30a56b1d0c45588d51f714ace36b88aaa56314ec64a52af94320d6c61452ad86b62872955c8d50e714aa60cf8942a54f1bf494452a598524a861a88b4ea53f14bc5e4529386a22cf2948c1cf058e0a42945c53b0a5e31c2944c7450d1a17a469847898e921e223d1c6ff01ba1e8a943c35116a5465e3a18745166d043e049810ea25702548954dd38c96374a899c70d232d449604e91329e53091c8924e8f9d1e3ca2713c0a31c4d3af623a8ebc873f02741cf432d83260cb20a8c48102a14216122908491db0274476524d8d1a493283cc18f20f13b1e2408ec69d4319347505285858a3aaa094c191025123a605088e8a507027c16c520988fa4762473c479241123860ca88e68243048447051ab803e46aa210c47108414a0609c92049d0f1a347434f818d163e0274ec64b1d3935ae0558d6aa39b0b248e652538066494a816c2c7205949f6220843f099e49ee1e284f4a0fb04d483e52798c661d9a93bc491250549d624e85cea4e7195c7dc527186120d0a937c64f03c21a6c6ee526b858608ca934c0a724e10efe0e3823084330efc10c50f5843643d402152678dee0d1a868c26121a149960a1810680f702ac03d4767877e1d9a92dc11b009149660df823b042949560e1821ca4a31c8c26a85b50a41493e2da8db6a49b0f6c74351b9a372493434a8693197949368dc8d1b0d32331a8dcc68b0d1e1a3465f4ee99dd23c0a777d1b91dde3bb2923cdad1b4a04446cd52438e261c243878d28a3d749048f58c9ea4831a8c3508c98a47f) (ReplayFast.packedGroup 6 0x268434685e90fe22a5e18b902e93431d1437f8c19157629f247bc7450dfe29e460a8c0f0d22079438285e90fe2231444683171f6a40ba1eec3dd15d51da605090ec87bb23dc3a283dd071626821eec6ff25c10bee02f8b7305f50bf6256844085f72a5c20d805f07121bfc5628ca50e864d8422284410032004c10682fb095a3094548869b119a428496d8c8685f74d8422283c5076e1d0c06e9087184a2a4437f869b03ca231473d8e771cea39fc84d885908ea0f7418e86e905fa0bec273876909f620bc4c34b23a6c232d42204ac58dfe106c5919197166e2cac52c8b530d3623348508f99196e2c9a55bc3db25c52a5e02f8b73156e32bc1c48ae300be2a5c65b8ac4996b177c9b08445196a4b2a562c0dd0e8a1bfc20d8ac50d1a4c8c46288cd0d52426c42c90a11982079418e86e909ce14b43a08c8b1f3231fa660d087152a4d8422283d30e362a3a562c7450dfe421c20d8ac526c211141e98a8d0d2223344518e4d0e36323a562c7450dfe343c5628d0115771a449704a97956e32bc1c48ae301ba017c54b8abb196f4d8465b4a9781ba1d1437f908708361a3499188c5213632f4222801900260f441068a97150e079418e8e7705ea0bdc3158b6d1c92327a54bc6ff264e079454b4cbd89521b3265dc1e5264d2aee3a286ff210e106c6908d03158e34449b084c30d22428c22288c519e20f4442c871d25d6139a55bc05f15c6037465783890fe22dcc55b47f18e8a1bfc3f84ab781ba1d1437f841b0d9a121c25692a1088a30ac55b83d10d2223344518e4d265a308a55bcab725d22aea657c05f195d32de22292cb095a177c65ac01324d132be9b0844096e74bec9b0844496e322346ee4b53a32e4d7a567c89f10692aa62c7875486f71bbc3af405f86f6017a54ec2f70e2a1dc21bdc7610eb61bbc1bd857e94af0ba436a48f78d1a1a4452b47a58c4a18841f587a4874b228c7268bf482f32a9c9a38aa880bf2f1c1c589af00be05e425685df0bb605a421588f7159e0e2495c855f026a065c2968ae301ba2d4c54e8c35011a0d6c94383a514392d4e542808d06a20d6c52f89e9074b0e941118340959f15340d948f781661b520bcc38902f21bfc20d8acf15c603745ec874311ee29ec60e8c1f0d22238c465885b1152393460d9059233614b41ea84ea91ef05e45678ae317b22c2c5eb88f70a5a357494f48f7883639743a180dd02d2371c5a982f70e222dc447b8c070982163c6ed885510be0ca42824b718e861bfc348874d11c6232c401885b11520c746ed8e4d03b645e46024b538dfe2d4c5a486911ec52c2e1c48a70953b1bfc3a286910e9a238c3e1885b02e62a742734acf871205e457180dd159e29c45e6853b16162cb63488bd296171d0c37f874d11c6200c42d84e709d61ba41ea934b06392b3e39786ff186e2a1c61087450d22238c1a8885b16b2376c1848c0d159e2c2a501c20114052c2e26a8fa30e563cb46c54b058e524d42567c5630ab213547e1872b1e59299637f8f0e94c302f48e1417982f20e2c4d7417982f22f4a529c4d5054f1cac07e852482f31d141c48ae301ba1bfc20d8179054e294c34688c51196426c42c88a914c2079418e86e905ee139c296874116d529863468a95150e39348538a7e94a71d1437f841b14fa1a4446588a9185230ac72690a71845200625685de854f1d1406e86ff054e1a34462909b10b220040f2831d0dd2139c296874117ad20066e38a84854f371c61441798e8a0e2457180dd0dfe05e4950868d118a426c42c835126d629820bcc38915c61d1406e86ff0fe20c2420d838900be2b8c3a280dd0dfe0a9c53e84ad0bbe176c34881970a5a23143a688590f8613ac0bc83d500ba11b23f8c68d118a426c42c936b14e10a9e3a280dd0dfe30ac53e8c190d222314465835b06ba21644548a191286376c7268c03054e308a371c4ad0bb5148625686cc86930ba4170808c854f03f4113872b068d017e153934d00be0d249818b4706a2451c5fd4349a69a2b9c02fc3890716017c4dd841b07164d8c4db83491361017e153838900be1484371445988b23eac30c46e3a6ca037420d8be50dc62a02290c389054e017c981841b0a424d8c5e783490eb61c645f44521a6c61d1406e86ff0e9a238c401885b06a229949b592a080bf2c141b4841b00be4d8c290834925a22cb2290d2d11629017e9b18ae500be2bba153c38b054e26cc1538bf7269a0a9c1c485208f4700e403e452188361484529870110021c0420d93630e8a232c4548e4d159e238c423874d0fe22fcc0f28b0b00c21e8a585d329195e4db465a4acfa6522abc9b68aa894a74d8c3a28a5316162c6c03086fd11c6211c85684568a434d8c57e8a750e8a1bec47188470e9a1fc45ed806108ae12545f981e50a420aaa400c74526c6238c423874d0fe232dc5588cdd00c207943d1c45719960aaa290c2cd0da10a9e1c582a713760e241c582a72652148497d843f090e1e8c3a286ff0836263c34888cb1152270472689b88a430e24153841b071620043a289b10a4226da400c38b131d1ffe378873a8a430f6c34786ff11c623149448847111a116414d924c854f4d341c482a7160a4ca420d8b7126ca037437f9329083614843ff86e380c2324437f81e507b6200422c831d108a1b8c46547ffa6ca32f466487ff06121c7c9b0843f1567)) (q (ReplayFast.packedGroup 6 0x1c043c4497797ae25c65e3853b179925ae0d685e092d325a44b8859512d525be4bb858912dd0d6657b8a2106b2252a9c8cb5714420d4c4a54dc397060e5c5a34dbb9b86097c12d82491b754e3e04481ba835706ac046538d87620d0a9c5c16703014e2691c8a2f19361954653505586ba41529a7d34f183d4e1e26e857ea70b1a543be51978e0e33d2870d0ad21c22bda856d0ad232d4e0e9c18531270614fc49e538397da14e449d449b98c2302c299894a885311a424d842920d54cce9998c5ca70331542988c64a6ff130c7c0537d8e4e1902971cfb926921ce2818c65717a90e9639783a52061408e9719022a6f717a433b537984de45ac13553778e121df25ffc4c309822ffa785c54d035a3c2a7c0cf811199218e38788630ea94dd647a8756a6e70f6c62143a987521d72668c4c309923342985c64b0d3e4c2a253c4af094e0232436c86d20451c6e37e871a9a031d14680520f8bf6483a9b8cb2b00354dbe1f084f4a6db00f41f980190411218e4318504a6d71ba42b64d7b814235ea9b4c0e706814d9e05190d89ee73dcc469536596362bda9b1c5870eb54d8629683d509ed3d2e3468f4aa6bf07c40fe801aa6a32be41a88b58a69b0bdc38888b2a6971cac85e5347a60e2baa993cfd90d9e3b34366530b8d361bf445588cd264e22ec45186c9052a4c2a863c8691e7e15b2815c0a30d8645523dac5890f6a431c6584f4b8e7240ac7a552e3a5c63a1a9a1c3db1899497692e88888c330f542f28618a65b1e5c43c859ea63721a42b64ac195821a2c348868d158533962c6858f19c925a62c6858f12d1332e2c68ccaa61717a433c4b738e8a2dca982c5eb0e2a1a7c1088636a51721b433b4cb199624a2a975c4c1179132ee37e8cbaa5d34d8c9b252e3a1422222970c6fd264d27761ed89dca5b7149429384910b7d4b5e04485c0a18f0f5486352cb89ae40da961c35514bd4ae61aa891e9187230c2e752b78836431a4ebc88113ad11062478440a5430b3c364529f89ae1be27c0d0a10ad9342639d87410e3a156a658c86b10b247424ebc58f13ad2dbe2c792dc918722144614b11883e3e02586c48f087d20a60e48d0887bf1d9441483de94cf161c7ec4a6386a2298c34e868f14cd298e5b7869114c51dbe888876e95572c3434e868f15552c366588691153129665868b1114b14a2e261856ca513130c811527b802200641f8524d8db62992720c5f11c8133063a28cc0a3870804312453d8a7a257a8cbd34315a944ce34b877c80e301c495b453d8a7a322a876d23717ad43865ab834d144142b61ad835113f141561ad8904a0632c6c48b502186b6284280bc48f0b813eae7d5928b25ae318266bcfab251639fc4b38cd719a13eae62b8c8b0a62319a7d1c4110c853e6637d88aa8f6b41842c487b49ec7123c9684f558bd61a7c33c4f2d8e161df2787ce1b02752c4634e8b109cff15044a9c53512a539ee26693209cef255429c8c669a4302242dd4311861e0c4400d4b1b963634845ab4e75872a1d7a609c7470e8a304a690c34f1295343e98d846a9a130b041454d01919a42848114ced878a10fa664c30f0bee1be265ec5550e812a7e54f868f0d221a2c5504ad1997a1a443458ad095473324347869115453326566869d199133a63948ce3844e33762f886409997163c5ff4cc78d4619443634cc5983e0d445a64cc38b1e14d48104cc18e861d1c68449a18e8e268222bc49d00c2115a65ecd2b0d2e2b3265bc58f217d2b2e2f38e9d1112223c80f889311b64b7489984fb25e92a7e54f8cc70d3a2b2a65ac3c508852a7e34a8697153d32be650865719212b0665786970d262b02657cd1b0d362b2a5a9c48725f610fa58ecb53163a017a38dc1e50e35321e2c68ce2963b4d8458e844496a7017c267927b16a64b0a5b9d0711f8d2d4e02f8b271a9d2cde16186ce8dcf1b9c18e4b2b8e5217f437c4b2788ba1b32591c5950b1a33b258ec3d124f52c6e1a8835d123d2aee53d8a79202e29da4f3d02b0e712786296877d8df61df24edc59519d11c6e462888d05f70bec30c43dd8bee07cc31043a586ae2b5217dc3d509e905e6267803d09e9017e17d8bf700be2dcc38d8389195e276c17d805f214e4d841ee87010e8a106c63181790d220e94466471b93b6017c8439361088a0f4c38d82fb195e017c9b08b1b163a0f7437e841b268e2c824edc2fb13ce276c981930b17f5276e02f8b7313b60bec4f3805f08362aec3468bef17fa2fec5f8858d13c22c8c5fa488391063ee2591c2fb00be421c1a8835b168e4c145084abb85f62fca4f3c2fb15cd278672690e11589277e34d88aa93bb3f1c4eccf551121265e2608ce685f7017c17d8caf197a0f7622283c50ec20ea404684b10da602a423642fb80be2c9c02f8b7300be0f7417d841b071227841c587430dfe27744ec899713be3e6434d903093c30e2c4f349db80be2c9a4ebd0ad0b9d1826304902e932b1a6c54043dd87ba0bec02f838916e6265417e8b22932b421c20d838b132a1b34243844507a6270438d86ff26461aa44dc49958e8a1bfc4ed89e113ae2aec4ca43dd80be0f74593c2fd07122c8a17ec48705f90f7602f8b7307b92b16354870d0ea926862618a6491ef0f6c6a847f1844e4d9a1eec3890e8a0bec37f805f08362f641ee88f70fe22a1455d8c1e8fe3130c3a286ff0e0a) (q (ReplayFast.packedGroup 6 0x14b487f821319821bec15493510e5a332c7304493834e4ae41d290af27c20a6c9ef838b075e50341ee86210de613c429686cf05d20b8403c823527ea50041368181026e051424982138cf6084a249c41519820e2c15493510dba125424946dd8df6332c2e78881101e22ac9e793da85374ae40d3940d07ba17cc30f83e505361b743ea91ab08724f642e093868dbb069c95c829b0be6187c1f2940d07ba0e9400d90af0faa4e1c21c85c0853717cc310838b0db9069e95c81a7233649fc0d7cf5917ad069e95c81a7053614b40d786ce85374ae40d38a6305361fac367838b149e0f741708c2119fe05f484891ab0b05308617482e127ed1fae36792b905362c6c0d3838b276e298c1708261184233143f59397272619ee33d8a8498430a6c95c81a70716298c1708cff16360f5413093b718423316662855f035d331695c81a70716298c14d82e905c233fc848807927f930863f593971841298e36792b9034e0e9414d8b1b05d2099c03c93f88e5b298c52c41a7834e1b3a154ccc515d9069e5ec92b9034e0b849db838b076250240738a4f05d233fc84883dd053646ac1f883c305523eac396857d0b0e218a396c2e11f560ec4a0480e7273e218a154d3f12681069e95c829b05c20ba49db838b07ba0aa40d3861f0bea4fca0d3d09107e246ac18991db034e1cb258dc6250c4217d41f843a5a6ca2c6c1d242a997b23d641548c8a9eb32b8c6f7c35116850a6e95c8201238600dc136827105860ba414d86cd09560232610cc2106ba296457389a115d5308649d893f121e4f3c4d0429ba5720f7410091c3006e09c413682c3046a0c8c17486210be6425c37a803b001e293c11b81690716503c610810b27ba050c09f8fab035643cc3668c57090e05f414d4863978e2f2443186a597a21aa45e9429b9eb22f649e98f9b1f661a946f78e5b0536018a352c7530ce6395c3528eae9eb33bc473e8f611ee23d647b7818f235d503e2b193dd0ab150361f691c29e1f3c3c0c0540b87620d0267fc6250c3e098467f540587da0f9495c82e114da0ec4a0283e507da29b400d8f9f2816158407f8d32a81703e4a04c34104c21884a03c6f50dda0d12a02c5f703e6500e10f81d8a803049c13653ff84460ec29fcc1ad0302050c09d854d1c3506be17093f927f606ba9fec1ad03024fdc0b353fb89561b329fcc5e3243617729fbc08d095616a42ef4997932e299293fd1790be2089c9d5820124fd4f7607e83b11a6530869fa93dd18414fd625b86cc834f069c04653dda7e21b342be8487096d4eae3948644a71f014405c4f719ec24f747b8538d899e134c0b3538b8bee07d431044938926006c9d585bc99ff1bd4376938c90c713044314c21a71e4e2a591cb23184233fa9f9d3ab00354fc662b86cc9a0f17dc683529f86124d2a921c72b253d465e9219196a2fb163c8be53ef835a154c2ee81810aee13c295cc38f275127e695c89f906ae241295cc35f25714cf699e8ae4a7db081c0e3934aa7374e6c57153eb860239229f4d3cd0da50a9613a82a4a7cf19545e853e5978e14c45e453e38b4e36da33dc743186a2bdc6178b9117d2305413a87010d52107c33d533ba78a4cea5e0c7490e8a2f025dbc7470e922eda9f0c3e509a213d29efd2fb08854f3e34e869117c91b769de8ea90db92ae681693ce955f09cc3414a5d955e2ae42618a5ca59f17dc9674ccd999a27aa9e9d3d320094f763a98f6ea7b729a44648a5ea7b329b47e453d795ce474457553d5891617029e9d0070ea63f72949d29315b54f463778640a79f190c9be83fca70f056c9c34fc989aa3f227d1d37d1f454f1604593c4a79b0b0434153cb85820a229e4cb4306ae24da9e3d00b058a0baa9e2c08905d54f0e0e4828e8dbb1f5436e933b0fa94f060628100a76f17cc6b287d4a3570f1400d4f9b9d2a3d847218dd51f36049414d91aaa6b72e7429d8b969a0f004400c935a85531d0c95d8a9519ce0aa45928bb5276e341a410c82310414efe05e80f0a77b17cc34146dda5f610f2154caa3152a16345d388ef0dba1c341548d24a7770f4421e53b982060d1a9dbc2f905514ed69d792cb959a4b2a95dc7012575415607e934b1a6627d6165822e86b30d6482a891706be27d280bd0170b054ece1218a20a35f02fc1ec91af07454ec624884129f673ecc3a98faea59f1bb437992cf00354ebe1808fc8a75b39fc5424b4b969616345a653ab89ba056c9d58cd1961a160a4cbccd1132d4eae2bf815b0035298623e8a60a7532b8c9cd8bd6a74f2d745b1853b16d5333632a8a8e96fb1ca453686f884272df46968ccd1a1a107c1094e7f9cfe2fea519cc9f0caa28ca9d2c8a30cf14e8e1e1801a9cff2d5c5c88f6b186939de73f8e76a7432ba41ad8a12a043408457352d3868e403e06486f8a017021c1d847e38dfe1f8a566c72b25a52b261828307003529b618593a094bb2b345648a6d14ba2abc2f5870d05f21c044244feba01e3fac3a9900aa7430c3400d4c57891612da4aac95512a2150462b49558a7e14ec4aa539f99962f32673cb91072e2d5a610c58f19cd14f629e8c60981b30846068589182d4d3e9a78aec89374e0c24d530f95f24c3c61e539d8e56136418686f8a7370d6c50652f999564be4631539981fa0a9c29484d708254e5e07e8340a72b1bdc1a15393929a30f41ae8af88f13) (ReplayFast.packedGroup 6 0x9ba4b7c1b10bc525a64b4896f12f1435e05190d6a8bb1c443a183971e4d510e36694430d9d516e93586cea8b3142c1fe43d187a215d42225457874e1fc26a8cd512555498e0089262a8ab07ec310545387ce13ba0d5c1ab003551462478318a89f1c843204b8b94fe30b413a8b8aa89b026c3cb544ba83e093c8e55449899e0c240ae922aa88f1334a22c72b01fa149aa21d2d11d9a42a2a20c36d0ce62e323d9c4cd0f65497626185e907b6477c20f925ca87f0e5c17f8370a87b03f409f543b8bf21a0aa1cc4ad08c950de193821a9c2f05c40b58e1699e73d440918eb0930b452c4c2453399e625f42998cdea72b1bbc9ca54358c624fdaa19cc3117160e5c5a85279890249e251bc52d0e6e1d0451b50098122011a20bc489082d3ff62ed80b50bb93fee37f88aa9f1f195c5b94f859f0a3e347fd863320113e167fe8f850c563e3a7fec6310c5a3ff275ac6310c663ad2732ce651bf539b67058e6b02da39ca732ce6502da39b2719c2431c65507e011941ea8630974025542f804601123fcc7cb0ff1343e1218d0ea85b0304078542b8be64f3490d41d583aa0a22a14c38300c9509e14b82d2a84b0f241f9542383aa4262a10c0432397472c169541f849e010aa0ec6970d262a32a0dc0c9021133b62438ceca833057ca09c00f2825505e17f83729b1f048c0cb8dad1b1d505601e801b07ca4eb286bd0d71c4d38e60e082951c71504e00b83f2a823495c007917aa81f073c163822ca81302bc16182f0a80b03140815401815a06ea9fec48d079610629fcc62d221e1f844508660a7ef1dd420193f58016437a9f9c3c516194fc624184770b9d4f7e24186b88c73193431c460d8cde18329eec5ab0afd4f6e5a2835115c94f5e07e8140a7a71914536934aa77f11c425053ad807a08329cfc229040d4e3e0ff92dea70b0894046537b83fe45e2322c5fb081a19129b2c6570d264d5e37e8f010db21b5c992535183fe0c829a0c7070d521d521e9c6f30afe160c1e98b0ca64f123c21e531b8dee1bc429253118bf21902565c65115954c1e23684bb085a11aa97bd2b70ea14b7e6af873aa5b710ec2be514b9d6e452c74e52cf901a0dca95cd2df0ced4a4e01e91aaa44f220447a85cf0d7e1d5290cc0b5224d485e0519216a3fb081c1c39098a35f11248fe42b986560ae289ac19309fa4efa892c47f130d43fe0589218a1e70b1c046428d88f20ef420041d7851a0a240eb8680a007064c80150b38162174c62b445f8156121c22f8077002610f279fc3951e7d424e04d80468c1b183413d4f878d2a3e1a6b3c481037e359a838c15f0afd41860a59060a03b0be41b95015a0e2477a7e3c0dd09d51de63bc87389f67468c3114dd38e1a374a1d1c18d07453e6e346937a9ee31a347e34bb78e862eda5e0c74317813d8638093108e3f1c7c80e4f2589fe489a787c6fd1e490a8e0c382a29def0c9c13c4e7fa30e1fec8494d678c6640548ee4d0f8fba1e040218003042d0a7e08a912520ee23440048001053d33fe01a90b2998b1bf44ef4cb18dfa3bda610c6430c8217ec2084b4b8e1214e439c4b49a64e3db2593c8d502964c6a566c55309e1298e32893848f7f130c06b84e70f7e42e252ec5ab0bbd23c699985a725ee31722e8c8f11f7105ee2c688b680f30e3c1c880790a4205ea2dfc3b1068910ae07f8527276214920d5ca6d159905ee876807902f6069e1f391a682f74ae403c81ab07ba174430f86f30dea17d421592b90ba2187c2fa86f50de60e2c1ee81a7051e01e40d5801b14ba05ec06780f901f616fc431d351195516fe2de8559075e0aa46658faf1e363fa41b68b7e82f74ae430f85f51a1e06ac062817b0b7e156409e45bf8bea1bb4379919b14c6119425490410b7e4b3a2e8d2b900f206ac1ee83e30ba21bcc37a88630857006c9c3815b019e160c07d842b0b81218e2e8861d0be21bd4379807907c60f541c592b9034e1e9452e8b27019e039c07c80fb17b20aa46658862964f1bb437a80c50e5a05145ec8b492759298e843906b0a55297637686f30a5a3eac07d92da8fd703e41a3472d868e4ffc1a246dd81fa0a9c37b8d328ba34ae4310807907c60e2c1ee81a70356006c3f583d5164e1cb436e855914ba3eac0cb85d094bb06040a1846304ce1b5236ec0fb0dba118c89a86d504ce04ea396ccc1028a032c066872d0df214b42ac872b0e4e29745ec45d18ba229b407c8493027e098c1a345d1a576174466082a9186e303454386911cc117469d693570552298c2e8888110ae4f5c8e8930694bb2d2c73f8a5c969725dc5a4d3570552298c6588bca94c716345a5835115d51fae26e815b164e160a396c0c502fa04f236ec469095212c4046867b85c21b3a249c6ef0de2033a0d3c0790be6069c1f3861e83570fac8e141a7a57201e42f9861f0faa359c22e842d034e02340d582e9271d069e17086d080f30e4495c807907ba069ca0690ed0537154c7cf4079a572069c9f0940d07ba0a6c9f992b9034e0a6c1ee940d00f217c424982130749124e1c590af0426124c2968f9e89272f5c5ec82a90df63304665872d11be22ac4eb9293072e2d22109c729044e190203cd2b9034e0a6c1ee838b051e01e436782e1280a33fa03cc1a7234e069c95c83a5215e0a6c9ef838b075e50341ee84930d9e0ba4133826100f24fd478781971f3e)))) (q (q (ReplayFast.packedGroup 6 0x197c7044009823e46d46c2809b283e1dec88b80f301ea00240418400a36b047c8da8473014637946fb85331c1d46d670491b52977120470851b58a5a261c7018037051a100470383b7236948b608f832b037e496491687dd0fc241dc41b80f300121002845c09d008d197e2998e0b024e380c1dc81391c22054435f8dff211652ec6fc45338a66380c1dc865f006a37e470886bf29770954a594533806e14b423983fb1c2205443158dff0e6e52ec20384f909fe37cc099810722f6040c85a8265019213c43218532a97705446ff86bf0c56197c00480ad106620d483b889f00d608dc124825500a645ec6fd8df9021637cc86884ff064603ca32fce110c5638d435f8835113e01ac39b82370492095432f8dfb1bf218140e39136a973028c36284a4a96f054470854b584b20b62a59c62b1b8a38d45678660a94b097c02454a3877a239c41e91411c690f4624783d0a42f0eec6c68e02a39b383c3608035293a18cc2409217013e37dc82f8e0b0e6e199444d9109221a473290bce0f0d82527490b94a2a93b091470752178c6612048a0916d239b100c00591dca10b028c121927899db11746764e1b813e06246d5433d867a37f489c87e110461acc33486731c0e15e4843433d89220b247298383015a15dc6fb81851be6146c0bf8e1b067a07561c881d48f4f01fc316824522721f8441183b30cd219cc70387a7210d1ac6360862d048a06f40058003038637f4164828b05220a4c1c182d71bea1fdc8a091691c6a011c7028d850d623834241818f199d1ac6164849121fe394c70480ad08ee40ac0c18df687671b0431682450d621d3c84281c31bfa0b24a52821b06460eca842c6c10c5a0914a5282169b5718b41228ccfa1be08e40e18df9239a37f2526c62d1b551e9e12280830f4e12545268e711bee060c0c48cce949b0f2c24686c10c5a09147298dfd038644e484287dd0fc2443414a907710461dec6fc86b30cd24ca422e8e03064a361481c916b293a41ec27c84d5021637cc67f832b017603ca3d3c6c10c5a020c70481511c0a12341e587a7296638045268e531bfa44e43f088531046485c35984470cd210faa59c195031a333e70685791be91e9e1e5848d0d82414422284470cd212843d3887d10a1293670481511c0a0f2c16686d10d8218b4041820f296637d40c1818b031e37dc6f98e0d0a3615d49fe8a4d0206041c007832316fa086c2fc87e107a6214c2239216949b02b409a81b104de41647058d57199e2932a59c62d010615e47068193031237cc6fb80c502fa3ae46fe91390fc2214c41184a50b221adaa58c47123fd52be6f98e7923e152b63a785c0a957383c0a8c15104b6389a0a8c62b0d86028c23987f70fe61ff48a0883910a638d420381510d6e485c25283b7077a163c33484471c0e2c3470654a79bfe1b0c11b80a31c1e529ca54c8350f0638d40028046a94f1fec16c54a5a2da528e3fb82d8a943415c11d8df8a93f1adc75e8879116152767089039208213e428d85110c4e38347058483293a38043a981950d6e22c443c85a30b8a17246fb9059131a04cc29e549d9c2202c42448e531bfa40e428d8e0d09064104313851720f6383c04682cb058a37ec7d18dff038617e412282170fc2208c35986731c0e3b0499480c508ba33fc9fccdf91b8a4fe2a4dc6bf0d8238246ff82c5243d526631983b909021022a4bc37907224262a4ac477013a096436181c50095485690a852aa9270ba436a80b104e12ece3a28bb28a7b255429e493992722b941ae8be8a9230bfc712548f969e0e5c5c4548d8a1e141c37c54898a2614648604233a91208caa45cce71879370e6738dc30a762d341cb8b868c73179c31c516581324592a44d1ef04e1440e5fd89bf01ba2bda699ca6d1a652ece3a3874917653a968818ea5089a3822881c4510892381a6dac09d220636d29dfc11501e941c60c284ff01e93a3e23985cd09493a1600984129c6716c43ad4e2d8f5245148d2444381fa156202fcb0d0886017c838484d889236d4339884d1076108a6dac449277d36ae12591fe9b1b00dc02b4d89878a0fd26c3cd8d1b5636241228d869b57092c12e8e2c9b1b38f47198d8c9b3b3a3c6d58db49b2b365448247a189861e842b54d95942e067c4c44d939b2a364c6ce82431d093a06065815e9b273a041228d929b5b4f343674d918d322a226c7cdad1b1e3642a43c34f126d52161f783f5078a11a2a41c5510e8134063478d00a9031bcc377863ea74b130429884e69ddf130c06b84e69cdb3bbc736528b883e1a3c945856a9d03092c12e8e80a6471bf499147ed8de21bd431f42a5854a09d49d287eca8ff089c1375009803e199c80488a10f0951f60ed82be9ecb11e47b2547b828e05248824e2382de388aa3cd11102b137166fc86111c0536e66dc86731b8906960b681a4a8ef203480e46e58e4217e431f42fb897e1b9417d51a387ce468c45754758e8a1a3c4555473802e136ca38c15f0b053ade4de89c11d6e26e24f3c9e71ee151be296905aa8db16d4946546b8c920ff4340546987b63dc2976c69325d9519e2bc85ba817b02f40794b7186362dc446250f1a1e2184aa32d2110091132e23184caa8c71a4c798c5e71e612dce3468b72a8c316e43ad496f896625ba4eacc590cae317a4d1c9d501b2268aa2fc101002a08d24bcc2e10446) (q (ReplayFast.packedGroup 6 0xa347008e110ea6064405692811c1613f4410887b1d7a382440d904090430ecc76f8dfd1c22120c1468e010ea6383c43e8821091212347048e070d7e3952410c87d103e0ecc76f8dfd1c22120c1468e010ea6064470780ad13de47dc1188dff06461b0483a86b51caa09d4703902b07961f5e8208e08800f0ecc1468e011c1e09946ff8329000e382c3e9c11f0f551ac61d9828d1c0237cc0c88e0f1c221d4c24186b104ca37fc19486c10742208435b46b19c22120c1d9828d1c021d4c6f981911c1e4a0470584fd0d62122470486bf293d1ac624183b3051a38043a98e0f015a47dc8798dff0d821adc45888791d7a382482384991b8a18940e943b39c1e1ac40938e0b10561cdc6fd81331be60cac3e9810b006e38443168237076637e40df910f0fc2228479286650cc6381435d86bf0c0a0f0c70483f520723d343eb482b806e48921d9c6b1024e382c7078dfb1c2218b43e9823704ce37fc36083b28d63383c6fd8e110c5a1f4c11b882b159e382c9fc82671bfe0ece39b86651136443441c9437042e53b470086b10cd20eca567ce111056383c6fd87d3046e4fe409c92449057380c7078dfb0c5a1f4c11b86bb0d7e1b047048dff04ce37e46e2910f0fc220dc450882b1c1617643eb8e05077252fa415c7370cc51f4e6fd80ad1c22016c4158dff1c1e18b409c81331c1637cc12487370656086c3f088a1159e411c3e98e08959f18b433190571b8920ae707862d048a1b049408e0b240a04cc6f987370656086c3f088a10cc9206e0098056851b02b4415805710560b2c056823704ca37fc707881b011a3814708865f0c561b04704833520be121c7068e0b1c0e1cdc27d828d159e1992415c035006e380c415823704ca37fc707881b1c0a44b61dc8e110d8252ca415ce0f059600441178037006a37e46e2825522ce28a240dc0ad059602342448e091c221afc2468e0709223834237881b1bfe1b4412d80a31056382c09384671d063132415c7370b8e1294427889d0cce01ac302862720e237141e1803707ea10547a68c88903702b4165808d0912099436694088c5f18bc07a47d38d7e01aa13ccd8b1c0d07ae20983c31c05001e0c880071b0a026c08d8259225a207c3fd83a105b244bc3538e10800f064405681392802049c8b580551c1a380c6fc8013000e206ca794007a24620ac00384f907fa40e47038e091c1e0eec8d74007832203d47f1810b022e046c00080071bee3614a008127015a38348b5805b1bf208dca7a881b103e1f4c8b682791bf609947078dff1b8a07ac14a8dfd21e611bc244918701463822a7ac19129e70e843a98e10a9e313fc08f80f4a9df18b470842999be6495c0998298a9db09040518e09011e44e410d82171bfa06fc6fc83271c02394c2448e11239a3812a17c191065e20c48b1916d000e08729dfc1c30472437c6fc8237048612646c252cd85860b146fd8e0103860cbc836c21d21f641b24c6c6c3259923c67088481090611f47028e0d1c0e142c705943b0a16421c4c685a70b6a416497c86ad11e2328a08ecdf30c4e13e40e18e0b023a38041628dff1c221c9c29387a71c1d04760438191065e08743ee907701ea047408580551b0927ae3138037007a36146fc8e79013a50bc3bd910d13d637f41638dfb047a443a4f5cdf90c4e09cc9df8dfb058608946ff82bf052a093c4f554cb830a061ca44cdf306723802807c0c7201d4efe0e0823d042d43de05b94caa1ab02bc6c28023016637dc05b8e09011e021c0c2811529d637ec86a847108e652247038e05045e08d49fe8237064613e402190f7277d43560598df7015e361408a8185011e4354a17548988e211cc23a8e071c0a3834a4493fca9d7061479454e982160454924c1011be509de14a924904ed539e08d80f4a9cb189c203490d9c161cfc09887371219538e28d8e0ca3af11d48eb54e188ee3822a6fc5830b8553763348290843346d410c54db815e0232a6bce0d29ae13ec70581351bee0624a68808f110d53661b4816902bd535e07e8bc8a9ab023c025942f008a091c6fc801d1bf6071c8d5449f808202cc09d94d101fa042c04780890842471ca6a8e04884302dc70480b31bee023c0448e031d0647143bd8785104a214c210849f0aca17142e585bb1c1953561de92111c1d534e0c38886a423097c201921100955346a6894cba9963822a68d4c91b0a020423780fd0216483487ac323238e105c2088e030c4e1ca40618025066e37ec12390f4a99304dca6894c91c11534607e847308e23814a67c3fd1c0d533673894cb88ee3842a64c0fd1c1613cc906d4bb1c0913ce81c920d082e13cc9f2905917ad531e1e59038a98b097c7074e4fa3b6393aa61d41f008637e400e81c7004a006c8ed8e02a983042c09891b31c1552fe71a8e10a80304e42ea9400a97b06140c18df31bea04dc2869404a91b382c09b91b2a45b37cc09b8e0aa36b18c470749f180460f324f7c1c71bf2074471541d39bfa37e46ff82bf052a27c20e8c0110032074c0e891b5039e076c04480ad016202bc6ff82bf13dd27c612889f093df073c6fe82951c1638246fb85cd00321044a4485e11c1e09444f751b5a91a10440448056a0e3071c131822e801309349168dfb023e0024419883720ee1e1483880f301ea37dc000807f0322064c0218e011c1a361416590ff1c1e) (ReplayFast.packedGroup 6 0x2743a991bc905f03240638015046a20bc70292578c7618f437c482f802a08d47088627045a03146fa83fb24ae4e146c2882f27f2063c706848f0916381c70489f1294d20be24080bb002a027470484870916381c7068e0f077a15a420194a3105e37f4885883b20f2109c1b494dca7f34e146c28e11090208dc313876ca70b384424083fb046e001c75a8df71bfe383c0c1809f230e4a063fd881aa4af0054708822d011a495c6c2811f0162382292bc08d011e005411a8e11090208b411b8627018a37d43b6808d030637dc7388eab294d49167048e71016e02c46fb8dff1b0a0454a1849f19c0a08d411690d10c4e08dc75a8df913e23612916c3831be94896058921ca423383483c8e06a40b0c340628339212d479e1968df2a12f0e2484b8384a35f1d6c8bdc6ed0d011646316824b042e1f8442988230b213ffe3398dfc9f4717f47d18729045219027d1c5fd002a04247ff872721821902425c5fd003200544258df302123ffc207872721823e8a425c477013a189c00c917b235e37ec0e78dfd1c1e1afc8c3888710fa212c35986690ce6381c246843f088e12828d7d17b08ee02740de883122da0cac10e517b832606140c88e0d1bee38042489284a0db1404319906ca2bf11dc2408e09243e3812077c191013a04540779125225b45a486f5125813a0112077c191013a0004077912321bf3d6c70850938486424a85acdfb037e38148ee87e1106e3b1c85a8e0d09f6140491650b59bf638140df91dd22da120408580071bee119c704809d2166382ca5e8830a16702746fd8e05037e47743f08853000e37dc1468e8ea0bf02640968044a0a70fec321502b8fc2443441b877b080600140244f25826a457a75ac2650c8513ce70783b31bf1119e24581d308ce37fc70780b11c0a384436084f3208e12646fc8251024d13ce7078e051c2218ac6ff80b1011a13cc8798263044a37f415f8df9052a2a3a279ce051c2237fc6fd91cd04d5119e24580b11c0a47dc6fd8eb50c862f420e9ce0f03a60f2c70383c31c06004c24880071bee13cc70484671d4a02742388f251c2652f4313902b015e47dc90180571bf637f411b9192a05738246ff86c50da23132792ce09000e37dc70585cd0bc63112279c1d307960f0c7928e0b205637cc28d84f2a057074c1e183cb1e4a02c40098055000e039c09e4f2588d642ca0e9c491000e37dc9d884110a16146c7058df31e4a37ec7088e0f20563824058938503a540ae23b902a83a7383c0589047093243cc8fb91671b8a074a815c185013a173435f90529e4b001c6fb84910822146c6f9818509f24ec43138e0f047e0cac317423f847e09146fc90571bfd2b3e8739254814313e4208409d813a02845674efb848e1d9a72ac2cd04d538ae148844506d23bea713c09f01362b3e6fb80071b09292e04d944b07360a4c14a8dfd06d240b2524c11b1b0928de12d8dfe93f721e4419489b823637ca43dc481090611f4702882b9c1a516470348218652380240dc6c105b1201e8e38e028f4f023472982cb058a37f46fd8dff038653bc04d87a721bd1646125846f0922122424686b71c1a3824703809d2962164425247d38c56519420347ad80ae3612358c3391be6046c908465f9c1e042c2398df30cbe361404e813b04be02cc025877b22121ac46fc91f71db6189c8f384071c0e14042478e0c8d63361412b82c30766023232fc265015e38ac299c0af04ca0b0c11780571c1e00d401b9167006e00d46e28df904ca095451444df84a637e21d9c4730046422c3c288530ef620e4884809d1c221afc31584a5073e479c703848f1c1a163c35b4299866e1be48ed80c92036137a146c6bf1c1d049e70183b92965047e13280f5a95637fa004c65117a1001e70783b3051a38040038e05023e098c32f8e0901ea00246e281271c16417c007862524ae2d940f6c3291be5049e1d9811f04c637e40048e03000e381407a8e0f0cbe38241468e01015a0a6419481ec80130ecc08f82651bfe098c6fc80071c0a0a3470081271056382c0998df3065213fc00440f5800e381470783b3023e197c704828d04460cd470680f5024e20ac70590b50dba1cdc27d8c7081eb0ecc08f80071c0a03d4707826304ca37fc8968e02823f03d41d9828d1c02047ca088df3065227ea08fce0f01ea4a047058737000e38142998e09208e380c1d9828d1c020c8c08f8df91b8a07b46f9833f0e7e29248b38a4b05ab18ac70841ed832213fca7880090f6237fc41b82c3224a0cd4706411f8646001c7028e0f2502382c2998e09208e380c1dc83b3051a380401a917b1be60644a7887b1106e52fa003c00701eb08dc70780ad04aa12646fc40078766383c0568007026620ac70180f51bfe099416191f72502487c2468e0b08ce3a9451b40f59c1e0ecc0038e11026620ac1468e010d8207b408f80f483db3844701846f092212242468e0d1c123a940ca898c823f0ecc1318df9051a3804056808d21e6088c6fe81ed052a07046fa82d50f5a469207ac00702664812003c3b3051a38047078df3000e3834a0084911c1603d419487d281eb0ecc0568e1123ee37fca008e0b051a380440487f7100e445c83f81910652047c1d08e2701ea1d3c70484f90bae1702003c3b3051a38046f981911c221d4c3588007100e0ca483f83a08d6337cc35886270766))) (q (ReplayFast.packedGroup 6 0x8c235cc6ad1c0a16146fd81530116005c11284128d5b1ab46c282591c4e091424091870ff6389c40d8e0e8d5b03146fa81530b0a37ec1658e01058e37f41b680c7070a021c00792131c4e38e46fc8263140d16160a98087001e161411b82430f591616713824502a6022c00b85851c1a120c3568d85047238146a38e27232637f4164920b1c0108e67138633047237e4a5591cd1c111ab612288312282461c87386ad1c0a18cc8ee911f0016000c1918409222613e408581068d5b09140a9808b0b4b47fc8f0862703d700940f54585802e161423b84811c121ab470245859c4e09142c28e01048a054c045801725363814319920a8b0b389c6d58e0e848b054c0458087018a37d403f8083030606346fb8e01000e4a141658e111b0a37fc6fd8243048a49e470242919e4a382a122c7a71c1d054e0628df5002e0a442d28e0502a6063c94d8e0c82a70a4404685851bee39c47088eab1bfe11dc122808f02a638044178dfb0f6e333a2c2ce110fd21612356c51b207116160628df503061edc2c28e071c220914148808d011e20bc6fd80bb002e00543cb9187222221f435691930d7237f43348e2a8f6f16947028291002e351a356c0c51bea060c14885a51c0a005c3a78d47105e37ec0628df505220234047918710fa1e5c88885a51c0a16147038e11048a054c70080bb002e447c19183b506d205642b284450cd21acca4d8e0e8b4b38441228291011a023c4178dfb018a37d431984810b491616708824505220234047882f1bf603146fa847d0b0a381431985a58b4a37dc0c193f68b4b023c2d0c00724f236122c2c291002e10442c2874f1c2211f4148808d011e03146fa80c709f24234706818f0ad21e5c43c85a48b0b384423e8291011a023c0a98e01018a37d406380bb0b4238142c280ff211a0ed47068369031e441c83c45858b423814708847d08360914148808d011e054c700882f1bf603146fa80c90176005c20c86270b0a537c70645a19c2220bc6fd8633048a0a44046808f105e37ec0628df508f24fdc0c18df7000e1d9c6c24585831e447c3cb832322220ed41b49078848b0a444178dfb048a383a148c82f1bf6109c4178dfb0b0a0a446fe846f02a638040628df50b423814248848d1c1a381c708818f0ce61eda2d0c82f1bf616141488dfd1c22070c23780c51bea477431987e1232620dc0c785a11c1a0ef42478e068b0b20bc6fd80c51bea032404e8e091c22122424584871c0a38342c28e070c6615a48298c78884f52746ff824729423612148c46f105e37ec0628df50522063c0c18e0d1bee12440038e111c0a36143198efa852311bc04481531c0220bc6fd91871062439c43e91411c22109c2468e050c66168400591dd046e52746ff82910cd247043594291802a0de414845a188de100a213c0c51bea11bc4178dfb0f2e44447088831228202ec00a8e07084e0a441b490790b41109e7038e1108de1e6c4208831228219a43ea84270ad2168670684911c0a18cc8f2442788de005c0078427084a0eec22383f31c050916122824b1bfe536c6c243a38afe11120a9c0c51bea06344178dfb0176005470883a3011e02740468e090912122c2438e051c1a381c31987530ad21ab427d8e0b02a622c441f93df11ce19a488a8dfc82a70274704848b1c1a121c70385690102444443c81530b4205a42e281a120fa37da356cec913f623821d1ce11018a37d40c6882f1bf61ab43e591870f2e20c4873887922820e8c27c87d71c0a18cc204800b24011f5e27c80c51bea063400b851b0a22383470587531d7a1f5a1d1c0c51bea06344178dfb0f96461c43e90e7002e21cc70683a30c66105470243a38ea620bc6fd801527be19a488a8dfd24aa0c8c1d14873905e37ec0628df5031a1f2c8c390e7002e21cc7028633064e482c92c949d048e37e46ff90571b091f2e06380c50906120423e8e0d1c0a381c84693fc8d5b384406280170c4e1ab439387210e52041c1d187cb08ee120470490391c091f2e33486271c2237d40c691870f2e21f43e586b90ea63834a28810b031a02342e085c5036206a46fb43a3818a37d44178dfb018e005488a8dfd064e0e8a356c6271c2203146fa818d072a20bc6fd80c9018e02ec00b800f002a1be42fc85f1222a37f41c281c306da1ab48d2827d052619cc70387e90f2e464c888823702b208242b28df920d6078470687630ea62ef23f4c0c7018a005c2418477090238347048e05211a40e2356c0bb0fd2451488891ad02b2120423e85651c0a421c70343a3831a0e54139836d24aa0e1459f87dd22da207441886ad074520be0628df50192031c4178323067e03e419c86f91c0206348de8e052252089c2fc8e11240a4a442408dfd06da46fc8c3881f22a53e2e7c58df6a37f4a446fe800f011e027404680531c12121c6c28e07298a19cc5045129905e0ce4700833f018a37d40649129011e02740468e09090e122c70385851c2238343b185690ea63202894c015045e46f470280c51bea20bc19c8e010646384411b818d002a12048c3881f0ff6047c70491bf011a39c405b8df71bfe47b4894829322a60da41448dfca37f38240c6848b237e383208fc481046e047c6c2876d270b18ac70751bd818a37d441783391c02063406380c9067e1be407f8323002e18ec20c8e1108de12242488e091c1a) (q (ReplayFast.packedGroup 6 0x13e410e80c71c1a07b40508df5017600541228185032237dc70085d5065a381c07a80891c22031c70685d5043a011470280c5002a0ed411794a70cbe06ea1dace11008a38141de821d018e38340f680150c4e383c358815113e237fa07ac0451c0a384475580f4865b123ca334245a23a1e6c3ca8323106e001411a8627119d08760638e0d03da03146f98e09066a122c6fb808d030a221c3bd92451c1d07b6047809d011a122c70440c7808a38140628df3002a140410e8dfb03da0b2c0638323045a08dc70882451c4e37fc86882651bf2383c6c2802302361f4a122c1ed018e0c8c00a821d1bf60b2c11a8e110c4e08b40628df3032601147028501017644843cd811f106e38244728e07022e48646fb40c7843a37ec0f682cb018a37cc0c980451c0a140405d9163008a031c70241ed843a37ec0228e051c0207b41228e271bfe0b0c063ce11270a031a122ce01008a381405d80c51be607b40c9850122c508763f4821d1bfe01147028e110c6609140628df30326140405d80c722c509160228e05018a37cc05d82c1058a37f4700832f0b0a400a10ec0c51be6064c0228e050a0202ec713821d1b0a001c6fb8239822e448210ece27018a37cc0c98f2882b31dd49fa8408814338440508dfb018a37cc0c580451c0a18cc240824502b237fc7138239043a361419788211c010566122808b008a38140508dfb0c6603146f9818b01760b041628dfd1c02070c966836d065e41b427c84ff22de08747068e0b0fb202748858e09239e0562122c0451c0a02846fd8633018a37cc122832b018d09160628df3014237ec195821d808a381424080c51be6062c3cd8837230e439c0508dfb0c66032e3dc821c818f011470280c51be602ec047809d011a382424584871c1a0cb470340a1808a38140628df30176005405080c7011e02747138e091bfe0b0c8fb921b046a121c7088e0d0646381c707862b0659031e06580c51be6091416382cb1bfa380419480c6848b38440628df30316051405080cb0f2e41dc0228e050176005411a822f06460c3408f91632006033c70484f909fe383426e8e0b0916174c2dd40cb808a4832063c0451c0a03146f9818b0176458c27f8e0b0a02383488e810b235a442c1ec836d02d20a8c9258df68143051402280c509261fb431f86f3019d011602280a103da3802050c0c51be60284317883f1bf6032c6fa818b1162461c43e91ad2216383c7088245044a18f431d8627008a0c8c05d8017001e0054a4d83b506d20c4496a925709ba056435b86b3018e19a4843874f0b864842458c2450c5e20fc6fd8225011e0274439c08d105f122470443b5876a1d3c3ad86b70922208c046808f0f35032e06580cd24ad1fa6062832b1be5091602280c51be61fa41224821858a0b246ff8dfd1c4e090c8c947e98fd236140508045064603146f98015231a08b47088e0f1bfe0b2c3608e2704ba38040c891608fd301140628df3104203146f980071bee0614050862f0fd208dc41792251c1220fc6fd82651c22435c6ff483f818a37cc1958044905f189c04382c5044a0b246ff8dfb1bfa389c9df47e9808a0c8c0628df3001e005402b8087045a0912050c045018a37cc3f4882101423614237862f002e20bc72988f11c2240e4a70482f8162074c70484751c191fa60508d85000e37dc06281171be502860628df30fd2046c05047e988de011419180150fd2021c707825d049637fc8fb8dfa8fd308dc1168dfb0faf092c70740a18142020402540a1802e11bc05d8083018a37cc3bd9117014203c23dbc0c50f6e37ca317c0170c5e104a3dbcecd016e38048fb832f1bf51eb63618e108d73009404e8db50942381c22390008c5f011419180c51be600540458235048b0cac6fd4045808a124470680c51be611bc0c984891c12027405d911d021602240078055149101160628df3002e003c208841309f2189c0228e09048a36140039225016237dc02b8055030a08dc112810b0c5e37ea122c2451bfe005c20884d909f2104c0628df301761ae42858e0d032603dc83b811b1c4e189c0628df31a1e37ec92b80cb1c2237d42418ec28d7309146ff8e27002e104426c907b018a149473c86b920ee1e043db4245808a382400b84130822091405b920311e1011600b84130c4e10440628df3013a1f5c706850b1c1604646c287e90d7239e46ff87af20ee1eb487387811bf60114001821c8233001c0e981191bed1fa600b84110fae383428580c50d7241dc73c87810f951f5e04e8017082213e40628df30176064c23a91628f97389c3dbd4311c1d1eb612282c322be38423d3c243240e424a35cc0c51be602ec27c850b1cf203ca356c24b223d09160628df30176005c12282c3058a0b046fd8e011bfa104420984f90c4e3f8c2c2d0fb24a909160628df301760234a6d808f016636146fb8115030a44720f6c0c503d9054e92b8412818f12442468e0d0ad2381a062ce1102a6031c6ff82c505820b0c7008dfd1bf603143ec82450c4e0c9c92a4245818a1f640a980c71bfe0b0c6fd82c51c020b046fe82451c0a0c9c8b7424582a6022c87c40c5818a37d40a980c71bfe0b1470082c11bfa0db41618dfb0386091404580bb002e4514885827d02b219a43398565088a381a063c153011603240638017002a16146fd86ad1c0a1ae492b841901fe) (ReplayFast.packedGroup 6 0x7b63f287f683cf19447074041816637dc0958edb1bf2008c0598df7016e3824020808f008a079c93582370086384486a8785051a37cc42988e901be38320f3ce0f016e38240598df729963b6c6fc808f04ae44b402541bb9bfe09740dd878110160104043813104660c8c3d541bb811e06d46fc8edb1bfe04c4a1841b58046023c82f80471bee093c0598dfe82b7090c713804522d245b402587a7021639e41918100825352e4707411f9c06009412187ad1b6a09e207bcdf3032252ba07ac5f30c45020604c8df70082389c6ff809d1c120204075921f2436032c7088e051c1a20d431590e7113e03d407b8e0b04be1cdc3e98663003a000c0118605042e37e46fd81c704c244da07bc0991bee02747928e0881eb011427c84fb020604d470540ed9c4e37fc04e8e09008203ac076921b1c1903b644d8df31c4e37fc04e8e09008203ac90f8e05019620cc41b90770f0a46dc00094a481d7361404c8df71c4e37fc04e8e090102023c022808b05860b047088dfb1bfa18b412591390fc220dc0758e051c6a3b1c81583bd077213e40858e071c06040c22e8e790bb212da075cd851c4e37fc1618dfb0496384431682c11bfa44e4886877b0fc222843ee8879103a202c1628e01013237dc04e8e0901da03cc08581351c160c9c063873706c6198c02483150c0a079c00e80251bf2082c0758e0281e70114081810109f2146c1918e0d0ea641d4470923d06d2159405040ed9be6389c6ff82c31bf6092c708862d058237f489c910d0ef61f7483b82c51c02046c09480010091031e6c280991bee031c1368dfb064e389c6ff809d1c12020411b8e110c5a50dc3ee87e1221a202c41b88a10ef6032c16e8f251c1604c439b804906c6198c815801d004a0c543028e051c060834075cfa32099032e047809d1c12389c6ff8e11243e023470284871c6a0ef470340c79c4e37fc04e8e09011e08dc161826104ca47dc90f8df91b0a121c7088e05004602647038df7077a38d441b87850092496c09882911be50316161822d067237cc08d80c51c0a08bc31383b9004a38448af8403106e1e14a628048818b0b0c11683391be60ccc11787290646189c02280c324ae3844707853322be526c6c2921f0036046c12f8e09003a027489291d30f061e146fa889f10a601ac33084a11c16181422380c51c063a94246857b0879031627683ee8177525c75c40a182ce37d2029c7830ff647dc6ff8e111c4e097440d4045808a3814a5d8e11018e383405081ed0196011470280c51be602ec00780ed1bfe486c70480f3046e03ac6fb8185053e3614057805302164482075c0f3046e02840638e0d01da37fc06580eb1bf601147028633000e3aac0598d85091e4f141788ec7047a381c35d88351bf221f41568fff0d6503ce05080c71c1a011470280eb1bf618cc0f680cb018a37cc0ac81850b4237da076c0451c0a03ac6fd8633018e383405081ed019603146f9949d02b206146fb8007066a36148428e088143032c0758dfb008a38140628df3014203b47088633285e380416282c91bfe37f4a4e94ab227238243f088371d925264703903d1c0503b604580cb01d637ec0638e0d008a38140628df3017601fc04e8e271c1237fc3db82c101ee38446fe87af0c662b3a050ce1101da02846fa80c71c1a15e47038565019603ac6fd80451c0a03146f98633285e3b447008673059237f2076c08b0196031c70680c51be602ec03f809d1c4e38246ff87b7058203dc7088dfd0f5220ec07a40cb81d637ec0638e0d008a38140628df309f213fc70580cb013a389c0f68e091bfe022c2e987b7058216ec7088dfd0c6649548ae80f48197011470280c51be603ac6fd80cb030a37dc0038d851c22091c93c40cb818a37cc0758dfb065638440758dfb008a38143198831228245b406540eb818e38340228e05018a37cc075808b058e0b2c1618dfd1c0237fc70881911c4e1e6c42080f501da37dc07984f909fe16ec2ea8e0a81e703cc31380c51be603ac1618dff1c4e0b2c70081911062450402284071c0903b607580f3044a031c70682c71bfa38441618dff1c4e03146f982cb1c0206443cd884101ea221c3e29187103e20c4891808b0176003c076912111a2042c02c8d8481e7031c70680eb058e37f470882c31bfe389c0628df3059638040c8879b108203d444387c5230e207c04580bb01e637dc11c80ed832213e42dd85c30b8a1d3c0d480ed074103d60508df5008a38142b2857911ce381a079c0eb058e37f41618dff1c4e03146f982cb1c0206443cd88411c22022c0638e0d014237d40228e0501e613e427f8e0b0baa0cb42dd8e070aca239a079c0071b0a03ac1618dff1c4e03146f982cb1c020644708808b010e031c70680a11bea011470280bb002a458c8908323021639e411881b50baa529c0ad87df1c1103ae70880eb043a031c70681ed008a38140628df3017600540dd8d85053e37dc07a8627080e20cc41b90770f0a047c1168323023603ca08fc0c51be608dc08d804a81eb06ec6c280451c0a00541178237294e3b6c2798eaa81d708740638e0d03da02846fa80451c0a03146f9801509f213fc70580f501d638440dd8d85022a37dc2ea832d1c0e23b408f8627045d03d610e80f51b0a38440ddc0451c0a0054707853302a237fa07ac0451c0a03146f984ff1c16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17142e38e0b0ac204d46f9819323c102060038d85023237ec10e82c31db637e404081271c0a487c11e8e088103001c6c2804501da0204085945f020604c419c872b1c16380428480c702a343041174127800e361401183cd1c0e121c1d98e08823338440038d850196480c0468dfd01d644e4886877b0232381424087668233001c6c281eb008d032e0038d85011611bc06587671c0a487c248848d1c12383470386bf296216440c78195038637d47008dfd07063aa40df8df88197001c6c2804501da032c04088350216439c40b81008003001c6c28045000200940118e031bf243440e38e4f06460cdc8f34007800e384202dd4e31be5001e08c8e0f000e189c316862b1bf638140938df920e2021c02d41279c1e001c3158e050c5a37ec3138119024e021c0e8822e824f383c08c80070c4e18ac702862d00b637ea041c29505ad016e02b8e2f1d09001e0038e090232411c0588e0f093237e46e282551452459c5154007800e381470781511bfe02bc35f811920ae36346fc8255024d001e02d848d1c0e001c6fb84911c1a06242448e090b96383c35f809d08de022408c84a31b1a3a0a02dce0f00b628dc02d8e0f015e47dc11f8dfa80b7020c6fd805b1bfe02bc8fb405b8232020c6fd89ef000e37dc0d18e0d04ae38040c3805b1c1211dc0e9405b823202c402d810b08cd095e08c80071bee0b2c87f822d1c12532c23b90d68347383c36080071bee120c0c481a31c020b2c04680b103a7435c70441a389061d4c94186b710721fca041ce0f000e37dc0418e0d0312068c6ff8e270d82095c94141a3810638340e98e010ea6001c6fb8189090602bc9018dfd2272464c3ee87e1013a21e44118e090d6e4f7c35d86730976381c2e281a3298d074e2418e0f000e37dc70d8dff058a536a041ce0f000e37dc0e98083030e060c7008df529360cf20e9ce0f03a637fc71386c10806095e02287f70fe645b42b38217221e381c0de8df9079600d400d41d3815e480ca6d8dfd058a380419391390fba20743ec883b015e0464022923b073637d41b481670aca15e4703847d242e476208cce0f000e37dc11b81191bfe099c05782651bf237ec0e9807f013a3824708862d221e1f7440e82570912487c16282e10976380419383a10ea6383423385d305e1095e11b81191bfe099c6fc82651bf6383c0e98e110c5a443c3ee881d00fe02bc0228eb504ae480ca6d8dfd058a0b74700832724760e6c1d08df506d21d4c0b38b8b1c1a15e434242579c0a08dc08c8dff04ce37e41328dfb1c1e074c04e8e091c2218b488787e1106e0114243848b1c0e383476488e509f237cc85a810283a7384470781191bfe074ca6d846f04ca37ec1338df9046e001c6fb862d221e45b441881891c1a122ca5e84911c1242cc70541d3823237fc1328dfb046e383c0038df7058a0b047088e011bfa18b40c3919308ee120c43d8e09065a383208cc2371c1e389c08c8e090162095c708829122d6042c19a81d3103638343fd8483230d0a467078e110d82046470480b104ae12240468e27059a08dc6fc82911bf643cc1128dfd057e0cd414a802122aa1aac53f42919c1e1b040038df70c5a06fc10b916d0fee4a0a12bce1104ae381408c8e09046e383c0038df70d820a44093903f0216119c706818908061fe41b142918232382413191cd1bf5095e08c8e091c0a389c11b8e0f0b8a095c085903f1c060ee4708881b105a38d212bce050232382411b825708fe119c7064257800e37dc12b8e011c4e383ca6987f3053d095e0588e271c1e001c6fb8e110c561b0424084030fea1fcc41d8839110e1adc0c481830e9e38346fa9043091647ec2b28e531c0e239c6fe4119846e001c6fb81191be6061408b82571c1e389c0038df7052206a43e687fb053f206c7084291800e37dc2e581d31c1904660038df7023237ec70786c5046e011414882db0202532c941829f0ffa3814429847329710b6e0038df7023237ec1318df91c1e1b147138237021604dc705873708123814747884f10a2202444e87fb06ce199c0f282da8813001c6fb81d31c1a11d40c483b5a1ae384208cce0f0d8a08dc0038df7008a04646f98291076a381420187fd10a652e44748e0d0a360424a6481028807389c16c43b588e618c4a5c884f228245b46a241199c4e08dc70780071bee061408c8e0508e650d208cc0071bee061470786c51c4e08dc08c8e0b22c211c423a882a8233001c6fb81851c1e1b1471391d7023238321b1ce2703510cd60038df703123834a5e832d88ce0bc60978e0a853f37dc04e80450206144428d8e0b1c1a04bc23a90fc8523001c6fb80450b961734a468e0c851b11cc94a42579c0a52ac70842519bfe1b14713848d1c22381c12b81c7039e37e46fe82511cd1095e2488e0d1c2211bc11a822f046e435c125c193032a5222122c46f131a4784741801d274508f611c8e0d08ea027476d8df9004608742468e111c0e383c12b86bf008e36d43bd87851c06445c42983c3094a171c705841509f21444283850f1be643040c982350646539a11cc491043a384c70584911bfe08e420c851b1be639e43e59169047a02340dd8e0e847b02741658e011c2206447ad4239813a0edc1e183cb1c06381c2388239046e3b7c6fe8e110d86213211cc3c31c0600941e58e070f5a36d210ec04123ed) (ReplayFast.packedGroup 6 0x1fec1b282d305b202846fc81c71c9e380c0f382a081430a4c08583230002022404380071b0a0a545258dfd2996073c1448df706d206c4a56839c8133000c70291b500b637fc0038d850486000c70280450212040ca688001011e1d9a02dc0031c0a0114084810329a2042c1918001011e001c6c2805b1c020ce46fd824700961dec886821880b7000c70280450212040ca68832300b637ec8da8001011e001c6c280b31bee061c3568e0e80b700040598df7030e000c70280071b0a02dc70480450212040ca68810b011e010431382a1093e380c703912d29a9000e02281090206534408580010112001c6c28003018e471c02d80b90842533a02dc0450206042c0848001011e022400390f51b09000e02281030002001c00180539ce2050a001c045020600040038053000637fa029c0071b0a382c24a80450212040ca68810b0646000404782cd017206c412c804b0f021e1440588530252171c70690811aae0d94010c5350a762fb2001c0b3028500060038d85008a00040298e05014238240748003092238347088189032637dc6f9802100b6031c70585c72929016e07480531c0a000c2488e0d032603b46f9402181d2014c7028003092238340c98df3000e3614022810b0262040c2888e0a8007001c6c280211bf603a40018df3032238047298dfd01e61dec88682b88007016c0508e0901d6014c7028001004237ec0038d8504860114084832301e61dec88682150436000c31393fd0a86381c70180991c2103ce02d80a11c12014c70280071b0a00040108dfb0486032c403405b80a638140038d85000200846fd82431c4e016c7008e531bfa03cc3139139221a1dec08c8511023b382c098804a8233001c6c28001004237ec12180a11c12014c702805b1c02394c6fe80f30c4e44e4886877b0196380c0748df303263834289850b011a27ac08e40f3814238240298e05000e361400080211bf6412c08f40ed8142382407580531c0a00846fd8001000e3614288851b1c1638342e3815b109e04a202dc0e900a638140c8819500b503a60508e0901d600040108dfb000e361412183b48197009484540a180a6381424480071b0a00040108dfb0486389c07980ed1ca637f40508627209a380c01280cb107a45a48b6804301d24372065c0531c0a1224050862708260edc20b80cb1c0e384407980ed1ca637f433980eb008a48242118565088e4a6408c8e0d0312063c6fb8df502fa058208cc51b0bae456a07bc1851bed02860658e071c22014c702848901e603b47298dfd0ce600846fd81c301d600040038d850486011489c87d90fc2451441d882304fa1acc1b486bb0972111c2128565029e0282079c001004237ec71380071b0a03ac0298e050912090c2d240ed9c0212240c88195030e37cc7068df70efe146c2eb8f6d0b81032e0298e051b16189c01080531c0a000470880cb1c0203ac6fd80071b0a389c1fe84f9285e37cc28d8e0d032a293470740cb80a6381424480071b0a00040108dfb0486394c6fe8d8b0c4e032c89c8e03221a00943bd909281d7014c70280eb1c2211f413c40eb80a63814708847d1c0e11bc00080211bf6389c0038d85048603ac07680f71c02394c47883fc81db21ec70840eb80a6381402280ed01d6040a076c0531c0a0114a68810901d7146c70684831c2103a61918045021603a492440c7826a040a04ed1b502b1014e00080211bf6001c6c282431c4e49e47084047a10a3842010c0011c220084704804729563812023c09d1c2200040108e090d860b1c6fe8e27059a001c6c28e0f0da209745178047044a37e46c58052808f008c12782952396011a010c09d058e37f470880011c4e001c6c28e0f04ba1b040638df90042020c33486730fee381c8b48ced064a380a063c001013a384470786c1000e361412e82c700a6031c075943b1b1628ac3158e04818f001c6c2825d1c22389c1128d8b018e3812075c0071b0a389c6768e03064a1e0c3fd94b480a7071c00080071b0a097404e82c71bfa384404580451c0e19cc02983251c0600f400d83c307923814344862b145a089464c40cba87633b204ec001000e361404e8e0504b2032a04ec09d10e5032e70780011c4e001c6c28e11018f4a04a54409d80020b34707808d013a0944a5b8e04813b001c6c28e0f00021b1412e84951c4e0b3402280c71c0a1244246840f1c221b447068e07145e089c1108109013a0912063d4b7000337fc0008e0e813b064c6f94099892a3a946da83bb21161a7c3bd882508450206a748df68093171c0e2908a8003001c6c280010c4e01246fd821d01020b5470240818586001c6c2823d105d0126a778001800e361412f8e11000e361404080011bf6190c0659203011a37f407582c5227238043ee910d103a21e43bd804b021603cc6f98e7903220cbc43d86ac8003020470880071b0a01148fb846f018e38143f6809d1c12121c2458e071c1a0ef471a88370f0a00048688df90046049c02480ed02160402000c0071b0a0ef471a88370f0a0b0c3948227049600043b680490132042c7c5409d800e3614022809d024e37e486881c70e52393c701828d004a20dc3c2908a818f11bc1618045243e1244205840f1c123834063801d003608a442540c7800e3614161921f1c121afc04e908b0f061e1444f88530cca23a4252872f1bee)) (q (ReplayFast.packedGroup 6 0xc6f980071b0a04540118dff0002023c7078e1103da0102012c0250009008e011800480830004047881a804b001c6c280231bfe09747074023a1ee0002002c0071b0a011400280231bf6009411b804106660cec12c82531bfe37e40e3800b018a380a020c237000e361486984de804b000c6f980071b0a046c0018df3004a03dc012804b0f061fec3bd9109000637cc0c58df5000a008c6fd80411bfe00040228e71008e0ccc19d80491c0a014c6fc805b008637f202dc001011e1eb40414053800239c404380071b0a01140e3800b1c060a34313822f294e3842024c0011ce2000c6f981931c1a062c6fa80071b0a08e40aa9256808f00047388197004a012c3c288530f06227c3fd877b22e2000c6f9818b1bea064c00280231bf601046ff808f010e34d469b82f31bfa011c6fc91ef0c4e383c3628661297201ac16b869b1cc1011e0e082768087073c05d4023800637cc21380471bf206fc011877b221a0cac10a4023808e37e40038d850046109c0018df30002023c08d8042808f001c6c280031be6046c0248dff084e000c6f98001000e361402981851bee39c4025877b0f0a4434429805b008e381202dc001000637cc0c28df71ce2064c706818b1bea109c04480071b0a01140aa805b1c061eb435c405b807a0f0c00d81bd0396085c28c86270a85012e000808f000e012c6c24053884e009601280008093000c6f98001011e001c6c280b329d637da020c0031be600040598df7030a0096047800723923612002c0031be6000404780071b0a38040c880251bfe02cc6fb8115000a37ec3eb91f0800b000c6f980071b0a00040128dff016637dc00290d11bf223ac0038d8521a2137a012c005000e3614012824f048601246fc81c71bf50096000808f000e36140018df31c020644418916d110e1dec0128dfb065e1e9a012c005000637cc7008191000e3614000808f110e1dec0128e03008200740118df9038e000404380071b0a011411a8627003646ac1e18e071c0a47547074041800637cc7008191000e3614000808f226100960038d85004a0102024c001010e001c6c28237048608b46fd40418002023c0038d85008a032c0218e71010100167008323000637cc0c88001011e221c41887c5224600140018df30322000404780071b0a01147388df722360a8c6fa94d922c900160018df30322001c6c28323000a44bc6ff400b838e393a002c001000e36140018df3064602cc0778df6800700040038d85000a02cc6fb812b008237ec024910d00a60c8c005823721ba37f4000800500b6000c3958085016637dc047888724e2060c916400b808237ec0038d85048e002a042c00121ee0012005c0411bf6014c1918049221a000400280b31bee02dc704808f001643748b48dfd00b60214700818721bd021600180fd000200140598df707060e1c0c083591ebe365202dc0411bf601248868053064643746fe8001000a023c0038d851d521e1c6fc40418006014c07e8001000a001c6c28041044e53144834053800a000c00080071b0a014c6fd80410e4e016a029c0450202000400280b30006001c02980492212000400280b71c12000c27c8473236a101a02dc045020201248848001000a000c27c8087000e361402090d10c4e37e4011805b2162145c70290f7080d016e00080071b0a00140208627016e3824059800309f208dc1cf8053828614447024049800200140598df70006023c0038d85008a1dec0248dfb00821c9c0298e0b0a12430402d918d29d2028202dc001000a02dc70480b31bee000c0298e0b0a1a38342e580491bf61f1404780071b0a04aca6581a880a7000c00080071b0a00140248dfb00821c9c3bd80b31bee023c022812d036a47146fc8e0321a2071c19b8e4e80931dec0038d85048e002e0008005016637dc04780071b0a04ac025400580060014702851b1c1a144470580071b0a37fc0248dfb02b61f24427800b1c1211d42e381288017000c0028e050a3638342888e0b1bfe001c6c28001016a37dc09681890b920d8a002cdff009237ec0038d850486000c27c80050ef6442488691b5042e002c2024005800e36146ff80491bf6090c000808f008a00143ed8100800b001c6c28dff009237ec121800309f200040478323000a3834286811c800b001c6c28243000211fc02981891bee39c484587a7000a02143f040538002023c04e40499bfe000c27c8001011e001c6c2804500920404395833704b2014c702805b0ef6530ca608e0d08fe092c841405b80a638140038d851bfe0114024810104b200040478e0f00b606ec70591b31c1a11fc125888680b7011408080030e5613e40038d850c4e089c04c890d23663832029c0450092040419b80030e56000404485170186054a024cdff000600040478087000e361402280fd00b6381428885170a3e146c70590c12162383411a8237081a384400d8e0f09060074360804900a5016e00180fd021637fc000808f010e001c6c2805b0ef6507c6fc81c7045a028611b804a80b7442400180fd09f2016c70680070002021c04c86270465026623f9109080d016e00184f90002021c00380450a2a147406f90c11ce208d423994e48007000404780071b0a011408481030646042ca6880031c0a016c6ff80991bf60ce419f83371c020964a61877b0f021e0c83f94d71016) (q (ReplayFast.packedGroup 6 0x515214ac2950a9e0ae66f78bd681b30ae44d580d911f90ae606e80d512610a561c6838905262d0c14a85c115b50a565a1829507120e4402f838d0b4213cc15c8d5d0af643848cc92e505ca117436a42b996860e241c683910a220a542d083970ace0ebc2e685e10bde17cc6ae897705723fb22f7c295071a3574a2a90e08bc30e3439380070e7e43822e6c42f0a1b03842d3850c8a87169c37142958a863f841c88389071a017c28882950b970b9c36745c19aba16961a8905c8af70e441c48145085e13541cb88c9102a23ec45b85870af516862b385919aba218a2c2c4d50af714342be456789aa16d4927872302fe14922a1c38d00be13ca299c8c90b0e4cfa279cd5d0a1d0a5629986930d16150c5f084d517e60a546128b89169e2bbc6aa88f3183205140bf84f31191150ea368c2a8a6714cc61d8be7048a148a299c4d5171e2f9c5aa8523072e23cc3de81450b0e23248ce88b68a2341242884523984e1a34619451da4ae0d1a289c79f25220d02288c511071a144c28ad0af0749144e1c690af06b2355c1c48391085e3f84289872b09aa140428a8223044e3ef42da850705c60234536804d02f209c228ac72b09aa0d1c186947126264c62289c72b09aa0c2c86083470a02355a288c38d00be412485789388a1f4f6c5f44507868e143c1a242e385ba0b8c046405f89aa017c85784f50a0e017c1f693e107120e341c8904928da355c28083a50e5613549ec8a6d1a6617c41a3850f8762088c0a8450d89aa36dc0bf852280bf397402f85070d2a1a3c22393b71865017e283868f088e0e3402f92e5276e0b5202fc507088e13541c8838d0712424493d947125260f143c5805e8a1314047de45078d322f3a280c50d02fe36da27fd48f185513ce40987c102e6065c0cf813d1285137e349945c89971c2c3828b7689732c8c68641a583060692252c69911ed128e3878aa8885f10bca3944a1812a509a24fc7070c71124e37993d088131d0c204448b88e6261a0e2c339038903ce39380f288ff17e4a2744758a92511a237c7270c89044e0899134847708ec77b44078e5e101a233c72328c1116605584ca887b1a6c38d442786024b2a212c52f0f69108e37f884888430c3496944198d1a277220bc69908b1105637d92b488171d1498544098e024d32203c705232d10161858b2a88073194640858f18e90ff69a38c14834b024c0d243df831650b21ecc6ef24cd0c9e2f3864d0a620c9a1e6c1c51ed90f261ed853b1aa10ed63268c988767493408a43a38b9e4adc2b543a18e0e298a1cfc3d523bd0e762f385ef07bd0e6e46b93528707193434d877c86d316dc3ad4327864e367a1b3c77d0e721b7c43343638dfe1fba1a9cf730e710cfe9779096867b052c7c0433b9b4633b43c943358d2e2312199c2ff1e410cbe256875b0ec21b4c39282c5075a20042568389163a50e4234803b014e4222196d27f23350cae2a68528864f4bf4309432587aa466a178c4cf02f2478a16dcffd0972176a0b9c0dd02e50b661f783f5007611a216bc1e51bb90b5661a92ad15e50b1e57a82c196aa0d4461c42b985560ae435086a3250e2cba15cc2b916621aa41a88b7a85734a1c59a42ab8556349c3548d2a85571a843518d24854b34a4697869f1a590a8e048915885431a344ca41898312061c2e8429f97fa03744e04295936e1a4c4de4291811a16dc2c0857d00ca1bbc37993030ec60bcc344428d80c2409c155428b8dfa1bfc62c427d8d3a22aa13cc20f1ca909de329930484cb0be418e4151868a0d1c165815084bb0b2c11a4257883e21b433b425586024ed2129c5b514a5094607e90c901de29b49f6424f8e920bfc463424b8b6a3f0a122c5b509aa1ef2121c5c725b908fe02986f311e508f60c0838b271908e632b8caa84674d0c62f421d85ca1b3a10dc1c50c8508662f387130dd5012e95e93d8807317cc02980f51f5a072401c82b30095085e3908e32842b41bc0f6c8f5101e21a49b5837283d724dc1a98b4283cf021c0d941d396022bec1ed8afc83a300ec16841cf8e9222aa0e2c2cb0759070e1cb8bd8837b0db471c41bb83821dbc1ec41b5891a362c28b851b0df217e41d141a38346146c2888fcc83473efc2868fc0810709d40414191918a1b7c30941858b5a1784244852882fb13c40adc6f709a2134c9af832082b319e4408837082ab0c049f5937082a7495c9a5414f8f7642e2098c4dd09b640da096c727044e42f49cb80fd253e1bdc37a85250a4e402c248840d011a2df4162804f01de09a2094cb55169a22d45a241279646345a08fc01923f20a3a08ec4330d0904663158502822b14ec3be4015802a003c1044059806a0162080c3db23bd03de36d86d70fdd03ce2fd840d0c7d03be01a813e81db0e1c1d840eb86024d2a074c30101bf17c49da917881971bec45f40c7818e274c06a8b18818f035c06c899e818b162467b40bb99fa339468540b389ea157a050c6ef0dee0d1204ec7d5284a1a0204cce3312de0232042c69d26b9020e3458f54810314c4998406b8ac213c202dc01b0c020a1c029c4330d0d012e03a80870156425414540498036406c9b7404788d60116055807480871d1c020c6ff26fd009637a86ed0685008e34b869f0bd60a92003c1fb22f1001648f894d072e24b2001ce931d4248c465340018002001401294cd1bee) (ReplayFast.packedGroup 6 0xd2c98680dd27260d7439185af0ebe24fc49683951e920be40a592cf10a90d2e2a2854b182a2fec0ee8c3d20ba3d2439185af0ebe052c42a839528ed06761c6839107120a4c57185010e864aec1a58c1517f6077482e894b0296130c77787bf0fde215442e8199033a42843e188030ae215b43c7826508f6113c8c0434b8a021d0c95d870506ba24fc49d892d0296130c06e84e70fde215442e901f21421f0c40185710ada15cc85c878f04ca166422780290126450a14ac39101ef3ff40d985dc80970e441c4804b27c605fc2d38e5d09aa0e3407b854d074a1cac1a541dd83ba268c06b80d5163d07764b3890301ba247207bc38900960e44055d3e302fe169c07084d50a4a176c294872707964102025c04b01561cac72e838d0a29012e055872b0e4e1c0c3768e5d071251b4025838d05264aec431874321c2233440680f711de161c6db814503ba0a54160cadb11922b5214ac351203a2cf20eec8cd101a0a5480e905c81ef0e3495d838910c61d0c45588d519ce370ca19935328aa13fa055ce5d07120e44a36804b071a02ac0ee8c3d257651b457c8b930e922ff497c829f118a1f8c07b909b07aa1df413281db0c22189461541dd81563974a36838d272606862a48d5681571354055857f1cba0e44025838d058206843a18587183e26fc57b8701115622046ab852d0a9242fc4a541a189aa15fc2c38e5d0722012c1c6829312ee417495d8743118a216484d88ab11ea220460f89bf15ee440c5fd8e610b9e42fc0d087ef04ca03dc275819b098e1314477875500620e5c7ad93f1220a20240ee836485831d0c26a80ab0afe16cc2c3839100960e3437d8705179a0b0445588c51102426c42c8399082a173c23b9227092a1b345fc8af5137a0374275826507aa076c3088625184d0e6672e897705832f3426a80ab0afe16cc2c3804b05820e6423bc6fb0e860e244558705082a489c2e58b8e85830b041ccc52d1aad0b065e687050df61d0c26a80ab0afe16cc2c3804b071a0b044558415244e172c57a42c1979a1354055857f07220d7416090af11fd0b061ad83510e0a1bec3a185b30b0e397402584f90526237c4558e61082a0e6444088f50342489c2e79151092a11dc3668de50582287c4a480fd05c6152486c8ece8157012c28383890722142c055858711be0e54740817f071a144456d8397068a2b52288c50b0a0e02ac2c3804b0df60e241c887431156237c1ca870502be005c0078e810b6605fc288851d0a5a0d4420a92271a66172c5aa451d8712012c72e839102fe02ac74085070a16161c46f85110df61d0c45587050b66355c4bb8e6106ba10549138197027a172c4a44511872a2e1c1cb83451699142e1c4946d1726141c37d838907223a040bf814528da012c1c68749119a203457c901d072a0d441a28b588a0f3974a368c3d07120e44740817f028a3974025838d052641743a18af70e02233440688c9203a2d5c1ca834489771e7c15f40ab89aa02ac1c8838902fe0d2e7de852b1d02147214acad916762b840a9d28f119102ae26a857d07220e240bf852b091a106c72e946d00960e3474086f90bca054c3de80ab17822bcc7de85f10b963d8443182c70d423f7a0a9d3290bf2362a055c4d5071251b43de8bc10e0213541c483911d021be42be817f0a561234292852d1cba51b4025838d10c63ef446285f111ae4a942e582c124e62f5a02fce81213a057a025c2950e561354055850701fa149c1c483910a2216841a585b300be012c47993b70b9617ba025c3890722144414a85a10a0e1cac26a80ab01fa149c1a5919902a61bd41e585b3087e012c2e585cd0a45054e6c584d502a50d2e2d985a728da1cac26a85791d02057c7e480c3001e4ec42f885f906960b44805919f0d9e12ec23291b88a0f0e340558d5d21d914064cd88ff06ba26fa055c5a107120e44280850b0c7202ac2d085b307120e4414a946d0e561354317850705c63a0431e9198815718e4318862b0b4216cc2d3851109aa18fc2a7838d01560b543468c288c7f16842d382950e56144439d85628c7318c414a872b00be1cec5f4463187120e4428085a10b660a54a36872b00be135431886390a0e0b8c7409199178a18f61c48391085e10cc536851300e607e415f46398c6214442d085a70e5e158c3158389072214042d9829528da1cac02f84d5071a141c7409199267a0e241c8838d085e10cc53685cd05aa144c039868d184e0b9c36a82bf090a00d409d40ab87220e24217843328e2003c1fa90951f5a0aec05586cf097518c61c482950e560e44a3685a10a02142c99786f521ca501a317c227068e1bd4324462d97ea1aa45fb462b87120e4428884d50c56005c2fa842f1aca51c2315c3910712140414a946d0e5613543158a6d1c82141a315c3890722140414a946d0e56135410191790c421bd428345a18b420a5426a857d07220e246db817f1a7e0f2c3158e4122f2080c536462b89aa15f41c883891b6e05fc6c58d3e8b430a5439584d507220e246db817f0afa16841a0873b00be0e347de82270c5618b434682d48c5b4abc577462b886650ec15786cf0bdd0d2e92b834a8c4f12b436a45ef97c217863498be68b9b1a4c2e0c68b1849168614a8391071236dc0bf946d0e560ec41658e81068d0a561c68ae3071a0a5472e83a48af7037449d44f38be6)))) (q (q (ReplayFast.packedGroup 6 0x12c1c8838d004e17740068063078200b407e81331aba02440188fcd1f6e3f146e6819508be43841fe88631c7608dc06c4091812e1534013802d1aba03f4006804b071a00c40688fcc8063025c2a68027005a357407e80fb00c60f047fe838d056e00c49788091011a12ac8fa862100063fac4314091871a031a018c38d018e487a016c063001a025c2a680271ffa042c2e2804b09f20a4c29490670912027c01682af05760adc0c182dd05be0244018904708d60b6a048c16f1fb900c60a283ff021a068c0e080c107be3b8c70a8da5012200c2060c7a90f62451443f91a501823fa20c1c54d243a14a2031c00d012e15340138ffd0216171402584f9071206642949067013e00b48d8919e805b3f347e280631d9d003604b854d004e17747fe81450216171402584f9071200b40cc852920ce060c244809f200a3b84729818f07be3e9c3d787b121ce21fc94b832323620ec41658f89001a4a8c80392550d52168a0ccc0fd031746c41d74183809613e41c6931b0a5212240c58ee3031e15a4060887522163574731818321964d2c70a82cb09c5062e27c810b0a521224729810d0526062c1ef87a90f6241dc3e8887f01820664761944d012a37ac72b803300ae0af4757823721d6068a0ccc47d201904367d78ecb00c7063c0ce402d812e153401385dd0216171402584f907220e34149802d08be0ad415e8063031a04340b781a303323ebc0ce8eca83473dbc762819d8ad211ec3b983de8333042c27c81c1234a1f9c89183df1dc615a46ae86dd07f905be7d38f671dc2070471683de821b13e407e81331aba04346f18fa71ece096404d81bc821b0634086809b00623abc7d78f6f03824622031cfe91fba063c2b4847b0b3e21dc43c9123289a0f7c6ea90691da500b604b854d004e17747fe81450216171402584f9052600b47f4818f00c63b4c294906707be027c3d88fdd10fe03062b4847b0b3d018e721810b02663ba46ea825900c500b61e080970a9a009c2ee810b009613e41c68293005a02546ae86dd018206640c18133021a0ff412c856900c605bc757419987be1ebc3fd90e1046e0b4a0c1c0d11dc504366f580d18ad20ff2060c0970a9a357404a818d059a009c2ee8ffd028a042c02584f9071a0a4c06080fb026604340688487224e060c1db90e110c60ff411b82d30fee45048b48f431bd6377c2cb84008307025c2a68d5d071a3b0413f82bf21c2043e0f781f90035034604b854d004e177409980fb1aba051428f851701a21bd41e781b4821b40146f1886307fa096406cc597054503461c683890df20c4c87090c1039609a2060c0970a9a35740138ffd0216012c27c838d0a52419c04f8ee110c60ff476185972009027e8938fa5210d00c62b4847b265900b672b8d5d0dba218c3a98e5a804f025c2a6810b0b8a13e41c682930b5e16b42eb80271aba00c40c1802d018238ec04f81a90f921f3489187fb07be385407e90e1046e47b2060c38d07120a4c15780b71c6e467c721836d01822b6c1ad905c81834654060402d812e15342eb80270062060c2d78587021617141c8838905260ad415e82bb08b2050c9298237027a03f41d780931d1a068c7db8f971eba3eec05f802d02d60ee40dd4093813e0b4c3fc81a88063012c1c882931c52117c15a82bd057611647a38f2f1e463ccc7a081c1049a00c41dd8e73017e43a43b287ce804f175c2d685af0b0e3d3404b854d0b8a009c09e40698e56438c6994027871a357495d805d00960e245db814502160a4c07e935921c20ff40348e6d046e0a4c0318db3016239cc046802705ba44ac7994069898605b40c18093034a043c3e380270fde455c3d0844f00d1031e16e90e0818347dc71840979e9a0e943a78399033a012c1c8838905260a542d68163012e146c0608e6b1d46031c2f18e6d1ce6117c15a82bd057611640c18ea71d1239f47468e9f08f20ef40e08031013e51ec8b940c787120e440b18e6b0526079c2eb81b320d2138c1d88ead011e366c774800108e6007c0c6844b2286114475340c187120e440b1838d01b203040a58f0d018e065c23840c787120e341c880d90182052c0b185e31cda117c15a82bd05763bb47888efd1df23bc404f802d0382031c0cc80d11ec9031e2bd89168183031c4b280dd1235025e1c4804b0722058c1c683a50e9e0e640ce84f9012e0ebc80583b10f3e0b1419181b30bc639b422f868501820364086814b02d6031c4b98f2f1ea619cc7a340c19ce639ac7318e8d1d663a9c0c180c1013e11f48b140978712012c1c8829502c616b41c683a50e9e0e640ce8293098a178c0cb81b3011e02b40538ee9012e11c606c847101aa15ea238caeb122e1efc57340d988ee036448a40979cd63ab46cd8001031a007c2258ea708a2025c7594451888e11448778e9e8897112c23844c58712012c1c88163071a13e48228e6d08be0ad415d8685098a39ac74a8eb31d4e510474444c5821a05ac79c8f471e5e3d4c1b6867308ee24ca086ceed1d763c4477e8f1f021a298223bc0d501ae2b721d2c19d072203dc02583890b5e0e441d28399033a11dc5c9447188e2450a23bc5af02c6305c4a6814b01aa39aa1d2c38d052a16bc57c4295833a0a521ccc19d07220e341b2cd5d0a010d2e42b8f48833b15142a5804b07220e341c48293033a14042a2854b15c6) (q (ReplayFast.packedGroup 6 0x61e27c8e77191614dc4af418393fe281429d89fc82ef0aac1524173895a1b5423480a9026505be73b8c70829f1bc437a8640826711a48f48464825f51442dd410d8d2a233207dc2830c02500a06cc587268a115206ad4530de622ba068c30d2455031e1c889be81830a0c30081d8801b003472e8bd6817b1d1c3a48ade814b1bf404fc693039d026e37e8b7281230f54973404b8986052c3a480430fde17240a74033a87630d2014c34b11a90036397838d017a026c1ad8029001a012c1c880a500661d24048872f0df62f1c5e789af179628344bb84c3013e052c3f7885510ba1a4c40687c310062f543b5817704ca0b94139805d28f900a60258bcb071a1cbc04d80bd06b6029401980910c0a0be43a486fb07220a4c5e389af141a130c04f814b000e215442e8bd1214220343e188030e0e162c3b5817704ca1dc433a802904f502f685790ec814b00345e6409f8a763d2204dc38d15c502461c6809115c5025e0568498812b2d2458140918722024406e89ae812302445e3409386364d92048c391215e26bc06a893680ff0d4457140778b1a00c2034c2732875019e37a86f301fe033a006cf4d001900b632d8bce804f4ec48ba400d978e00342968027072203dc1c4838d0722012c0068027179614b42ee81971ffa176c01685290912019c15380630119019e4d7818b07822dfc5718b4300ce2f62016c9af02c603f40cc83c116fe2b8c5a181c302960374733402b96b20d545114027801a012c1c8838d07120a4c2c385af004e2f2c0158ae712763d7c1ae8bfa80572edc2968365005a2dfc26186ff029615b44358871213621643e188151ebe01a4382853f0086245c17c80dd0f1e1dac18e88b309d200ac1ad860c80d307744a5812f217100b64a6853f1ebe30f2013c5af17b2012c5e58033071a009c77592bb01fa1cac02583890b5e2edc2c3800d0a5a0e4403484bf0dd2130c2938bfb15ce26cc0a580770ade106c01688ab0f1223d413991510ce648ba016c41b1dd62fec019802d0b0e01fc1bb881511f645443358bf70d020c641e7904080ff106c1398671245d01de1c68ae71dd62fec2d780332576012c1c48bb70b0e21c4437881511f2238c3b5915104e619b45fb943b1b161a12034c033071a3bac95d804b071216bc5db8587072201a45fd8ae713661c1417c814b067a15b44358871116620542f2876b04e619bc3418bf680d300cc1c68eeb25760e242d7802d00962edc2c3839100d22f5425689af02960cf42b6886b10e221643e18ae3178a03743c7845309d101a602583890b5e2edc2c38391135e0cf434a86930d162f145e78bd31f52129a019c38916fd009e02583890b5e2edc2c3800d0a5a0e441c682930b22357495d90e107fa4d64013823726aa130c0a5856d10d621c484d87c3102a2324160876b16ae0be406e878f0e0a0c7419e88b300521832016c5af001a14b41c6802d0b2200b4006852d0bc6065c0258391071a0a4c0198f5f20ba26fc57b8c1517f62d5c033c14b02e61e344644033832e161c0258391071a0e24149872f07fa4d6401392bf0986052c10a856d072e21c456a87c302e500c60a58214805b003429685e3036216b4046800d0a5a178c2d781b101fa04fc1c68eeb25760e24395804b176e161c1c8829300c64854016801307960f0c2068e8b079e119402b82f50d02029411182dd0a260d0415f839503f61b4c8dc874d1156205447a8eb700620dcc0a58c1720de3052018d05d11be2e4a00fd0512776149a006c0970a9a00342ed85e3053a16b40d8801f01fa1cac09f80310066149c031c0a105960f62019c0fd1dd60c8c1c4804b0722058c085802d00260f2c1e1840d079e1a0423280570a2601dc11b822305ba0afc0fd86d300063e4478e8ee524be3ec2016c0fd071200b40778033276208ac1a0919f097500c60d8808c805b29b4034401f812e15340258391071a0e241498d5d07fa007c013814b26a9009e59e85a515b5007e1c680970a9a3574870823707120034025839102c60a4c78b801f057a0adc15881f903f6387c77e8ef909421fd48ab80671e0e3d34a42401f812e15341c4804b0722058c0068f170bc606c42ed85ad05263bc400f8ef9055e43cc77e8ef5014606fc013401f812e15341c4804b0722058c778800d1e2e0a4c0e0801f1c3e0aec77e80a3004f4624735401f812e15341c4804b0722058c1398ef1071a00346ae90e1046e0ff42ed85870526017401482bf05ca0b1c01680431e9a4d62006c38900960e4404b81630a9a0e341498f4d001a35246a5801f055e0aec15b8ef91c3e3bc40148d5d004e062c87083fd26b20f0411b82e50986218c163802d0fde233418d880d058100b6349868b04f5009e2a680fd027a03f424285290dba1224942401f801a0e240258391012e058c2a68efd003e03f475d832309f20a4c016802700fe025470f82bd1de244647354027804e0b4a016c25b1e39009e08587f7224602f4735401f812e15341c4800d0b8a062c1e0838900960e440b18efd02160e346ae801f21c20ff443182371e06042c1c88293004e3bb424290691e360ffc75d8e6b0b2e00b41948e1f22320af4778402d812a0b4c3fd9064804f061c049401f80960e241c881631dfa36a404d8293003e0af4a258ef0803f058c77e8e1f1b52096404a801f2841003604b854d0216) (ReplayFast.packedGroup 6 0x2a246238c490e0e1a5c1c181150a6231141e08c4080f702740868319003a073c047831900060fbc14581e3031a05a40ef8b971516052c0308f091e263884224807b1e31077e26183db1faa3c240a581bf03bd078e04783ef05160074001818d03c6317c4e28c5b1516232c4478e9d03ca0e3c57e41e389860f6c7ea8f0903a6077e00e8ba5194e326c1b587070bce43c20e9c01d058241cc54789cd03ca0e3c58141bf837e2e820c6c003011e007462c8c951926323c38381bd022a31a41e08c82821b09cc0c6810d18862e546268c4702961a4c3c4838d15f504360c68319003a073c18c8273001a0e34086418d831a0e444e141cf98ee315463e8c7926e60b020c6c319018f0074063800d0722271c4e289cf037a273204ec273072a02740c6871928460e3418c81cf18862e546268c4704c62bea0e7c28b011e073c63b8c5518fa0f6c0ef41cf811e0a2c0e981e3172e073c57e41e387b6077c5d281cf160d077e00e88cd058220345d0929d1605074e0478b9f039e2c020c6c09d04e6063416481d6831b0a2c1ca818d003a00341c68319021a31dc62a8c7d18f20f6c160410d811e0a2c05f810d039e2e5a086c08f003a130c06e8ab70006325464787070219063600e8c43172a3134623814b0d26369a086cc69192a040e2988778817f2c2457e8b0303a62c041938afe813b0b240eb839504e60a2c00e8283071a525c4d489c3139e267494e880d0219023e34a86991925016e05482ee803b00743a18bd880730e2c2f9808f0071007600e83df2151014e21980532852160200ec74517a60ef400e85f300b61f548a78d64811f014c1f5828706fa0992017cd650af90076081805b077a0074296853d1f56135439185b5249e094c928857d07961234209943b05e61d8a00ec10300b60ef41dd809d0b6a15646a182c7071200747b68379287500766c186bb077a16dc2da805b07761d143a18de91af212040178011003a023c3428d690d0604742bc86f507de0e146a586b51aee0e9c12e80bf115a0ee48d48d60811f12043a48747050a0dfc1bc808d1a9635cc047818d017e51e43cb402f80b60eec1c3838b246a360c1de802f0dea1bb430082d10eba08346bb83a707b209746ac81d31ac2078c1cc402f9b06120402d83bb070e0e2c91a83bd0d06453c143828506fe0de41f7820d011a352c6b98d771ab2023c0c680bf005e074c1dc81df22090b1e02d81030ab20b1c39083df0eb90b1e0018d80856f096c96d801a82f31bb41fc4103877a16ac04ec3df0ec1016e1dd83bd02f2133c27a805b071602746cc81b70a8e003c08180371b1e24da0bcc3bb070e0274876405b87fa02741de84cf0776016c2f993e106221be438c80cf870e43b202dc3bb077a133c27a809d1aae016c1e287930b5616d48a38560813b0ef426784f507760ff40678179013a016e1f988f302ba016a04ec3bd099e13d41fe817907c20f1404e4179819e0ef46ab8555099e13d41dd838707d205e401d8389056e313c5848c95152a079469c80610716274215bc3bd099e13d41dd8387019e0f546ab852d15c62f3c1ad8351056e28345a1945717a10ade3a586df26a6193443340cf877a133c5668bcd07fe0eec1de8387099e0ff42f984f507da4f8418886f907161c8439283e7159a355c2aa852d0dae100439c90e127b61e2ca2a83dd282a3ddc0ae9339019e04d415b84b5058e194424e89cd1a8238746a94401877a355c2aa8bd687ff0ef40d08bc911a6217c1de84cf09ea0fb41dd93e106220ff46ab852d0dc21b5c1ff828700364ce4067858725810ffe9de83fd8e8a2f4a1fcc5ab0eb50f7e1dd83a716860f7c5eb8351070e2b8a1efc3bb074e2d0c3a28bd3077a416c1ec8bc50e8a2f4c1dd86df07160e241c38379135e29c457193bd0d0a01841a78bcf083624dc0f284170aaa0f6c5e343d988660de434243cf83e24d7c2ff8264879310e414843bd8e8e2f2a0c3c5ff264d05be0c3816e87771d245bf43b7979a16ac5ec43a58e8e40ca1d0c3e109dd0e76807810287330ee46b343818dae1b843bc437789820d8a1b6c6931ff50d962c4833c86bb36740b88d868697169c7de43399ad6060219bc69907910ca63048a6486471a642f3901486271a2c34f86c685bf17b41ce42db8a62367a169c5e70c96184a160c6fd25cd0afe2678cd4857b05dc7f841399eea091c6e440ad815a04e46c684f6856f1b3ca1586cc838f17dc0e38620856b3dc41fc8f9a85631a4c79642638d26073e0a58788832b32bc68e93151a55015e01a81c704c6015c0ca8087011241c40e7863b05620f0c53681ab08210ac601a82af8c3e44da155c33701fa099414c41cf838e00d4131819500ae021c0e79070854b15d424793ba82db3cd471e816d1dfd0a8e395852722ea1bdc0d5429d8e12132a14ad01b09e906ae92181aa85270c041a2427b89922fba132c6f904b7137426d801a845b2d3c6148355143108564c489a506aa26fa105c75d0b850776298853b147d073e0e3923f24520e3410541cb86aa2d520e0c5eb0d3e4a2a0dfc74728c506f629883a0817301440d880b8837712cc36941b58e861d245e141b3a0321a0a0d4c11b0222365a0d2ce5f024a3682067c15d09ba033a0d1c3811d0106764ed8d108333193438389e6804f009c833419580ae021c116418f867209720c5c4d50a49))) (q (ReplayFast.packedGroup 6 0x3ed40f28afe850b0f6c5e242638b560fe40bc87610dde1c9434182f327b9056613a815884af01942c04093a28e024c5eb424f8e12130417f824f0652181c3078422849f1c24260877d0e72235442b824f0c16367a049cbd504ae2f3c32b869300820a2c00e897704c616d40498283a6ee314a049c5b50cae1a4c00e93650efa076c36d870b0e121fbc5af809312322bfa131c257179e098c9468faa84c7098c381875a84c7195c349825d803a1df212bc04104ae0fe439193e484af01045e7801d0cae1a4c3be870307f1094e383811483c70f6c19b86d90db627648ef41cf894a4aaa0e0c38d14e101068a38041178d06fe46a8587037d01ee533833c80832f2c03d81c100820a2c4bb81ce83bf4ac464141cf898600745e78bd714e22f3434d89a1119a231447183d52142235c44293530746299c5e841c180822dfc03d838d07222f2c0068ae3179a26bc5e480dd0296109420d90a2837f3f640ded35317a10666099819900e9029e25686e30bc610a4053926902660666009906a808301ec29091470081061e1c789ae813b2e7c32b8ba480832f1c5e58bcf02262f5c5bf828b00822f3c261801d17aa2f4c34985e9118a02745a1818715c60be465d88b314e21c240068bc8830f0c040c381bc83270e549cb404197962f3c020869317a901065e78113008106365b4865716d5044e5ea865717ad0106261828b00f62f3c5bf801d02261c943a68815031a010464e85f906321a0c20d8273074a161c3b1839503260dc2020c4c305162f540cc89770082007426187ef01262b8a020c01d060206f429d8c85071e01040a589c8837b4d940ed8320833347e439290c30eb60eac2c384a7074a106c16c8464831b06345eb41938e4a130c17c8b09003a1d6c1c78587067a27420c6c01d115623540c3935282cf28341af89368227130c00e8113115623540b38bd70e161ce40c3d3e5236225da0b3cb670632106c53383a48227130c00e85e702260bfc38a902e822700745b58707022a1df45b1853123622d7a03dc07b1789043616481d7039e508a03dcbc700f62f3c5e583db0d32063206cc685030e1a0a03dc07b1789031e36780c70d99027617f870b116501ee03d828b003a027463b8c5518fe4dcc34c88c511ae21640408c6501b231ec5b9864d169231e206cd1b118ea14ec9a981bf18f1027604e807b179e03645e38b490516130c00e810d0226328c64e85e9083e1a6469893231a020dbc314902e82271a6400e81930769043626183db0d320074086841f0bd249747b885871112223c3ad90a111461c0c944867d06de209a086c01d1e62326206ccbc7179e0f6c03d869905160074366849501b2106c8bf40d98d9a1b3c8d786811d9a1bb43ae40c78e4a430c766875a813b2e7c5d38b9b172e0f6c34c81e280f7451c5e28bc700f646e4145801d013a1c8406380d9021a31f46508ca702ce17a420f84c307b6044c53241938bd2107c26183db14ca2dcc089cd01254e1cc48c2410d851601ec04e80d907b646e4086828b00f6027408980d882cf4d8c92e411397a62f5c32b8a6724b9036663b8c910986299c81a40c797462e7c5cd8ba5174e130c32b81df083102768dc8003013a031c1ed80d91942329c64d8327033231bc8d892f2821b31fc7c78c7a81b30f6c0868c991f1e3272063c00318ee324464a8c93191e130c20f869f0ea217ac0e08257257214b4958853f0b0e052c24a8c8312ae25ac4e5409d97462e7c5cd8ba51742107c1ed869f056901ee8a3807b013a17e4390875b0aee394437c404194ce010204ec00301b22f1c03d808f0006436c0a283ef0e9e02741ed8edd018e0f6c63e8c9b0226191a063d0db07b6051406380cd02cd044e448885b11124284261858b23a215b4274841d09fa064c08987b110fe168c75e85c5096a3fd2063c01d021a31e464e84c314ca010429685310b0e3d5c635407b80f6073c18c8bc5178e031c5e78253179e031c0de8c7c84a70f6c00e81bd058231e2063c1bf018d078e4d081df972e4d6c29891b1173106fe37290510631031e00180c701b3313c6268c3f188e3124383869301b1031e001807b0516023c06381bf18be31646308c5b0e0e12fc00e88cb1ed2223c17f82f91d3a2d7457e81d383b624620e7c6ef054a1d6a0dfc07b0006023c06384bf07de0a2c04e83db1e1200740df8f31193506fe00e82c114ca31e464e85310a7e14ec0a58c6b12b2321478589cc818f2e7c5cb8ba717420f6c3838327066e2e648d88b9c80f701ec85381df178901ee03d9051018e313c6268c3f188e195c34980d90e0e1b9462440d9803a04543be8c450a6246c462040c780f64144372807b20a200740e78bc7018e000c04783ef0516007426180d9174a329c64d8c9304661c1c2f38f091f420dbc87840d98986023c20d828b003a02741ed8f87021a321447189a1074a211c29680d8818f19fc5e38003011e0a2c00e84c3018e329c64d8c9304660c9c2f3870718de43c417a9320818f000c04783ef051602741ed8f091fe63fe4063902d1f0618cc5d0814b03a5031e0df814b018d06fe1ed81be83bf00740e78bcf178e06f604783db031b51bc4d0407b80f61a1204ec003011e007462c8c951926323c38381bd022a31a48d88c8280f70274854807a821b0074160407b813a0c6400e810d000601ec6278c4d187e) (q (ReplayFast.packedGroup 6 0x1a4c947839705fe14c429f853b0e0a159400e88c9287e05140408ffb28ba051c0a488ef100a120c35183550b3e21dc891916d01e244e4198408181024f8c4e442398a5a4e9c0558b5e83bf14b410d8c9316ca077c0478c69072e23d42d380e10b0a36c421d8c9083af14b45cb935b0a6202ac5cc409f851608e41318fb911aa023c0eb809f18bd075e7dc88d5101e1c1400e81cf04fe2324a1f814504e6075c6268ffb047e02fa047c80f003a31646498b65119250fc7fd814504e6023c11f833884ff00741b68b6884c704bc00e8c9716da0ac46544239825e2e7c5d281d71751086e1c7812f02ea0a2c00e8bcf16862f545bf8bcb135e1a4c199421996da2da40ebc6930829070e0c68b64837f04bc64b8239195106f65b68b61263a2d7a0c3c095283a324a040c081138905d65a181c316fd017613a805c8227044c5a1412fa28e0102089d48715c5043613a92c880f7052c26482f280bb107c264814b214a15c2020cbd700f62f3c020869b1615010603d805d126e01045e786fb003a0e1c45588d5035e0e9c18488191eda23640de4041822601042a9838715c6033c3928dee819f0ea404c407b80ba044c02080cf179e2dfc49b807b0d361a3434c8a7117a62f141c8800d0a42075c4d78bc911b22f340868bcb20c22f441cd886a80f72b8c03d81af0e4a2dfc097817506d2133c538835b141a42bc27a8bc911b2471c384801d087a0e0c2f28b0517a105d653881e506b628345e682f90df600745e588cd1196217c44790af05f62f2446c87090b120e0c817850317a217941fd8b04825f1bec00e88ab11aa003446c827e80f72b8c5bf82f90df600748d8803b0aa62f244d78d570e122f2c0a584c900f62f442f38219116620540d7886b06e61c9479f856c821b04bc7ec40cf979e033c085c69b0381033e0208187019e2f3400e86fb11562354465888f119a42845bf8bcf021a0e348578a711792236438490610706372c5e58bd1141a133c6ab87211fb23db427a92770216086a0b4c0570275043602e893682170c0448c81db03fa07c480d82950c321be2067c05d022601041c6818702d22f3c5bf893714e2154c7bd8acd09ee05f45e584bf0dde0f54506814b021a07845e980a720462f1202fce4f064101765eb810b21da1bec131805d003a2f3c1c68a71179a1a6c662819f0a8206fc730405d821643b4085838d019e2f5c5e7826302d201048d885c502261d3c538835716861c945e48b7f021a14e4384805d099e0edc9ee8fd900bd01765e982750e4a38cc0b4810b1796052c26482f306222f1443084ad1fb601741b885870a0a045c0ba4371a4c22002188c80f218e0e541ba42f390da3d12131c10b030e43b2086c2630a4203663ae875b021a0362089c37920b62f5c08982f3070e044e1bc905b06e22f545e78b7f062226bc1bc804102260e145e6420f841e089c24f8bd0870b1bf400e869311c621bc6ab8bcb20c242bc5e44113979e044c5ea86930dfa2dfc18889af06f2010400e91b11aae2f245e584c902960cf44668587101a0e1457181af203a1c9473a437186f2416c49b8bd5179e1a4c37e8311135e0de45eb811306e206dc5e6819f0a823d421b8d1b106e22f221bfc37f12310e1627884f70dee0f5499a832086ff07f40f88f9e86fb325498b8c8286f3451c2968041003a0de42a48bcf17aa2f5c5e481130d264dda1bcc52d21da2f3c5ea8bd7126e0d5c5a181d326c90dc65a5835111a90dbe9e48bd686d74c4c00d42c78b6a0b1a1a8c01d11550ce605f85c0866f021c0dc408f811e17ba197c5b901190c461c5914706210ca61d58f6c86230c44193c113179d0126989804886230e3c5e7804121da42bc18888d907222f5c00e832714e2331446a43278e721c245e4409d813a2e9a188c04100760e3c87642f58de6084a01dd3ef159a154c0d684f70bc6177401d84630aee0ce2040c9d10a62271a020d14700822f5c04082f395c60d445a182ef8e4a0e9c3ae42c1874e0f0215ac3db129d0a4634c85e0817f1a343498ca0812b1a6c3498a92812716ac3de4081870e010202fc15f09ba017a020d147178e010416080bf0082024c04082c103ae14845bf828b1f562f3c5eb8095003a0a8446288d704ff4d4c5a48bd0812b00741c68bd30bd21a3446288cd11ae4d4c04a41d78866047415a81d704fe0b9c8558290858301045bf808101260a2c1c8838f0582075c5e7946d17ae3eac150801d118a233446b935317a617a404acbc9003a1304384877105f202520ebc433023a453c0eb86ed05921d72160c38f0b56098c197408181022f1a142c72507f102060208081179e51b47d5828505820b6634c8bc4858300749758a64856b022c04483c8850f1a6c6c840bf8b6a3f641634081850e2dfc020828b0b56098c7ec82c7017e0e349748081056902fe0208263179e02fc34c868d189502fe14380410b563f641638bcf04c62dfc145801d017e231417c8859058217a41fc870325d640ba163c7230a12159a15ad2e90b5632446478a8d0bd609d4698841b0f220fe2143c041056a2f3c1c8838f28da0a2c7d58285050d0ad615a804105162f3c1c882c725d20202163c5ab2519020600e88c510b22f145eb808117910b066258ca3010231b215ac041051651b41318fab179e0e3c1428391050f29c434d801d118a29943f1888d0982) (ReplayFast.packedGroup 6 0x1e408c93e1281a006c07c82ab0a5a2f64016800b006a0ccc397807907ba04649f0940d003603e45368273080e1d0c01686bb0df62f144d78bcd17920d8c30f862128aa0f540ed8a710d3a116c146932b0146125c0cd8e7e823300b419983710e5e002c01a8a4f06de0db47d5811917b10db607e82a7288a009c1b993b0823300b4199800b006a1cbc03c8705005a0dc437d836d135e2f1c5e68bd115c603f408c8bc886e70f0c30f437186024d421b7c72f005a002c01a833300f22f64397855901fa14b4382802d0df60db63a18bc5135e2f1c57180dd06c6187ca2a83d514e21a743f143638be6501c3528bd3072a51d49ba43518c3e392c310433989da1be2199c00b06634f9c50641d78dea075a196c743144a28ac51682f9144d00d6016832d0e5e00d419881ff21d90cc6397891921d90cb601a800b06230c441af8a0c864f0d7c4c44311920e19544ac41d78dda075a12ac01b0f3a069e1f1861e82d740dc2fa825481e718941f187a4806b1cbc016807901e6069c2ac803507c60fac0b583dd003603e4155c13f027a01440dc42999996306a0fac2e9037105ae016803507c60fac536800b01e61cbc0d3855900f205ac15580f9003607d40e382990e5e15640a18337213e36ec50642ab94da080c0b5c6210f4a1bcc376816a8533411c82b86d4840704fc04b813c83af0d1c1a281c713e900d639780f3005a069c2ac86250c3e1bb401a91c30f3a06560bd80f900ae04fa01ac00b005a187c37686f50de600d43ce816b81f2054201ac0f3005a189439781a70ab201e4101803502860cdc84f8194804f17d401340f3805a03cc1f183eb14da075c9a5822302d61b320ebc02d01e60f8c1f58a6d001641540e3934a81e700b4312861f0dea03cc9a581cd844609840cac6d102d712c4254808c81e700b430f86f50c4a073482a800b805a1ca48cd91790be200f40ca800b0e5e00b48cd917901e605ac01e832d149e42440aa835882d700f42f88729032a00f42f8872924f60fc42ac83c3227e015c155813e81e7002c397802d233645e401e85f10e5201e41f383e30ab23eac3208a6d0452015c132801b0b7a390414c80cd01e606dc0eb8f4f1d5e3c6c0b589ae847302240dc40f3805a466c8bc803d07c61ca42f8800b0c8208a4536872f07ce156402b8265053204fa005c02d233645e401e85f1001603ca0cad3e10c8208a411c40f381e64f842668b7c81e703cc1f8400ba33645e401e83e314da17c43948e41273a002c0ca834685f70d240dd403b871600ea17cc68f083e2afa179c0dd06c50ac6301939c8233163c08c427fa5ae04ca016c02d179d09ce3d984751d164ec2016c64d005a2f42104c01900260822085c749021506760ce8cfa84c704ec6c684f4849f353ca0c9220847f133c37c4239a0362df210dc3d51b3d086609a834683db28e429a8a3a83bf0eac04641d7a48e25a20e8c4db09ba10fc0af8580838713c40dfd01b07d213da0c6c6f309e1062e23281d108d1053e634853118b100b60a7802d1419053e0c5814f246e053c1138301031a3f649198642832b1bcc28b93aa829f089c0a7934a831b089c39481948317062c0de818d27f6089c3948c20837b089c3948fd9035f190432185fb1af906363948227262206341ca8bd9179e2f345e48bd30b1e1a3446f419586020e1c1a1900b233e4de20c6c2270e52053c1a1418ba0622f3a0bdc30d0fd50466399873701ba13046ed8855203e217c08c915082171d145dc40f188424ee2055c1fd123102765a183551419023e0198387035d01de1cb817b0b1a052c0f6403397ae00c604f86fb025e00740ba81af179e2f640188b4316fe26bc5e68077179600cc04e838d119a020634d8a70806726bc5bf8bcd00ee2f2c37d801d178e25dc1278bc902161bec466808f11bd00c60978bd906de2f3c0d7809f02ea00cc5a1835516fe26bc506814901e214b49f2803101562f2a018c6fb003a00c404085870d321b8c5e240f18df6007407888c9102a1d3429082d88293154c0be41478b4e062a078c1450df600744d78bc702962f2c12793e3179101a6201858d0b2a319a019c12f003a00cc0348cab192a329c5b58ba70dfa1a4c04f89d1010231fc466809d872e407c40688b70b0e0274a0b409f871e06ba04ec145244101a60d7832700d102060a5815280d301a401980810a5a13c427b86ef0dee134c1aa8321141a07c47274081825e05d4034870b071e2dfc019873911aa203ca0b8145179e2f642e88587244202044e7814b18f9020637d869306a101a61c78b7f006604bc5b28b690d2606340ba82190a5a2db44d386fb1aae2d84018858d037a3d345b14033835e0a2c0978069195632546538b6b174e1a4c0408815287e09cca2e86a30d4200cc64e4081803a1d32034c21b071e0204001809d037e275438280690cae027c979852d0a6231bc39393e30b4e05fc0c5409f8102275410d809d037e1c14034865703860a2c00e824f18de027c1c68186813f0e5c00e88cd11de023e406853280d306fc0e1839700060a2c00e8c93011e23d43ab8db10d7a0654466880d00d250fa040c38f04360a2c097801d013e2f640eb808118b22d7462f8693251e50fc1398c5f28ba1a8c3508c5b28763172040c21b071e027c0eb812f17b21c14296828b0a62077c11c808125e602ac6374081803a))))) (q (q (q (ReplayFast.packedGroup 6 0x2169e48149034207747ac838f0a9a0aa48d887450e5e1bec1aa83c306622854015821513d2283c20f82f9010a0c9450d43c383ba116437d81a102924f247ac8f4d071e1d14462888d011e0d542a682a923621cbc1e181af08a62f143a29469181e30ac17c8c2288a72fcc22d8bfd0c5a4c8a1e1c22d142251a450742a98b4e0e1c1e141dd801a05220d0c4530e5e25dc23982a92792052422984590a5a1d1437d88cb108a068407183d503ba26ba239c38d1eb10aa61c793c9029242bc229872f055214ec9ac445388e611642294473871a1d14385808f0e5e1df4347850e876b17c41da43eb860e0c1431183e307d6006a22ac3490da505260a4845500fe0cc49f287450e16023c39c88d506aa0e344f4869108e5052603f847b2792052405641dd94e22f2c5e2841f161d02b62a984f7090202b40ee447d8d161df222ac48300fe11f45f98c030a621d14385808f0e7223541c68454890711f4385808f09061a343a28f98890723549f2873884f72ffc13d447d80fe11ec38593c9011e1cbc37d855309e213dc25f83d5071a0e9424182ff08fa05241164483870e05241e044818aa613c409f84d3021111f63a285e921e111ee385808f1eb20d5423d90130e7223541c684518662114223dc745011e0e341d2841688f31bd431043a987ce468c22583a909e903ce0d3903701e5027e397809e88ef133c668922088e73fec5084471995a127466944518e8a1bec22889e888cb0f9456444638d1e27b2129cb4d168e094c5a8445f8d221a2c5414453811e114a22dcbdb083e2fba22cc6910d1e29ca22bc68f17cd11561d28ffa88a71d1479642c3825e318a11ac2c30469114634888aa889f4aa460c40278be2009a0f1c53b03c5068e37881a285a71a4c16941a78bea069a225c4d126dd11263808b70876714ec1d941918dfa064221ec72b27a507260e491fc884f1bcc213442b8e022a72212c30120a9108e34e8456883b2f1c29f8936881f30745fb8ddb180d086e42b821a844b0b7413541a38dee068c9ee41afa6f60dd420783010e52089c1a181af070e0ec48cf8224835f1ca41138fd90c8648cc0d7441987e613da20bd0130ef90f361e681ae80631cbc01840418e5e0102209d3e50ef9103e48c80ab0e52089c0bd8301241e4d7c0618648881b31cc2988c6288071bdc9b79313159109ee13d8bec8443355c5d941d9844207621dac72104c90cf610283b4850313242ca833c8397072c50f41d985020762200c0dd27490ffe3508d1887fb321c0ce43f9963a16021f8ce651c2e388c77343df878227da086c5eb083e04321ecc7490e8a28221dcc70707710f2e5fa853f12890f261db8b50878f411c31243c389aa36dc2be817f265214a21abc35713490f061aa8a06877b03bc10643798d2228d20acc2ff02b1043617f810c811f0de41de808f066307fc31086f526a1023e0478330877b0de4004837487771d243a28bbe87731c243858b748003018400043b786ae2512047c08f06f10ed60fb901a811f0024397808f26f602721d4c4d3206d0e961508a8d0d2232421d1c3a316a9068e2d581a287470d5c4a441a383461d7a1cdcd030b1233c2035d01b00d5035e53e8c2504ea2e22000c0d700010e661cc8ca10d222a4a1ccc68b0d2e2a421c2c6e109c9017617f805c87070d5c4a143758e5e0dd21bcc0091eb10896043822526f10dd61c3803086e31cbc047436da41e190219cc387075d0bee2078642840f0c443928553013100b630e833880331c941888e3305f60232004c0090032031c103401980120064016872519c500661b6801886df03241a2436d80122d241984351a79e29cc3478a8086671d243a28b8c82a31bd40a8432b81fa0caa01ac4d900690cb61a486ce86230eac861415589a6280a005d14d09450026005800902aa33a401642e797ce1a74541400b80162f52155c5f30f163e5415583dd25261a02103c00917a907b62f8822708de4e74501917883bb050c82385e282ab002c00c41198e5e48e45178655193501f60ee81ec804b05ec81b4019941a19745ea4013a61a2b9a005c019043a00b400580130032009403e938b20362b34188407d804a4e2c03e401980321b3203ed01b27c201f2012c3ed234d0066016800b002612cc2558019281a0f7480d8acd004901f62f88b7c8033002c256872f005a01e424a8013003228cc3a1807d07aa469a03ec6fb00fa046422d8ccc8233289432a8c4880fb262c32a89cc803312ac25985f102320232009c6cd0016004c00c86ce804b01544bc808c803312ac1a440138d9a1b3c00584ab05ce00b419993b7005a00942fa861f0032004c1998b1b040e3594397807900fa002c0aa819b002e293c51986fb06a21b54823838702be160c19686551b0e2a3c624806113990d4601680250bea187c1ea801900260ccc58d82071aca002c397807902aa066c5278a330e861bec1a883410d9a12541c3817f0b060cb432a8a8f1892116c4e6435186da002a012c6cf005a002c0aa833306a217dc0cd802506db0b14175836389661b32199c521001505568cd9179007a0ccc00b83c702aa4322199c5f10a420d42155c5f327390a36a028e6c84e703fc0a8419b966e08ba08cc72904561902010c021180214c45f8400b805a0ccc1b8800b246d028e53884f317a500d6395842a801700b419983dd0e5e) (ReplayFast.packedGroup 6 0x3a6a0a9c479064105161f684648257049c190838d070e1bd41828497279a06cc1354127870e429c9bd803281af0c84201824e8177056c27a407783fe1e2a026c1e70961000e1c383af071a0e3c02681db03e207fc0fe8003051e01dc85380bb02ea09d406b83af090213541ff8c2481af05d45608bc1119622ac44788f50e760f0415487031d3a1d5c64f40bb851e0a5480d83d509e205d42aa83af036e2b0405d844f01ae3caa05dc3af06ae2f04465888f1d0e120a03bc04d03fe139a001c12b009a0c7c0fe81ff071a0e3c1c38477000601dc16880a587ea1bb408f407783b600741458187179e232c44780771f5a011484a407787863a744e68ba116ce31e464f80771909000e1c3838d009a07c4095847703fa07fc0ed83af071e406c14a84f102ea000c8248555028a06dc2de873b0dda1a0403489af08c23a5c79d81711c89000e80d84f10a5a0ebc0018d751d3202ec2a481450b7a02947f78451024d051621987bd27aa09fa052c5bd1fde049c14e80a4817706dc1c181231e79029609380bb093e1ce4349869711aa0ff4052412b809a07fc0ed8387075e0e341c787a3053205145e083eb02ea04ac1198bce82570e1c1c7838d009a07fc0a281f103fa1e8c1f58175052a0fcca09901b076e13c401583af057a41242aa81b7020a04ac0b24145871a01340ff8299071e1e8c25a81fd03e2076c1c383af09b20a540ba806108e22334455901f110200cc5e78bc70e761d04377871d0a5a10d4263839b028a054a26cc3f3282646ac25d447783fe0fae1c384de809b11dc19086f507d6013419084d90de20e1c01583af02ea1cec15e430388da11ac0589126809b0c8418286f508ee0e341c783870606013425cc4970d064f3425c44dfa14e00ca026d177006e013498344dd8be6125a26cc3870913429c26c447788ee1ffc19044718dfa11c4244424f996a4fcc1274477870e0ebc26f802b2916137401584b502ee11dc7f344e7870e00ca26fc3870f1600ca26ec38709b345e401941a9870e05d20d2c1a90349135606b8f9c898f232c3f18a65111e3ed2262c5ff023f047c24844bb8bfe1a0213ac6fd04e9050602881b1028111ce3a18798889b0a1c623869d15190af600182bc84eb1bfc6b1827519b108ce1f786fd119622a415484831c8e3f5c7cd92e1089a08cc3258c4888e31bfc2388d6e886b12d42de843500d23f9445b8472846b09c411a826c886b0f0c646806924ea3142030c7430e9234ec4d68bab00c229ba1dbc44b097651c421a927c87070e0c4c1897d130a25ea1c1c4c507460e0c1db914b12990d5e0db84c6825716f4095419f86ae067c60f44cb9c320d5a263c6fd089e3532262c927124a248c8a5892a80f700ac03d44b18b86177a0cec53d122624d449489811ae25242002c02b126a24a417f802b000a244c49a897b13021bf4712412b8962067476a81171e75046e1d781b702ea24dc08d812b022e368208dcebf023636ba251c55b1cba158a181c3031592047c25144bf8dfa4c9218cd43b0bf22ae418c438392f60e0c49144bb802e12520b2c005075e06dc0b28e1911fd0d5e1ab89be897340b413444b19dae045c79e407b9302240c4b68975126a25ec4b1807b122512963a387491769128e37a8491159112863a387491761127e05d849f0cae33c48d08d02833b067405d449f8176195c1fe449785121a0a24ac43b28e112462188686891b17fc34444898dfa1bfc66d43ff8d3e0ffa1cdd0170afd0a6614c86970d2a1a4c54d429985322b0c34e8cbe85331a6434d8aa0833b067414c864b190e0e6a14cc2991a0a162467a419d8912192c0ce44898532344a093cb23024e12e42c48cf8814b2b4c56380a514dd120e6488c991942452c6524153803a0f6c6288b9502a62d6a240cac309022de21e0c3c11941120668f8cdb1a363dac5dd447396d211cc5ad447b8d221df2000c9d1189e31844af800115290d761ae8d9288ef329c627849d191511ce24e8b62882327e49c8440b8816256a154c4110551116e4ae895912c21a8c22d445fa446116222dc92f12ae24844ae84df12c111661eb868288a7114c12082471b99114e6e082591ef111461dc877c855b367c55a4139855a20a2061c0c30035031609c80c48853114494940c5818a09242144451878a07dc1fa413984be091c09c8f930ce63e32034c06918190f0e64483c3139d10468f58410885336e46df440b88162572062cde71b9219cc6f840bb818a02ea205c9591222102c4ab4275975a09d45534411a5b232a205dcceb1a2a165405d43c3974a32a45b4807718f9031667280c501750f066548c5f16d22e947b58a92872f230c36543258922104421785ba8553490465241478e56153407e814683bb1b8c89d9438834317ac3548ac509f618d204cc725062202620ccc4cf08ee0f142c141919c92483c5be41498e0e1c24602409f8e1214d43be402b968600ac5e9408591aa235c4458190805705243a293c9011e1bec85781dd0342021422f809f06aa06644f483c123620bfc7128397005506660a48f59279242bc0ee808f0e8a0684042845f013e06bc8d886fb17aa47ac5bf945d17b1027e38582a8810b027c0ee8371279205240428f59215e1c2c047819906aa25c439c845111a90aa639789770ef906861c38f588333153443284ad0a861b8c0d881990851)) (q (ReplayFast.packedGroup 6 0x24629684f080cf019c048852d02f9019e0d7838700ce04bc1ba80090122046c560815903b603945e084bf0bce0f2a08dc375015602442968301023e1cac07580fd0236087c06182a2823f0dd4004809100ce053c0ac81db25c24cca08dc301032a0c82085c7250756460a033c387071e046c1ba809102164e0c180815903e207f40d5816300ce0f5a08dc38f06ea02440859383060205640f881fd035617fc296850d12a9042e0ac81f103b6056c1ba80ab071e042c048852d0012046c09283d726be047c340841b05322edc37d88c5119a2234850814f270209ec6ee856b18621654602415b86ea0244296815903e202ac1c7812503e2096c24a935e824b03e40ca813f0dda015c24b834105921a0a085c10b012214b41c7938312aa16bc07b410b81220dd4055891903e21c942968301032a0f5c00d8ab30d0102460d7838706ea056404881db0012061c085409182b207c41ba8091025e0024180815b17822b0409287030ef9056e04884cf02b207f40f8812f06ea0e3c180815b086623cc340817f0dda1cb20adc4d90529047608e877c82b324641ba412b8e72235437d88ab082a1d245c94125847e353c3018e4e824705243be4091871e0242085d35709421df43838c2281271b6425f4091835e061c1c3809302160dd40048091176e1bec20a88c50efa21643838d0512fe338477789e48123024c1ba80090122047620a81078e0e30c2049c1af070e061c0858375020e002437d811d11aa3f4c39c86d7118a21640494121a5ee0c4a088c5e70c6d041ea36812506ea0a14083410b870e06bc091812106ea045c20381110123002439c88d50df61054455810b0e922ef45d78091039e2eaa088cac105320444219917a824306bc09041278bf251aa090c12102470dd40c3800906021bec08e88d51fa61ce436c86d7118a22340918320823b222c45586df023a1282090c3750e4a0a14090811185322b041ba811112310486090812586ea002437d810b11aa3f4c39c83bb0db2231444689190247076c30a8c228217002437d888b11561b7c08e810a82430dd4a36810780121bec0838fd30e721b6436b8709118a33bc446811d83a61852083c0090df6235445587490dae041c37d88d511561d240048b8717022e240f18b82823702ac18080eb02c6087c0d583d70de648aa08bcd3d27fe03aa088c43303e21a040558301079e096c07c940728460472083cb89012310cc78081db020e1a0203dc1010e5e1bec1d18187115623541e492f500f602441be41018e8e1d245c2409398222fd44a28eef1371014e2d581790126014c1bd40e597e614fc4a140d7803a02ee662891080d3328c627841f18fd01961ed92ff0201001624984f080070cc400280031bc2139a030c4ad08da3624099404d8b5a1152001c00302221cec3788321009a415c36740559e4e2f62026c38d02224e3c03083a5071e01541c380051dd605d41d780030e761bc419093c304ea2f040fe81db0e061d0429683150d9e0b84174918f009a01941ea83f5085e2f3c03484c711de0b0a032c46b224e11b2026c6cd096e315c85b848704ae0194034804c80c3000c088873b0de20c841c386ed1b5a423c3414055800a32f4088400580c20014001838d071e03940888d0900aa035c05d40e5800601840028387075e0e3c088948300aa06dc36780bb231e05d4072811b12024f0470c40e5836e03949e0824e82230e1c1988032820f1bd419040bb86420c1411a40618006413c1c6838f070e08dc273872f0e821cec38e86ef0de213d41908d0902ea041c03084ad08da463c313406183b60ebc3d180610175041e8b59057037502ee29686bb020e0a2c22680bb1d22374471f81252012131c4a840bb846602ea083cfd51d323764082c1250177254415a895680f714b4071816e800b429c0018387071a0e3c18c800500f602ec24480d783fe07f41f783f5078a05ca03dc02b29160ebc25181b70a7a06740cf8f38800b429c1c3838d00060c64015948b075e001405d8055071a0e1c853838f00f607fc019407b9e9a0c648bc80d7064205cc37b8307020a51c40d2807a8177429c0d94055806e40fc52b8054800b000c853815b09e2158400286cf04c20bec1a44005a14e02ec1c78387075e0e3418c802b291606dc8bc8321060e100c0af8f7709960012072c0e50246045c72f40e59cde044475f404d9d2e3cec78281211bad000e1c383af0006049c0ba80e502564e3c02682a91d361d047af85570aa2041c0f3404da71e0e341c3804d0e7a1bbc37884f102b101367af938f071a0e1c2ab855107de01340acc32103fa0292026c38d071e0e1c37a8305009904ae1c38175024e0e3401981ff025600ac65183990552327454a8b6b174e17ac0ac40e5870e049c001838d03664e3c07281f103fa0a543a08f5f02ea0ebc2ab81e704fe0aa40b241078222041c76c427f84fe45ac39d80870dda125a13fc1e702ea0ebc119c1070349079e145845a81cb0e340d9938f070e05d40938003075e03943a082a91ebe155c2058165820e0592072c1b301ca1cf4378832081cb000c0d9838702ea0ebc1c6838f0aae08cc8bb83210dea0c1424b81e701ca093e70c89ae84670e341c383210dea0c1425c41b3870e00cc0ff80f502e300ac5eb40a585a202941f7404d8d02125c22e842d086601320b2ced90222) (q (ReplayFast.packedGroup 6 0x1a5c34a8a9880470e3c01780230e4604340a682c50d9d00be0178bd6808f0b3c542402f805e008c001802b0bf24df4a07943a8087130c5fd402f871a010c0158c39008600ac5688003144230bc0178a84808701ec61c807b012e008c0018a21008e01742238245183e129454282cf172230bc5ab89bf182a0bfc3298715029602445fd86ff0986012c02188c51ada40bc06d80d310b2171c16f91d08123008c03d8003215e4e4202ec07b0006025c510804705da2e446178c1f150a2d5c5f487490ca60844167849d1ada1bf46ad805d185101ee00181cb00460b1c03d80970046040406c865d000602b4048835504a5036603d8697258502b637d88c5111a0d541168a5f24de2d4203dc023058e000c04b89e90d2e0f7c3a486fb118a235c03d80ad02321c2c3be8a110a76285a056ca0103064bd203dc097004642bc03d80918be602447ca4097a362008e0118721024902260f084be810f17c40a2823e8107291404f8a4080470e34011406187b60c8a011c12f00460c7c23c402f986a194c017405d838e08c2019c0330a8214d44844033947e14e4485402f859e1a7c36488bb117a229444b808304ee2d02011c023006500b6001811e804700bc190814f000607dc1028023005a01742ac8fab040605fc030825b0afe021c0cf815e810f494c934814280c33eac2ac93c3000608540158c15150a2e4461a814b1de501762f98061229e0652016c023064207dc001814f07524f84016819d00ba133c3c981a5033e1b3436780b704c500b62f986831b5a0a22011c02f0642076c001802d0752021c5108089023630e45428c2f1722008c61a408982ca30e2043c02b077204643ea811b083640440e581010e72114446a869710d22aea029c6970d2a29ca016c053005e0c840a78003005a15649db820302fe06941e98d64805b014c01783211aae353c01683d50e06021c20d87d502e1021e2968003010e2f5c08c873911aa210c1aa8128810f000c510800302321ce446a884302fa2622029c3210006081402e87d5276e4f840ad402f825e0c840a780530a42000c056802f010e0176015805c810f000c056820503ee17cc06c93bd002e07240c58761010e4fa424c81090bae04ea029c00306420efc0a782ed035e014c08281a71b7645dc04b8499010e022425780e5022d04160298003015a0414017c5ab026205e4017410580562b440824053800602b42f987d500a61f5417683bf013a06cc7ca8dbb08c2025c61c8a85059e058c10a83f1049205b20d9c0ad276d014e0298d64835f000c04e8a3080fb01f45238a430a5e28f20d2c17f2836160a0cfc4850d9906562f993bd0faa062c21c8194833b4cec21f4195810e12dc9f4418b9b9e341c144417d941e287c50b842313d105be3a3874914d505965428697094a30545fd89bf18162e4460f827b0dfe0d9200ac01508bd047e9b68d4e823710cc3ea4023859e008a030c1f70be64ef408f80610235057e736821482b74ef499381c90ec101ae0fb820500d505669f08208829f000c208411f81b2047c34193e91b9d04961e68fd8822f129c23440478d2e2a12001c1170006371c023411d8dfa49b208bd147008f011c5eb410d875a1d72082c4a5150a2d5c6178be917f62e4413d8c15186a1c5437f810c80bb2a144df8b5717d2302c5c88c1500ba30d206bc5630a7a491a023c38d008d018621b8680808f011c0ff891900c102ae3ce8620814b04043be4091828a39ea03bd1db2375019e3c5802a80c300ac03b8047835e0e1c052837501220184023844b00cd011e1c78061012202941ba872b0602246403380ab03fa418c8ed804681571cac180806720c6062a033c91905624d7a030c37500c2035c296837e80c3019c04883750e5e035c2968fab10ca4e0c0d681b1015601d403040a7871e0a1405340e594ba111206bc0a5074a0dd40528009025e2f04203877c812302941ba92e901ae04bc07284cd01222f04004811c81cb03941ba80d70a5a041204dcf3101363262082c0ab09e2134420c40e5825e101c0528bc106ea4ba4004877c81af0dd406b80a5025e2f040ac81db25d2045c004841d0efa1b6438384bf1845035e052812f06ea0024072840717824ba437d80d7029e10349c09333119a232c80f8893111e04140d082f91881035e20380d681cb0dd405292e9071e04bc5e08407001203940a7840d26661bec46688cb203e228c4478105268239342c3841b04ad0416624946918b503961ba812f014a002406bcbc125d21df2063c5af0a9a4e62052c38701ca05640338375014a07340af40a581ca04940ac81fd03e2019c39780a5203613c42908560814b031c20380e5024a05641ba872f00ce002424d81fd060202942af81050e7223541c781b71ea2113c67980d6820b12b484a81dc81cb05640f881fd02b60dd40ac80e5020a057e0fe81f106021cac0d583470bfe03fc9af410580ce05640f881fd02be0394092837500121cbc082826f0daa02c49bc410584ce126c2af8eb11bda04147fb415b852a0fcca09815a81cb019c072815882bf3df41fb815ba52612ea092c37502b207f403380e5024a116434186ed02f504960338159070e3aa436740e584c21b3a063c067018e0dd206cc0e501b21b4c37693cb0d05047e25684a902361a0c37685bb0eb5046e84c85bb0ec1039606c903b22f5) (ReplayFast.packedGroup 6 0x28405540a78d1e2f12050c15d0331025e2a480da805f1a545ef8b6f17c5008e0338083011e1e2c04b802301424f9405781490efa00bc1428c1281431e2c01180af012e023c9f280a08047020c04b81490f16008c047872f043a0b5405387450efa031e347933c815f02bc22b8c32815f1a543458be481431054083825c81231bec04888d50e721b5c926409190ae024204bc00d0045021e604869517b9018e14f8af88047008c01bc083246d00be3be87390e8a23545798857137646442074023805e1e2c0418067011e1cbc01b8a9f00c625c4043824b0ab205243be87390e8a356446a8af30636008a043cc130efa1c1c5e84063850a46c4609814927ca021a01bc02f0f16023c3978063008a3eac2ac8149006e36043be40378106023c39c88d510ae18941ea8036808b019c18887250106023c39780fd08ce011402a934f20420b5406f87450c460f541d940638f1600bc03383110e4a020c04782851c66031c0228055014e0524609877c80ab0d240694045810629641ad808d2926011201bcaab14b2367c7e389b4805f1e2c047805512e200bc54f8415020e02ba017c08f01061e2c02a8971005e341c04b84070e7223540508b1b0c4a00dc136818f00c5025e03380fd00aa1e2c31280638106023c39783d500c64c3c06b8fb9012e2352031cb1b006e034c0fa813a80ab00bc1ca878b00ce023c0318a9f01c61cac07e834b198203c41548735153e1bec02a40f199821df43828bd880c718940418067005e03c4683808f00c62c6c01b826d031e04fc09d80ff8bb21b32031c3d500c503c6056862081c74f9420380af953e0972050c72f269e408498780970e860452017c6250f16020c033808f0df60f5493d9091015e2a7c01780fd1032028418480c9178214b43be88c5082a1b6c42c84e517f9035e397934f20424c3c3a183b2815f03c4033872f015e2c6c069803705d206e406b40af81e20f54041808f0e5e038c07f8d8d208e02bc36940ff81e249ec033872f01ae4e5c19b822e81e3424493d808307aa019c04780f1005e03f42a680a1019103de07e854d027d03c631086f50dda055c01b80f104e24fec1a440f18c42019c05683d50106023c031d3e500c50396152868081c73eac03140a7a04214c49d0402fa7ca101c39c88d510ae029c370802e80c71cbc81093a100c64c3a06fc6f302a1036e26687b308ea4ec41f284ee81b3323429a8c7281af050c221813a812f1bec52c835b012d034e1388b1b006e1892064c0fd027e511401b93a28167075c31040ad81fa153401340a98152296c34e8b1281531a5434b8a50812f025c23189f2812f1d2c13e8378810f2a7c3be402f8efa00bc04b8d9f010e32e2053c4e5005e10545fe40978d2e13ac6cf89910127037452a4091870a22aa043c02f0d3a0ab2041c919006101f639780010006288c397800106be2532018c38700ce00c203dc537196d018e96382da809741443404047808e2882000c38f070e0002022c9e90d222872000c0011692018a012c70906a5008e42b840e800304bc011830100c6037c1c6812f0122000401180630452009418082050769000600180910096082401180010e4a05ec031847f004a0114176828503b601ec6dd849319fd01ee56083d900fa2884047877d0126020a025c0230602018c2498e40808b000c17880871a9d0096048802500ae008c000872521861d6c0e2813f02761754025402580c6008c000809106021c940bd8025025e17c4022861e80c7018c01180030002109407581c7025d018e097806300460c0400087250006024486790cd040a0a4c04580f90ec640dc3ce820b09b61be2031c12f0046000418089190e4a05ec0fb820500c601d63ce826480c7008c1808725000205ec48c8025008a246410281f700061e7415740458c3a01da012c12f0006008c0008919071a05643928024800304bc011804500020c047208427012101160118003008a024486790c2808b04bc048802300021c94180834701fe05aa000c387071a02a403180010de601ec01180750d06029c0228fd9064a520203ac12f00021bcc310813100021bcc0548621040a02b40598cd70046018c03d872501e60334064809700ea34843ad40978006008c176861f036e39b4001910101ae025c0048902816702a403184f707ce04ba056c00100c602a401180f70b6201ec37980450d060ca41e884a7022e138c2f140a9825e000405480230122081437987250602055c30f40a98002134426990370121025e7e78fb11cb239b414b898e80c704bc0008091067a157a022c12f0002024401187250de60e740fb86f30602000c0788063045d0006097802306021c9437c80031c8217dc00089f521850006069802306021c9437c809709e2335c1c685f31c82000c048861d040a02b400e8a0d01660c4402282eb015202dc23683510002023c0914045836e1b54022835d135d034e04b802306021c9437c85f71c82000c27880d313ea1d72069c5f300460a145d98725071a000c04880ad093602cc1888e3306c60232059c2ed07324e246f68f911f9e048c9d940ad8006016204bc02306021c9437c80910c3a02ca048c919004501ee1c6838700461c94180902d00f61bcc078407b8e4a508c861405d8a92038a011c3870045011e0238c38809708e42dd402f805e32cc34e8aac805f)))) (q (q (ReplayFast.packedGroup 6 0xb649ab410196de0402084c69315ea012e4de8c0908022fe2020c0030026076c0048605008204243a1804a82130a4402084bf20e6179c1ed8bf4820f41cc081c7430e8e305a055d387056d01d603a80aa82033ee446d87771132235444587050bce37743238cc711821a8c31b8635047644f424540f58c0a04ba026c4ad009a1b8a044c69b011103c61208dd281cb1bf44558cb1017a07940b740dd886605ca065c60506e1031e93193ac8137087c9a540138046004c5e740798b2a01e2032c88b11764bb2020c149267a08dc37d8ae517ba2fac5f18be70e861a4c3518acb08e63cdc06581e50b3616749b3403193622f6c5728bdd04f60374081401380262f12014c0291f71004e01889190082004c34c8031001210540329012810f2bb404f8ae880cb1a640188065010e1ecc2c388df072a4e5c9cd847507f61bec34c8743115622541074087802600c434c800912e21052032c0130d3200c4004923700060c0403e8743082a1a6437d88c5111a14b40048955010e00cc1af80651281021e2668fcb09de17941cf4065813e24f2009c0130083008c0208bd880c31c943ad90c30b62077a025c00300120b0c34c86fb018e14c457489b500ca3012022c14700961a64022809a80971d1c08082c1182d00de19388fe802700c448c939b0d321bec0188009082a14b4009803700961fc47a683951aae2f2498e8bca8097002434c87430df623144468389021900de34c86fb0062002420a852d022a004e0188699009600243a186fb118a22340098061006e105418480f5020e0c24004841510320e5446f85870a5a0a9c26b832b2082176a030c72f204251a416a40378062002402587430d321bec462888d0026002420a852d0e9e4f9407e808702824c6c2c385ad02120232009c01328d200da025d39b00620184025838901ca1ca41138f4d024d03963a186990df623144468009021901869cd803100960e2418486990062002420a80e501e203d4030404b8d321bec0188009082a14b402581159e9a355c3a189af16fe2f241408bca821b2f4457182d714e1012e01880f10d32002420a852d0e9e041c0a380870dee1bd402594448213237c1118192820f1a64082d3e50829021e9a5881905960ec2030c7430df6021c53a806114fd03d6113934b27c9021e3a186990df6231484d80f503ca021c37384be81eb2b9c0308af0810f1d0c06e808717e903c634c8009083a1052072c7430d321bec462888d001226cc4cd898f07b64522071c725044e049a018c0e3006242b2071c0031eb1037e47a88bb0486331a06dc5e7111a225c9808ddc81af07949ab40658bce018406e8064818f0f6c04840af882a011404882c280eb4d5c20a81e500e902ae5948b2103c62c5a050c8d70669020e29f841480cb1b8403240458c0a011201ac5fd0105005e00b8034813317fc248409789a20e82047c74505f1021e326844881070c3c0ec407989924a2a03acabd154a078c558404587b60b0a011d179004500be0298a828047008c1c8802e806f251c579402f806e011404790af029200bc07a8d4f09ee0d4460989e0805f011401190af005e00ec809402f808a008c8578149011e00bc1a8806787160ccc3be402f80f201d40228023215e019c047838b007600bc9f083ed14da17cc392810b0df2025c10f84dc805f05240174079808a008c8578083011e1cbc3c582d50e8a00ec0634075808a008c857814900ce023c397803b00f20e2c809808701310156376817b0f39011631280230722020c3c5835107aa008c033808f008a01541c5897106661df4383809117e9015603a93e5246e06b402a40998666033a03ac38b06660d441ea8075035a048c02ac54d01fa04f2022c78b0046020c047872f00f20e2c04c80a108ce011402a8358814325c4199835102450266041878b0046019c39780790e4a0d441ea808f1c66015481091b127ca024203ac01300ea024204bc725068603941b040878be61c9418893bd0eba1a043ad83a7054a0752011c083004648da03ac72f127202a434a93088047008c033808f013202843c580af010e025c0a480750666105a03ac72506120e9c938834500ea0cfa043c08f012e052480980a6805f04ac0a490130e72234c80f808717b200bc5ea40a18132008c2a9878b0142355c11080af0df6232c4548bd517a62f145e88b111795028603382ef01321e2c0118f4d011e02ac06b87430141035e05781490df6232c4668899203e2f645e480d717a502ae04c878b015e008c7a68149011e029e3be841501431d1461b40998046019c041808f012e052404c901301421e2c05380ab1826031c10e80cf86a21df2063c72f05aa4e849a780c7013d02ae6ab839301563eca053d0131782033a050c0830046019c04b80992026023c3c580a11826033a050c0670046357c03a409980ce008c04b8083011e154c050878b0442037c04c86fb019e029c46588cd1132407c06d40df843a0e4a067c1490efa029e3978351043a029c16a40a18046154c03380a10e4a033a050c08300ce008c04b862501420e241f6878b06a2304c0a4808f0df61df446588cd1132407c06d83dd0535036e0a4872f05aa4e8498780d783422f42050c78b014101d6184807481570fb41f284ed0e4a29b437c879d2456058c1b485ca80eb133ca248cc900ea0fb46a740a187da) (q (ReplayFast.packedGroup 6 0x7c7a68035002a000c010835f13d21a6c002807d0e0a1d0c0048a130a721df2010c005126d007e002801500fa1d0c00180350012007c01088d51f7200944aa890f120a133434d81e1097e17949d7402586be150450b40218dfa02ec1af89df13d1007e002801500fa1d0c001803500121bf40198fb911aa2374442801f006e277c53b8a7b00f6243a00fc38f002b48dc002c0050e5e00540008d3d01d60b2c0764015a736005401a800500121bf400f8147025a46c40818021012a232c447810c80431534026401f806a02040028605215e00244b8812f007d00569cd8035050e181400280fd0012004400a801303b608349ab852d01dd00560028011006a0a1c85780fd0e56002437e80150a9a051c0968141035a005c8d8818527ae4e6400f804f0b0e006c0468223272e4a7c1ca879f11be12340228bea802b00d41438005215e00244b8801501ea01d200ac035050e050a008c30b013500160168041071e1cbc0008005006a002430280110042005434d82a1030e29d453b8a87131e03741c384c10a6229e453487390b2a2c9a00ac02d002201049f2801480430104180872f000200d400480210e72234c80f885f002a1a6c53a8a7b14ee2a1c2c784c1004a12f42828321032e039c0b44015801200d400a8a7103c24d5a00ac72f0002000c3be84150e920e1c5054011805a010439780010006001401a80090c0a24641c381db0092154c7bd81c3176e004400a85211582016a024c02d006a24640ed80410e5e0004004808126ae03643a1805a805b00b4302812f006a00249f292e30092235201fc41517b1009600487590b1e0e549b48024805b4e6c028802d000a00d401f8553040e12b443286e3036204cc2478f7b0b8500fe01a8081007e052400490130e72235401a802d0dfa02141ea8d4f017e01961778392807f00d4016800500121bf43948227037a05ec988803f00de14b497188d5054202fa028d39b006a001403285530386087c7bd805103b600d404a80090c0a13dc1ea812f020d0146135826d00a213c40f4939480cb0024039803500c901ce8098035005a001400486050e52089c0bd806f030e022c06b800900e6021a045ca7714f629e43a3809e80e7040ca2b80bc80df133c092931306120642016d39b000a00ec01a8009005a0196040901302921ce446a888b02190126538801d198900b6394822705ea084c0bd85fd009100160028009006a0a1c30293e5015e2f12002c0350c0a00142a9802d000624649b684f6805b00d4002803b0026154c30280c709ed001601a80090e5e18140028001008224641c381db005a2edc143805b8efa4d8483940058012001408b80090292404c01a838b050e01ba002c0092736404c02d80350e52089c98883510202004c1c58227169209b400286cf026e0b84a05405ba73600d4004807300ca0e2c04c805b07aa404c302829901161b64309888f11b604bc971408b806a002403980650716026402d860507aa404c14c836680b7089c39484f509ee1bcc37b84d1204a086409b808b047a016c1344099a026181414c814900df1ce446a80e51a9e0f541b34065a026002406040418e5e00040a54035871a00d201fc729007d00d601a9236807f06343208229038500d69cd803f006a0b94394822702f609ac0fc836c806b00fc394822702f600d4237810f023100d61c88041007e089c394800900ca00d405c8127026100d603280f5006901960918114808300fc11380f5025100fe006939b043a0e449cd80410292002401f93e501ea4b8c46a88db111622643bb806503b62f545ec8bd10d46044413c92ec80cb2f5474e8bd0807f01940fc803e80cb02640378553012e0a6c536821f03de03ec13582cd09ee0f545ea8bd105520194169406f8aa6025c392875b0b6201bc085810903f229b2020c01303de07e408f8605025e010208fc29b0133003404c4119a69604fc136410984460892080c1db26ad026604c939a8183076c0a240998722087404c814900420024397873911aa215c08486fd115615646c040998722026205fc1031155026610e90130292002439c88d51116045c04c830b043e07bc060826b04da2f4c16e8f7107aa0aec1814099801203d408b83892026052439c88d3203e026401f811f1a9e0f544f38119183a30dc61980bf020230b208cd14f0dda046208fc00901ea045c04c803f2026040c095901b071247e4068801a8233047c08c822302f5026600481172026052439c88d51116076c7a580991a9e0f5430d86170d2617942f3914f1a450266004901301ea045c1c48103025607e480d8099021e03460b180d0807f013c01f403380660d7c4a9894082971c149a4412d8e56153407e90250a4a16bc096414585224d5a0a1c009082904c69f292e311aa1bf405f92b3014d02e610b832900df129c04682e300de02e208ac0090026076c9f28114806b154c04b82270e5205ec0c6810f0262022c1d88309006a06fc37c408b81164b1209fc04f14d904c61139395159904a60049013071204a4199812b8dfa4b8c05f918a82531ca40934125899e10bc202836a8247002414880f500e6154c00981f903de076c004901b09de0f546ab810680e7004c0ed829120264d5a01fc07307d200fa08fc119061a03e42df4119a3f2006a04cc09907c210c4159846a822f404c00981db022b) (ReplayFast.packedGroup 6 0xe1c6e38001000600349db8bc1153e00a40048016801b01bc00283010036371c00180010a5a0c840fb8205071a0e1c0d380f3001a1bbc0108029178200241cc801680530bb4023938900a1008608d80d08037371c00280198006006a00ac0c51869004e00c800500de371c000801500260c0419082050006080c07c879d206e187c0008fab040a0e3421483e30faa00840048bd6804b017c30f402197b20d4420a8bd6803300140378dc7000200540098558802f01043be401386020c8410281f7070e000c80d93e109e2004c07c9036802b00140378dc7002e335c2ae8301036e0c840fb838700020e340018059002a066c00c8453231e4f1c1a0828d006e26fa00dc16717ad005602c82ed00324e2400a4019836e365451080091ea1005e180806b064100567e782591bd9004e00a8012800b001401a4015866e04d4117940a801b29b400640138276098c02b900b0681001e37985f5000d003600d80f902f627d41a240078e5629b4139801a800b00140068005043a0054002806f03f6004c01191a327ca001c0a48009002e301c0108c08802f001403781fb000e004c01191a3002a005c9f2814917aa07ec01191a30012001c39c88d510ae0064177839106661df43458af317ee10044dd40198e72235442b8bfd1862367c1ea8087186d005e9f2814900121d3c00b8c0718121a2c053401797aa00247dc88d510ae1d0c01186fb002e2fd46cf93a509820f5431185e5118e0c5c578401780123ee446d877711aa215c5e38d9f07aa04845e94013802600cc03a4013802e302400c8009002e371c0098fab000a01bc00384f3180e0524010c74508f9006600b8dc71815005e5ea8dc700263eac00b800500de13cc0048709003a11f45e940179b8e004c7d5800500de001c0fd84f3002e349466f8b330e8a1a2c01240179f561c4c00b86230bca4aec00e8b0918c2328c3458020802f3eac1ea8c61194613043458044802b0014279806e8027371c002806f03f6468c0118bd680230dbc37c4005800a0054026807500321534008807d04a245e40414011802a006403a80fd0a9a01c400b801500ea006407e854d009a004c00883bd025a013a00bc015003201d4096854d002e01b40374019809a4e6c00a802900ea01340378019007a0f74290802304020a6c01793b706a100be9f28149001210545fe809100f6029a014c02f0052014c1734029802a00c4142806f19d2013400a8075005200ec9f2800907160524052403180de01340178023002a01d4014803b27ca00240188ce90292019c0f9820104b617cc0558681087615e45018a6d245500c69f292e311aa1bec05f402f809a005403a806f005200ec0048ce9005e0a14030839918260524209402f80de00bc018811b073100c6017804d002a01d4037802900764f9400492e311aa215c5e3839917fe01ec272402f809a005403a806f005200ec9f28ce900120524017811b014d00be004814902061df2014c06f00ea013400480150052004c10081f30536012c392806300ca0d440718149005e1a740184065a7ca00240328073003a1df43848afe80e72ffc5e587470efa0bcc98f406597de1d1c141406382f2068c132404ba7ca4b8c46a885700c602a4029804a80c71bec20a88ab17fa018c1c0402980de01d40268009002a33a40a4807327ca019497188d510ae2f1c0148a8700ee1a5c0258b3880ef029c3be811b020500a69f2810517aa4b8c46a88690d2e0e642f9811b0d0229e420d84c3005215ac03b8595012501ce2a98072810703f40594081857e2b3203bc993132216544cc404f815a005c0274071835a04f2027c0fd0a9a03dc027801b06e60a8a036c0110a9a50f4027825480c306b4142838b0e4a01842f984c500da12bc03890bb14da01dc37c80cd030101d66e390ec802b005401acdc7275100565e6804d0012371c0418015062201d423380350692023409782ab0daa00748768a7117a22f4c05a80b10e0e1a444f093d680eb020c00a806f010201345a48149001200748098a7108f62f4a00ac04d010a01bc03a8dc717a21c1c5ea8a710d2e43b400e80090efa00544b8408581061c940378ce3009a0524004801d17aa404c8998a7081070134037808303da0aac0048dc721da29c45e890af0e0e25c459680a681072f64026806f010a1c143a186bb00121bec809803d14e22f245e892e30b1e330c46a84bd11061abc13e8082810b2f64045806f0e860134004807517aa29c45e886970109022e02680090df600745ea901314e2028497140858df60212043c73911b61ddc0904085882a22ac06f4083831235ea03acdc700ea43b2040c7250eba4ef43ad87d5074e508c24785750b7501f650c835b15dd00f63948ce30e52466c8bc8cdd007a4e7a03dc3d51f2901d68bc8227040210f2039c09701aa0554a29406f800a2f3a02ec6971e2a4a8202dc22b076101460bb8fd0809b371c5eb4049825e2f6201fc693007d011600e8a64807f196438686a301b622f4364824d01e1002e37e8693001500d611382fb1fb20c441a4832f0da202c4a3f40338e3e2f5a016c74322f9009626082f30722278a010c4c1152e0dda005c7430d46002a002cdc70009007e2aa9058800b00145eb4015802213342a4805d002e0322002c0350012001400a800300fa00841af89e90d36007c0418a10803f))) (q (ReplayFast.packedGroup 5 0x1b34a2191f2802300bc004400f81fe003c2eb86cc801f001401786e30bb612ac0088019001e00ac367813920ae43441a480151461006636685d90e81003e96f81530d9a175c0078d5f0eb5003e01784ad0032175c2ec84ab03620234007833b27520b84069400f803206b401184ad010205840078b1a804700bc00c84ad004645e461781ad00660bf40188b1516762c94579808f083e1aa46bf40338bae12ac25683f903a215fa018c4ab095a30f461a85d7185e17642f586a9182a2fa403480310d1e19dc9cc88a716ae3d340218408806330d460a8c0b00f22fa2017c521005d002e0058a30805f00443ea402d802e2bda014c0051685009600281eb141a000c0894019803243b2010c0b10da9007ea2d8dba8037000c005c0050139001e0028bd5000e2b8c00b8b43069e24dc00d8bcf1dd62f243498017000a2d0c1a789371bc22f348a38bd90e221c0400e858f00162f1c29784c108e623bc787802d05e61a9c3b4400b9bc22f348a38bd9003e002c5e8401b95c6005c0028b43069e24dc6f08bcd069a28348a38bd90e221c047758bc90b1e006c5e886a308e61a5c34580a280372b8c8538017800a0ae2003c0051686000c5ea801d141a006c0978bcf00921bf401f86590e222f441c68a7103c20b3c00b86a117a617e4003401b97aa07040028003013a2f5c50681eb004214b42aa854f178e2f2437f87170036429c5e8401b80062834167869700362f34002809d17ae194c0128bd90e3200a434f90a925a22f4c2c387d5277a0e5c7b182c9093a16ec1d68039178900a60018a0d003a0172012c003141a194c3a786a3002d00860028003013a2f5c506905b17b21c4482c8bd10d46194c00bcbd90006283400280171172407c0d4875680370014001809d17ae28346f081ea802f1a5c95040138492097c6de40118d9a2d4c2f98011096636b48934011890e12dc05b86ce8003001400090e08013001401540078d2e2abc8144005800e002400280e900dd001e002800900de0c04001832103ee081400381aa8013002439480050e760004002830100de0c8410281f7001217c439480110842030c9d5401180121ca4037800506020c842f8838703ee016c0088024801b451c0004009800a0e3c002806f071a0c041908dc70026006c006802103ee081414d8bd700124f945e2801d14e21a7400b402186020c84001820301f203ca006c06f000a0c0419081f7040a004c00d829b071a0e1c6e38001000614b400685210042002402093b71782033a010c29b036a2fec0cd8a4f276e01545518d650c3e0f548489471132d0036009801b0a5a01bc0028301064207dc102829b071a) (q (ReplayFast.packedGroup 4 0x1bf42f3869b00062b8c3a688cd03ca200c08e8dc716860bdc215834f063a1384004400380022f3c538801d0006004c506400ba14e00160028bcf002a002a002c00500160044302807f001d004600d800b801a002c001802c80030044001800115c5003e0078ad680232834006c00700520d545eb8017046e1cec378800d0642415c0108498801b08dc8538005003e005c0068237000a49ac00c838702ea004200cc00d0671005e571834d0051005600280ca8027179c32780888023004c6ec82471efd003e5e78001801e005c0038025000200145b1873b0e82451c65e8eeb0dda14b45b68b5d1792275c10d861e801f001c000800f002e1cec3a091470dda1c74296861f17920f546cf885717b2275c5e6400f802e0d3c004c937197a2f1a000c0010a420044004857d0b520cb400780010012038429080110afa001436685d3096600549328024802b12641e34009a5f60022008c4cf149d0026290800f005e2c3499b85de8003009401780090002155c5eb40018002003c2ee4001800219ec00885930da9004600080110b620d22008c0110d9e00042d68348802347cc36640018d9a1b3c0088015095612cc8fb80010a4216bc2e9802f08824ea400c90c50a32146c0138621063e1be200cc643185e01a47c24001895600042e140159ebe) (ReplayFast.packedGroup 0 0x162f440038001001a08745064001800a00745388001179e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38313 : (runProg 6 (evenMask 217) (s38313,get4 s38313 0) p38313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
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
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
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
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 43] [57] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6479 := (m.poolC false [20, 43] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h23 h28 h32 h36 h46 h64 h74 h79 h94 h96 h100 h116 h119
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u3 := (R (R (R (R Z4421 u32 32) u36 36) u96 96) u100 100)
  have u67 := (R (R (R (R Z4422 u32 32) u36 36) u96 96) u100 100)
  have u5 := (R (R (R (R Z4423 u32 32) u36 36) u96 96) u100 100)
  have u69 := (R (R (R (R Z4424 u32 32) u36 36) u96 96) u100 100)
  have good : Claims4 f s38313 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3569,(R Z7835 u116 116),(R u1 Z5 1)⟩,⟨Z906,Z5097,Z906,Z906⟩,⟨(R (R Z1787 u3 3) u36 36),(R (R Z5618 u32 32) u96 96),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R u121 Z2551 121),(R Z6892 u74 74),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3759,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1054,(R (R Z5243 u32 32) u96 96),Z1054,Z1054⟩,⟨(R u7 Z1996 7),(R (R Z5686 u36 36) u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z7096 u74 74),(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R (R Z4739 u36 36) u100 100),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R u121 Z1265 121),(R (R Z5357 u36 36) u100 100),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2207,Z5826,Z2207,Z2207⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7364,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R (R Z700 u74 74) u110 110),Z4899,(R (R Z700 u74 74) u110 110),(R (R Z700 u74 74) u110 110)⟩,⟨Z1485,(R (R Z5510 u32 32) u96 96),Z1485,Z1485⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6695 u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3355,Z7606,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3612,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z947,(R (R Z5125 u32 32) u96 96),Z947,Z947⟩,⟨(R Z1893 u5 5),(R (R Z5637 u32 32) u96 96),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R Z6930 u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z343 7),Z3800,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1088,Z5265,Z1088,Z1088⟩,⟨(R Z2053 u36 36),(R (R Z5702 u36 36) u100 100),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2827,(R Z7152 u74 74),Z2827,Z2827⟩⟩,⟨⟨Z557,(R (R Z4801 u36 36) u100 100),Z557,Z557⟩,⟨(R (R (R Z1338 u74 74) u92 92) u122 122),Z5381,(R (R (R Z1338 u74 74) u92 92) u122 122),(R (R (R Z1338 u74 74) u92 92) u122 122)⟩,⟨Z2236,Z5862,Z2236,Z2236⟩,⟨(R u121 Z3055 121),Z7405,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z773,Z4945,Z773,Z773⟩,⟨(R (R Z1578 u23 23) u32 32),(R (R Z5527 u36 36) u100 100),(R (R Z1578 u23 23) u32 32),(R (R Z1578 u23 23) u32 32)⟩,⟨Z2425,Z6755,Z2425,Z2425⟩,⟨Z3415,(R Z7665 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,Z3670,Z141,Z141⟩,⟨(R u28 Z975 28),Z5159,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1921 u69 69),(R (R Z5654 u36 36) u100 100),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R Z2661 u116 116) u119 119),Z7003,(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩⟩,⟨⟨(R u1 Z398 1),Z3830,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),Z5299,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z5741,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2885,Z7196,Z2885,Z2885⟩⟩,⟨⟨(R Z597 u92 92),(R (R Z4831 u32 32) u96 96),(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1388 u92 92),Z5429,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2261,(R Z6151 u74 74),Z2261,Z2261⟩,⟨(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),Z7464,(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3123 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4990 u32 32) u96 96),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1680,Z5583,Z1680,Z1680⟩,⟨(R Z2452 u79 79),Z6814,(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3456,Z7715,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z267,Z3718,Z267,Z267⟩,⟨Z997,(R (R Z5210 u36 36) u100 100),Z997,Z997⟩,⟨Z1957,(R (R Z5670 u36 36) u100 100),Z1957,Z1957⟩,⟨(R Z2689 u36 36),(R Z7047 u74 74),(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨Z462,Z3868,Z462,Z462⟩,⟨Z1215,Z5338,Z1215,Z1215⟩,⟨Z2145,Z5782,Z2145,Z2145⟩,⟨(R u57 Z2943 57),Z7279,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R Z4848 u36 36) u100 100),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R (R u28 Z1415 28) u32 32),(R (R Z5446 u36 36) u100 100),(R (R u28 Z1415 28) u32 32),(R (R u28 Z1415 28) u32 32)⟩,⟨(R Z2293 u100 100),Z6435,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),Z7535,(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z877,Z5046,Z877,Z877⟩,⟨Z1743,(R (R Z5602 u32 32) u96 96),Z1743,Z1743⟩,⟨(R Z2505 u128 128),Z6869,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3506,(R Z7785 u116 116),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3583,(R (R Z7842 u116 116) u119 119),(R u1 Z16 1)⟩,⟨Z913,Z5111,Z913,Z913⟩,⟨(R Z1791 u3 3),(R (R Z5622 u32 32) u96 96),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2563,(R Z6896 u74 74),Z2563,Z2563⟩⟩,⟨⟨(R u71 Z322 71),Z3775,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1070 u69 69),(R (R Z5247 u36 36) u100 100),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u71 Z2010 71),(R (R Z5690 u36 36) u100 100),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z7114 u74 74),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4759,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u121 Z1274 121),(R (R Z5361 u36 36) u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2219,Z5834,Z2219,Z2219⟩,⟨(R u57 Z3021 57),(R Z7375 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4908 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R (R Z5515 u32 32) u96 96),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2402,Z6720,Z2402,Z2402⟩,⟨Z3373,Z7619,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,(R (R Z5132 u36 36) u100 100),Z958,Z958⟩,⟨Z1898,(R (R Z5641 u32 32) u96 96),Z1898,Z1898⟩,⟨Z2618,Z6942,Z2618,Z2618⟩⟩,⟨⟨(R u71 Z363 71),Z3806,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1101 u30 30),Z5272,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2059,(R (R Z5706 u36 36) u100 100),Z2059,Z2059⟩,⟨Z2836,(R Z7160 u74 74),Z2836,Z2836⟩⟩,⟨⟨(R u28 Z562 28),Z4811,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R u28 Z1347 28),Z5402,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2240,Z5868,Z2240,Z2240⟩,⟨(R u121 Z3059 121),(R Z7421 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z783 u32 32),(R (R Z4967 u36 36) u100 100),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1594,(R (R Z5531 u36 36) u100 100),Z1594,Z1594⟩,⟨Z2429,Z6775,Z2429,Z2429⟩,⟨Z3424,Z7675,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u36 36),Z3682,(R (R Z165 u3 3) u36 36),(R (R Z165 u3 3) u36 36)⟩,⟨(R u28 Z979 28),Z5181,(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z1925,(R (R Z5658 u36 36) u100 100),Z1925,Z1925⟩,⟨(R Z2665 u119 119),Z7010,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u65 Z428 65),Z3837,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1169 71),Z5305,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),Z5748,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z2900 u64 64),Z7232,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z605,(R (R Z4835 u32 32) u96 96),Z605,Z605⟩,⟨(R Z1392 u92 92),(R (R Z5434 u32 32) u96 96),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2272,Z6277,Z2272,Z2272⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7476,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4995 u36 36) u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1695 65),(R (R (R (R Z5589 u32 32) u36 36) u96 96) u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2461,(R Z6827 u116 116),Z2461,Z2461⟩,⟨Z3471,(R Z7721 u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z271 u5 5),Z3735,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R Z1017 u92 92),(R (R Z5222 u32 32) u96 96),(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5674 u36 36) u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2719,(R Z7062 u74 74),Z2719,Z2719⟩⟩,⟨⟨Z499,Z3876,Z499,Z499⟩,⟨Z1227,(R (R Z5343 u32 32) u96 96),Z1227,Z1227⟩,⟨(R Z2161 u46 46),Z5796,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2947 57),Z7298,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z652,Z4868,Z652,Z652⟩,⟨Z1447,(R (R Z5451 u36 36) u100 100),Z1447,Z1447⟩,⟨Z2310,Z6479,Z2310,Z2310⟩,⟨Z3319,Z7554,Z3319,Z3319⟩⟩,⟨⟨Z885,(R (R Z5060 u32 32) u96 96),Z885,Z885⟩,⟨Z1756,(R (R Z5606 u32 32) u96 96),Z1756,Z1756⟩,⟨(R u57 Z2512 57),(R Z6873 u119 119),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3522,Z7791,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R (R Z5117 u32 32) u96 96),Z926,Z926⟩,⟨(R (R Z1813 u67 67) u100 100),(R (R Z5627 u32 32) u96 96),(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,⟨Z2576,(R (R Z6900 u74 74) u119 119),Z2576,Z2576⟩⟩,⟨⟨(R u7 Z335 7),Z3782,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1075 u69 69),(R (R Z5254 u36 36) u100 100),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u71 Z2021 71),(R (R Z5694 u36 36) u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 Z2781 62),(R Z7137 u74 74),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u28 Z549 28),(R (R Z4772 u36 36) u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u121 Z1280 121),Z5369,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,Z5842,Z2224,Z2224⟩,⟨(R u57 Z3031 57),Z7384,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4928,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z5519 u32 32) u96 96),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2411,(R Z6733 u74 74),Z2411,Z2411⟩,⟨Z3382,(R Z7628 u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3645,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z967 u67 67),(R (R Z5136 u36 36) u100 100),(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1903,(R (R Z5646 u32 32) u96 96),Z1903,Z1903⟩,⟨Z2623,Z6967,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z367 71),Z3822,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u94 Z1107 94),Z5276,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨Z2072,Z5713,Z2072,Z2072⟩,⟨(R Z2847 u23 23),(R (R Z7168 u74 74) u116 116),(R Z2847 u23 23),(R Z2847 u23 23)⟩⟩,⟨⟨(R u28 Z566 28),Z4816,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1367,Z5409,Z1367,Z1367⟩,⟨Z2245,Z6005,Z2245,Z2245⟩,⟨Z3079,Z7438,Z3079,Z3079⟩⟩,⟨⟨Z802,(R (R Z4980 u32 32) u96 96),Z802,Z802⟩,⟨(R (R Z1603 u79 79) u96 96),Z5560,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2435,Z6787,Z2435,Z2435⟩,⟨Z3430,(R Z7683 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨Z184,Z3694,Z184,Z184⟩,⟨Z983,Z5197,Z983,Z983⟩,⟨Z1937,(R (R Z5662 u36 36) u100 100),Z1937,Z1937⟩,⟨Z2671,Z7024,Z2671,Z2671⟩⟩,⟨⟨Z441,Z3854,Z441,Z441⟩,⟨Z1198,Z5310,Z1198,Z1198⟩,⟨(R u121 Z2117 121),Z5759,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z2927 u116 116) u118 118) u119 119),Z7259,(R (R (R Z2927 u116 116) u118 118) u119 119),(R (R (R Z2927 u116 116) u118 118) u119 119)⟩⟩,⟨⟨(R Z620 u5 5),(R (R Z4839 u36 36) u100 100),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u28 Z1398 28),(R (R Z5438 u32 32) u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2280,Z6327,Z2280,Z2280⟩,⟨Z3228,(R Z7484 u116 116),Z3228,Z3228⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5000 u36 36) u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1703 65),(R (R (R (R Z5593 u32 32) u36 36) u96 96) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6848,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3489,(R (R Z7732 u116 116) u119 119),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z291,Z3741,Z291,Z291⟩,⟨(R (R Z1022 u92 92) u116 116),(R (R (R (R Z5235 u32 32) u36 36) u96 96) u100 100),(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R u7 Z1981 7),(R (R Z5678 u36 36) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2729,(R Z7076 u74 74),Z2729,Z2729⟩⟩,⟨⟨(R Z515 u3 3),Z3880,(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R Z1233 u96 96),(R (R Z5347 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R (R Z2185 u74 74) u110 110) u122 122),Z5806,(R (R (R Z2185 u74 74) u110 110) u122 122),(R (R (R Z2185 u74 74) u110 110) u122 122)⟩,⟨(R u121 Z2957 121),Z7316,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z663,Z4876,Z663,Z663⟩,⟨(R Z1469 u30 30),Z5462,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2320 u46 46),Z6585,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3325,(R Z7563 u119 119),Z3325,Z3325⟩⟩,⟨⟨Z892,Z5067,Z892,Z892⟩,⟨(R Z1760 u100 100),(R (R Z5610 u32 32) u96 96),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2535 121),(R (R Z6883 u116 116) u119 119),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3534,(R (R Z7796 u116 116) u119 119),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3608,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z941 u3 3),(R (R Z5121 u32 32) u96 96),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R Z1817 u67 67),(R (R Z5632 u32 32) u96 96),(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2585,Z6923,Z2585,Z2585⟩⟩,⟨⟨(R u7 Z339 7),Z3789,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1080,Z5258,Z1080,Z1080⟩,⟨Z2033,(R (R Z5698 u36 36) u100 100),Z2033,Z2033⟩,⟨(R u62 Z2789 62),(R (R Z7143 u74 74) u116 116),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z553,Z4789,Z553,Z553⟩,⟨Z1296,Z5374,Z1296,Z1296⟩,⟨Z2232,Z5856,Z2232,Z2232⟩,⟨(R u121 Z3045 121),(R Z7390 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z759,Z4936,Z759,Z759⟩,⟨Z1569,(R (R Z5523 u36 36) u100 100),Z1569,Z1569⟩,⟨Z2417,(R Z6742 u74 74),Z2417,Z2417⟩,⟨Z3388,Z7654,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3661,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z971,Z5148,Z971,Z971⟩,⟨Z1911,(R (R Z5650 u32 32) u96 96),Z1911,Z1911⟩,⟨Z2637,Z6986,Z2637,Z2637⟩⟩,⟨⟨Z386,Z3826,Z386,Z386⟩,⟨Z1114,Z5290,Z1114,Z1114⟩,⟨(R Z2079 u100 100),Z5722,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R Z2851 u23 23),Z7182,(R Z2851 u23 23),(R Z2851 u23 23)⟩⟩,⟨⟨Z590,(R (R Z4827 u32 32) u96 96),Z590,Z590⟩,⟨Z1384,Z5416,Z1384,Z1384⟩,⟨Z2252,Z6047,Z2252,Z2252⟩,⟨(R Z3092 u64 64),Z7457,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R Z4986 u32 32) u96 96),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u1 Z1663 1),Z5573,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2444,Z6806,Z2444,Z2444⟩,⟨Z3446,Z7706,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z3710,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨(R u28 Z987 28),Z5204,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z1949 u46 46),(R (R Z5666 u36 36) u100 100),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2679,(R Z7032 u116 116),Z2679,Z2679⟩⟩,⟨⟨Z456,Z3861,Z456,Z456⟩,⟨(R (R Z1207 u23 23) u32 32),Z5325,(R (R Z1207 u23 23) u32 32),(R (R Z1207 u23 23) u32 32)⟩,⟨(R u121 Z2125 121),Z5775,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2939 57),(R Z7264 u119 119),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z625 u5 5),(R (R Z4844 u36 36) u100 100),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u28 Z1408 28),(R (R Z5442 u32 32) u96 96),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R Z2289 u100 100),Z6387,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R Z3234 u64 64),Z7508,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z859,Z5032,Z859,Z859⟩,⟨Z1720,(R (R (R (R Z5597 u32 32) u36 36) u96 96) u100 100),Z1720,Z1720⟩,⟨Z2498,(R Z6854 u116 116),Z2498,Z2498⟩,⟨Z3500,Z7776,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z296 u69 69),Z3754,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1046 u5 5) u23 23),(R (R Z5239 u32 32) u96 96),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨(R u7 Z1990 7),(R (R Z5682 u36 36) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2741,(R Z7089 u74 74),Z2741,Z2741⟩⟩,⟨⟨Z522,Z3885,Z522,Z522⟩,⟨(R u57 Z1242 57),(R (R Z5351 u32 32) u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,Z5816,Z2189,Z2189⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7339,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4888,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u94 Z1475 94),Z5496,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2336,Z6639,Z2336,Z2336⟩,⟨Z3337,Z7584,Z3337,Z3337⟩⟩,⟨⟨Z902,(R (R Z5089 u32 32) u96 96),Z902,Z902⟩,⟨(R Z1764 u100 100),(R (R Z5614 u32 32) u96 96),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u121 Z2544 121),(R Z6887 u74 74),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3548,(R (R Z7817 u116 116) u119 119),Z3548,Z3548⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3570,(R Z7836 u119 119),(R u1 Z6 1)⟩,⟨Z909,Z5098,Z909,Z909⟩,⟨(R (R Z1788 u3 3) u36 36),(R (R Z5619 u32 32) u96 96),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨Z2556,(R Z6893 u74 74),Z2556,Z2556⟩⟩,⟨⟨(R u7 Z315 7),Z3760,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1056,(R (R Z5244 u32 32) u96 96),Z1056,Z1056⟩,⟨(R u7 Z1997 7),(R (R Z5687 u36 36) u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),(R Z7101 u74 74),(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z4749,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨(R u121 Z1268 121),(R (R Z5358 u36 36) u100 100),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2210,Z5827,Z2210,Z2210⟩,⟨Z3018,Z7366,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z707 7),Z4901,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1487,(R (R Z5511 u32 32) u96 96),Z1487,Z1487⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6699 u119 119),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3357,(R Z7610 u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3613,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z948,(R (R Z5126 u32 32) u96 96),Z948,Z948⟩,⟨(R Z1894 u5 5),(R (R Z5638 u32 32) u96 96),(R Z1894 u5 5),(R Z1894 u5 5)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6933,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z344 7),Z3801,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1092,Z5266,Z1092,Z1092⟩,⟨Z2054,(R (R Z5703 u36 36) u100 100),Z2054,Z2054⟩,⟨Z2830,(R Z7154 u74 74),Z2830,Z2830⟩⟩,⟨⟨(R u28 Z558 28),Z4807,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1341,Z5393,Z1341,Z1341⟩,⟨Z2237,Z5863,Z2237,Z2237⟩,⟨(R u121 Z3056 121),Z7407,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z779 u32 32),Z4950,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R Z1579 u23 23),(R (R Z5528 u36 36) u100 100),(R Z1579 u23 23),(R Z1579 u23 23)⟩,⟨Z2426,Z6758,Z2426,Z2426⟩,⟨Z3417,Z7667,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R Z162 u3 3),Z3672,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨Z976,Z5163,Z976,Z976⟩,⟨(R Z1922 u69 69),(R (R Z5655 u36 36) u100 100),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2662 u116 116) u119 119),Z7005,(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩⟩,⟨⟨(R u1 Z405 1),Z3831,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u71 Z1161 71),Z5300,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z5742,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2888,Z7209,Z2888,Z2888⟩⟩,⟨⟨(R (R Z598 u74 74) u92 92),(R (R Z4832 u32 32) u96 96),(R (R Z598 u74 74) u92 92),(R (R Z598 u74 74) u92 92)⟩,⟨(R Z1389 u92 92),(R (R (R (R Z5431 u32 32) u36 36) u96 96) u100 100),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2266 u36 36),(R Z6155 u74 74),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7468,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4991 u36 36) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),Z5586,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2453 u79 79),(R Z6816 u116 116),(R Z2453 u79 79),(R Z2453 u79 79)⟩,⟨Z3458,Z7718,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z268 u5 5),Z3722,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z999,Z5211,Z999,Z999⟩,⟨Z1963,(R (R Z5671 u36 36) u100 100),Z1963,Z1963⟩,⟨(R Z2690 u36 36),(R Z7049 u74 74),(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨Z464,Z3873,Z464,Z464⟩,⟨Z1220,(R (R (R (R Z5340 u32 32) u36 36) u96 96) u100 100),Z1220,Z1220⟩,⟨Z2151,Z5790,Z2151,Z2151⟩,⟨(R u57 Z2944 57),Z7287,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4857,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u28 Z1418 28),(R (R Z5447 u36 36) u100 100),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R Z2294 u100 100),Z6457,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨(R (R Z3263 u119 119) u125 125),Z7540,(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨Z879,Z5049,Z879,Z879⟩,⟨Z1744,(R (R Z5603 u32 32) u96 96),Z1744,Z1744⟩,⟨(R (R Z2506 u110 110) u128 128),Z6870,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3517,(R Z7786 u119 119),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3585,(R Z7849 u116 116),(R u1 Z17 1)⟩,⟨Z914,Z5114,Z914,Z914⟩,⟨Z1803,(R (R Z5623 u32 32) u96 96),Z1803,Z1803⟩,⟨Z2566,(R Z6897 u74 74),Z2566,Z2566⟩⟩,⟨⟨(R u71 Z332 71),Z3776,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1072 u69 69),(R (R Z5248 u36 36) u100 100),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2012 71),(R (R Z5691 u36 36) u100 100),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 Z2774 62),(R Z7122 u74 74),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z546,Z4761,Z546,Z546⟩,⟨(R u121 Z1276 121),Z5363,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2220,Z5836,Z2220,Z2220⟩,⟨(R u57 Z3022 57),Z7377,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4909 u36 36) u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z5516 u32 32) u96 96),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2403,Z6725,Z2403,Z2403⟩,⟨Z3375,Z7620,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,(R (R Z5133 u36 36) u100 100),Z961,Z961⟩,⟨Z1899,(R (R Z5642 u32 32) u96 96),Z1899,Z1899⟩,⟨Z2619,Z6953,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z364 71),Z3818,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1102 u30 30),Z5273,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2064,(R (R Z5707 u36 36) u100 100),Z2064,Z2064⟩,⟨Z2837,(R (R Z7162 u74 74) u119 119),Z2837,Z2837⟩⟩,⟨⟨(R u28 Z563 28),Z4812,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1349 28),Z5404,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2241,Z5869,Z2241,Z2241⟩,⟨(R u121 Z3060 121),Z7425,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z795,Z4969,Z795,Z795⟩,⟨Z1597,Z5541,Z1597,Z1597⟩,⟨Z2430,Z6780,Z2430,Z2430⟩,⟨Z3425,(R Z7676 u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u36 36),Z3689,(R (R Z166 u3 3) u36 36),(R (R Z166 u3 3) u36 36)⟩,⟨Z980,Z5185,Z980,Z980⟩,⟨Z1928,(R (R Z5659 u36 36) u100 100),Z1928,Z1928⟩,⟨Z2667,Z7016,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z430 65),Z3839,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1172 71),Z5307,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2100 57),Z5749,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z2904 u64 64),Z7234,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨Z609,(R (R Z4836 u32 32) u96 96),Z609,Z609⟩,⟨Z1393,(R (R Z5435 u32 32) u96 96),Z1393,Z1393⟩,⟨Z2274,Z6279,Z2274,Z2274⟩,⟨(R u62 Z3181 62),(R Z7477 u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4996 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1698 65),(R (R (R (R Z5590 u32 32) u36 36) u96 96) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2463,Z6833,Z2463,Z2463⟩,⟨Z3472,(R Z7722 u119 119),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z272 u5 5),Z3737,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5227,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5675 u36 36) u100 100),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2722,(R Z7064 u74 74),Z2722,Z2722⟩⟩,⟨⟨Z500,Z3877,Z500,Z500⟩,⟨(R Z1229 u96 96),(R (R Z5344 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2162 u46 46),Z5799,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z2948 57),Z7301,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z653,Z4869,Z653,Z653⟩,⟨Z1459,(R (R Z5452 u36 36) u100 100),Z1459,Z1459⟩,⟨(R Z2316 u46 46),Z6577,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3321,(R Z7555 u116 116),Z3321,Z3321⟩⟩,⟨⟨Z887,(R (R Z5061 u36 36) u100 100),Z887,Z887⟩,⟨Z1757,(R (R Z5607 u32 32) u96 96),Z1757,Z1757⟩,⟨(R u57 Z2518 57),Z6878,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3524,(R Z7792 u116 116),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z932,(R (R Z5118 u32 32) u96 96),Z932,Z932⟩,⟨(R (R Z1814 u67 67) u100 100),(R (R Z5628 u32 32) u96 96),(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,⟨Z2581,Z6911,Z2581,Z2581⟩⟩,⟨⟨(R u7 Z336 7),Z3784,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1076,(R (R Z5255 u36 36) u100 100),Z1076,Z1076⟩,⟨(R Z2024 u119 119),(R (R Z5695 u36 36) u100 100),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u62 Z2783 62),(R Z7139 u74 74),(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z550,Z4782,Z550,Z550⟩,⟨Z1282,Z5370,Z1282,Z1282⟩,⟨Z2226,Z5846,Z2226,Z2226⟩,⟨(R u57 Z3032 57),(R Z7386 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4929,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u94 Z1547 94) u96 96),(R (R Z5520 u32 32) u96 96),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨Z2412,(R Z6735 u74 74),Z2412,Z2412⟩,⟨Z3384,(R (R Z7632 u116 116) u119 119),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3647,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z968 u67 67),(R (R Z5137 u36 36) u100 100),(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1905,(R (R Z5647 u32 32) u96 96),Z1905,Z1905⟩,⟨Z2632,(R Z6969 u116 116),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z368 71),Z3823,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1108,Z5281,Z1108,Z1108⟩,⟨Z2076,Z5714,Z2076,Z2076⟩,⟨(R Z2848 u23 23),(R (R Z7169 u74 74) u119 119),(R Z2848 u23 23),(R Z2848 u23 23)⟩⟩,⟨⟨Z577,Z4822,Z577,Z577⟩,⟨Z1378,Z5410,Z1378,Z1378⟩,⟨Z2246,Z6007,Z2246,Z2246⟩,⟨(R u28 Z3080 28),Z7440,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R (R Z4981 u32 32) u96 96),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5562,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2438,Z6789,Z2438,Z2438⟩,⟨Z3441,(R Z7684 u119 119),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3696,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u28 Z984 28),Z5198,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1943,(R (R Z5663 u36 36) u100 100),Z1943,Z1943⟩,⟨Z2673,(R Z7025 u116 116),Z2673,Z2673⟩⟩,⟨⟨Z447,Z3858,Z447,Z447⟩,⟨(R (R Z1203 u23 23) u32 32),Z5311,(R (R Z1203 u23 23) u32 32),(R (R Z1203 u23 23) u32 32)⟩,⟨(R u121 Z2119 121),Z5768,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z2928 u118 118) u119 119) u128 128),Z7261,(R (R (R Z2928 u118 118) u119 119) u128 128),(R (R (R Z2928 u118 118) u119 119) u128 128)⟩⟩,⟨⟨(R Z621 u5 5),(R (R Z4840 u36 36) u100 100),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u28 Z1402 28),(R (R Z5439 u32 32) u96 96),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2281,Z6331,Z2281,Z2281⟩,⟨Z3231,(R Z7485 u119 119),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z853 65),Z5013,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1704 65),(R (R (R (R Z5594 u32 32) u36 36) u96 96) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2485,Z6850,Z2485,Z2485⟩,⟨Z3491,Z7770,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z292,Z3750,Z292,Z292⟩,⟨Z1023,(R (R Z5236 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u7 Z1984 7),(R (R Z5679 u36 36) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2735,(R Z7078 u74 74),Z2735,Z2735⟩⟩,⟨⟨(R Z517 u3 3),Z3881,(R Z517 u3 3),(R Z517 u3 3)⟩,⟨(R Z1234 u96 96),(R (R Z5348 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R (R Z2186 u74 74) u122 122),Z5809,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u121 Z2961 121),Z7326,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4879,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1470 u30 30),Z5463,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2321,Z6587,Z2321,Z2321⟩,⟨Z3326,Z7572,Z3326,Z3326⟩⟩,⟨⟨Z894,Z5069,Z894,Z894⟩,⟨(R Z1761 u100 100),(R (R Z5611 u32 32) u96 96),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2538 121),(R Z6884 u74 74),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3545,(R Z7801 u116 116),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3609,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R (R Z942 u3 3) u23 23),(R (R Z5122 u32 32) u96 96),(R (R Z942 u3 3) u23 23),(R (R Z942 u3 3) u23 23)⟩,⟨Z1871,(R (R Z5633 u32 32) u96 96),Z1871,Z1871⟩,⟨Z2586,Z6926,Z2586,Z2586⟩⟩,⟨⟨(R u7 Z340 7),Z3793,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1082,Z5262,Z1082,Z1082⟩,⟨Z2038,(R (R Z5699 u36 36) u100 100),Z2038,Z2038⟩,⟨(R u62 Z2790 62),(R (R Z7144 u74 74) u119 119),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u28 Z554 28),Z4791,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1302 28),Z5376,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2233,Z5857,Z2233,Z2233⟩,⟨(R u121 Z3046 121),Z7392,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z762,(R (R Z4939 u32 32) u96 96),Z762,Z762⟩,⟨(R (R Z1574 u23 23) u32 32),(R (R Z5524 u36 36) u100 100),(R (R Z1574 u23 23) u32 32),(R (R Z1574 u23 23) u32 32)⟩,⟨Z2418,(R Z6744 u74 74),Z2418,Z2418⟩,⟨Z3390,Z7656,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3663,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z972 28),Z5150,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1914,(R (R Z5651 u32 32) u96 96),Z1914,Z1914⟩,⟨Z2655,Z6988,Z2655,Z2655⟩⟩,⟨⟨Z387,Z3827,Z387,Z387⟩,⟨(R u94 Z1116 94),Z5292,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R Z2081 u100 100),Z5738,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2878,Z7184,Z2878,Z2878⟩⟩,⟨⟨(R (R Z593 u74 74) u92 92),(R (R Z4828 u32 32) u96 96),(R (R Z593 u74 74) u92 92),(R (R Z593 u74 74) u92 92)⟩,⟨Z1385,Z5417,Z1385,Z1385⟩,⟨Z2254,Z6067,Z2254,Z2254⟩,⟨(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),Z7458,(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128),(R (R (R (R Z3119 u92 92) u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R Z4987 u32 32) u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u1 Z1666 1),Z5574,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2449 u79 79),Z6807,(R Z2449 u79 79),(R Z2449 u79 79)⟩,⟨Z3447,Z7708,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z3713,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨(R u28 Z988 28),Z5205,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R Z1950 u46 46),(R (R Z5667 u36 36) u100 100),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2681,(R Z7033 u119 119),Z2681,Z2681⟩⟩,⟨⟨Z458,Z3862,Z458,Z458⟩,⟨(R Z1208 u32 32),(R (R Z5327 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨(R u121 Z2126 121),Z5776,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2940 57),Z7266,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z632,(R (R Z4845 u36 36) u100 100),Z632,Z632⟩,⟨(R u28 Z1409 28),(R (R Z5443 u36 36) u100 100),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R Z2290 u100 100),Z6405,(R Z2290 u100 100),(R Z2290 u100 100)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z7516,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z864,Z5036,Z864,Z864⟩,⟨Z1729,(R (R Z5598 u32 32) u96 96),Z1729,Z1729⟩,⟨(R (R Z2501 u110 110) u128 128),Z6857,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3501,Z7782,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R Z297 u69 69),Z3755,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1047 u5 5) u23 23),(R (R Z5240 u32 32) u96 96),(R (R Z1047 u5 5) u23 23),(R (R Z1047 u5 5) u23 23)⟩,⟨(R u7 Z1992 7),(R (R Z5683 u36 36) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2743,(R Z7090 u74 74),Z2743,Z2743⟩⟩,⟨⟨Z523,Z3886,Z523,Z523⟩,⟨(R u57 Z1244 57),(R (R Z5352 u36 36) u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2194,Z5817,Z2194,Z2194⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7347,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z680,Z4892,Z680,Z680⟩,⟨(R u94 Z1476 94),Z5500,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2339,Z6653,Z2339,Z2339⟩,⟨Z3351,(R Z7586 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z903,(R (R Z5090 u36 36) u100 100),Z903,Z903⟩,⟨Z1765,(R (R Z5615 u32 32) u96 96),Z1765,Z1765⟩,⟨(R u121 Z2547 121),(R Z6888 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3550,(R Z7821 u116 116),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3574,Z7837,(R u1 Z7 1)⟩,⟨Z910,Z5100,Z910,Z910⟩,⟨(R (R Z1789 u3 3) u36 36),(R (R Z5620 u32 32) u96 96),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨Z2560,(R Z6894 u74 74),Z2560,Z2560⟩⟩,⟨⟨(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),Z3762,(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23),(R (R u7 (R (R Z317 u3 3) u5 5) 7) u23 23)⟩,⟨Z1064,(R (R Z5245 u32 32) u96 96),Z1064,Z1064⟩,⟨Z1998,(R (R Z5688 u36 36) u100 100),Z1998,Z1998⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R Z7105 u74 74) u116 116),(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩⟩,⟨⟨(R Z543 u67 67),(R (R Z4755 u32 32) u96 96),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u121 Z1270 121),(R (R Z5359 u36 36) u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2212,Z5831,Z2212,Z2212⟩,⟨(R u57 Z3019 57),Z7367,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z710 7),Z4903,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1499 u125 125),(R (R Z5513 u32 32) u96 96),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2347 u125 125),(R Z6713 u74 74),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3359,Z7612,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3620,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z950,(R (R Z5127 u36 36) u100 100),Z950,Z950⟩,⟨(R Z1895 u5 5),(R (R Z5639 u32 32) u96 96),(R Z1895 u5 5),(R Z1895 u5 5)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6937,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 Z361 71),Z3803,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1098 u30 30),Z5267,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2055 u36 36),(R (R Z5704 u36 36) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2831,(R Z7158 u74 74),Z2831,Z2831⟩⟩,⟨⟨(R u28 Z560 28),Z4808,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1343 28),Z5395,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2238,Z5864,Z2238,Z2238⟩,⟨(R u121 Z3057 121),Z7412,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z780,(R (R Z4953 u32 32) u96 96),Z780,Z780⟩,⟨Z1590,(R (R Z5529 u36 36) u100 100),Z1590,Z1590⟩,⟨Z2427,Z6760,Z2427,Z2427⟩,⟨Z3418,Z7673,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z3675,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨Z977,Z5172,Z977,Z977⟩,⟨(R Z1923 u69 69),(R (R Z5656 u36 36) u100 100),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2663 u116 116),Z7006,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u65 Z424 65),Z3833,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1163 71),Z5301,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2091 57),Z5745,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2897,Z7211,Z2897,Z2897⟩⟩,⟨⟨Z599,(R (R Z4833 u32 32) u96 96),Z599,Z599⟩,⟨(R Z1390 u92 92),(R (R Z5432 u32 32) u96 96),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2269,Z6269,Z2269,Z2269⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7474,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4992 u36 36) u100 100),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5587 u32 32) u36 36) u96 96) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2454,(R Z6817 u119 119),Z2454,Z2454⟩,⟨Z3469,Z7719,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R Z269 u5 5),Z3729,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1002,Z5216,Z1002,Z1002⟩,⟨(R (R Z1971 u110 110) u118 118),(R (R Z5672 u36 36) u100 100),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨(R Z2691 u36 36),(R Z7055 u74 74),(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨Z465,Z3874,Z465,Z465⟩,⟨Z1221,(R (R Z5341 u32 32) u96 96),Z1221,Z1221⟩,⟨(R Z2157 u46 46),Z5793,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 Z2945 57),(R Z7288 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z650 u69 69),Z4860,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R u28 Z1419 28) u32 32),(R (R Z5448 u36 36) u100 100),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨Z2295,Z6469,Z2295,Z2295⟩,⟨Z3317,Z7552,Z3317,Z3317⟩⟩,⟨⟨Z882,Z5050,Z882,Z882⟩,⟨Z1746,(R (R Z5604 u32 32) u96 96),Z1746,Z1746⟩,⟨Z2507,Z6871,Z2507,Z2507⟩,⟨Z3519,Z7788,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3589,(R Z7850 u119 119),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z915,(R (R (R (R Z5115 u32 32) u36 36) u96 96) u100 100),Z915,Z915⟩,⟨Z1805,(R (R Z5624 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2567,(R Z6898 u74 74),Z2567,Z2567⟩⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),Z3778,(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79)⟩,⟨(R Z1073 u69 69),(R (R Z5252 u36 36) u100 100),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2016 71),(R (R Z5692 u36 36) u100 100),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u62 Z2777 62),(R Z7124 u74 74),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z547,Z4766,Z547,Z547⟩,⟨(R u121 Z1277 121),Z5367,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2222,Z5837,Z2222,Z2222⟩,⟨(R u57 Z3029 57),Z7379,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4917,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 (R u94 Z1544 94) 126),(R (R Z5517 u32 32) u96 96),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2404,(R Z6729 u116 116),Z2404,Z2404⟩,⟨Z3376,(R Z7621 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3642,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z964 u67 67),(R (R Z5134 u36 36) u100 100),(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1900,(R (R Z5643 u32 32) u96 96),Z1900,Z1900⟩,⟨Z2620,Z6960,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z365 71),Z3820,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1103,Z5274,Z1103,Z1103⟩,⟨Z2070,Z5711,Z2070,Z2070⟩,⟨Z2839,(R Z7163 u74 74),Z2839,Z2839⟩⟩,⟨⟨Z564,(R (R Z4813 u32 32) u96 96),Z564,Z564⟩,⟨(R u28 Z1350 28),Z5406,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2242,Z5871,Z2242,Z2242⟩,⟨Z3069,Z7428,Z3069,Z3069⟩⟩,⟨⟨Z797,Z4978,Z797,Z797⟩,⟨(R (R Z1600 u79 79) u96 96),Z5545,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2432,Z6782,Z2432,Z2432⟩,⟨Z3427,(R Z7677 u119 119),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z179,Z3690,Z179,Z179⟩,⟨(R u28 Z981 28),Z5190,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1931,(R (R Z5660 u36 36) u100 100),Z1931,Z1931⟩,⟨Z2668,Z7022,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z431 65),Z3840,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1182,Z5308,Z1182,Z1182⟩,⟨(R u121 Z2112 121),Z5752,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),Z7242,(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128),(R (R (R (R Z2925 u116 116) u118 118) u119 119) u128 128)⟩⟩,⟨⟨Z611,(R (R Z4837 u32 32) u96 96),Z611,Z611⟩,⟨(R u28 Z1396 28),(R (R Z5436 u32 32) u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2275,Z6313,Z2275,Z2275⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z7478 u119 119),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4997 u36 36) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1700 65),(R (R (R (R Z5591 u32 32) u36 36) u96 96) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,Z6835,Z2472,Z2472⟩,⟨Z3473,Z7727,Z3473,Z3473⟩⟩⟩,⟨⟨⟨Z288,Z3738,Z288,Z288⟩,⟨(R (R Z1020 u92 92) u116 116),Z5233,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5676 u36 36) u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2723,(R Z7069 u74 74),Z2723,Z2723⟩⟩,⟨⟨Z503,Z3878,Z503,Z503⟩,⟨(R Z1230 u96 96),(R (R Z5345 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2164,Z5800,Z2164,Z2164⟩,⟨(R u121 Z2955 121),Z7303,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z654,Z4874,Z654,Z654⟩,⟨Z1461,(R (R Z5453 u36 36) u100 100),Z1461,Z1461⟩,⟨(R Z2318 u46 46),Z6579,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3322,(R Z7556 u119 119),Z3322,Z3322⟩⟩,⟨⟨Z888,Z5062,Z888,Z888⟩,⟨Z1758,(R (R Z5608 u32 32) u96 96),Z1758,Z1758⟩,⟨(R u57 Z2521 57),(R Z6879 u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3527,(R Z7793 u119 119),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3596,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z938 u3 3) u23 23),(R (R Z5119 u32 32) u96 96),(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R Z5630 u32 32) u96 96),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2582,Z6913,Z2582,Z2582⟩⟩,⟨⟨(R u7 Z337 7),Z3786,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1077,(R (R Z5256 u36 36) u100 100),Z1077,Z1077⟩,⟨Z2030,(R (R Z5696 u36 36) u100 100),Z2030,Z2030⟩,⟨(R u62 Z2786 62),(R Z7141 u74 74),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z551,Z4785,Z551,Z551⟩,⟨Z1288,Z5371,Z1288,Z1288⟩,⟨Z2228,Z5851,Z2228,Z2228⟩,⟨(R u57 Z3033 57),(R Z7387 u119 119),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4931,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1553,(R (R Z5521 u36 36) u100 100),Z1553,Z1553⟩,⟨Z2413,(R Z6737 u74 74),Z2413,Z2413⟩,⟨Z3385,Z7637,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3649,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z969 u67 67),Z5144,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1908,(R (R Z5648 u32 32) u96 96),Z1908,Z1908⟩,⟨Z2634,Z6976,Z2634,Z2634⟩⟩,⟨⟨(R u71 Z369 71),Z3824,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u94 Z1110 94),Z5282,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨(R Z2077 u100 100),Z5715,(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R Z2849 u23 23),(R (R (R Z7172 u74 74) u116 116) u119 119),(R Z2849 u23 23),(R Z2849 u23 23)⟩⟩,⟨⟨Z579,Z4824,Z579,Z579⟩,⟨Z1379,Z5412,Z1379,Z1379⟩,⟨Z2248,(R Z6029 u74 74),Z2248,Z2248⟩,⟨(R u28 Z3081 28),(R Z7442 u116 116),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R Z806 u79 79),(R (R Z4982 u32 32) u96 96),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R Z1605 u79 79),Z5564,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2439,(R Z6791 u116 116),Z2439,Z2439⟩,⟨Z3443,Z7699,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z3707,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u28 Z985 28),Z5199,(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R Z1945 u46 46),(R (R Z5664 u36 36) u100 100),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2675,(R Z7026 u119 119),Z2675,Z2675⟩⟩,⟨⟨Z452,Z3859,Z452,Z452⟩,⟨(R (R Z1204 u23 23) u32 32),(R (R Z5314 u32 32) u96 96),(R (R Z1204 u23 23) u32 32),(R (R Z1204 u23 23) u32 32)⟩,⟨(R u121 Z2121 121),Z5771,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z7262,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R Z623 u5 5),(R (R Z4842 u36 36) u100 100),(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R u28 Z1403 28),(R (R Z5440 u32 32) u96 96),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2284,Z6377,Z2284,Z2284⟩,⟨(R Z3232 u64 64),Z7495,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z854 65),Z5019,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,(R (R (R (R Z5595 u32 32) u36 36) u96 96) u100 100),Z1712,Z1712⟩,⟨Z2487,Z6852,Z2487,Z2487⟩,⟨Z3495,(R Z7774 u116 116),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z294 u69 69),Z3752,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1032,(R (R Z5237 u32 32) u96 96),Z1032,Z1032⟩,⟨(R u7 Z1986 7),(R (R Z5680 u36 36) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2738,(R Z7087 u74 74),Z2738,Z2738⟩⟩,⟨⟨(R Z518 u3 3),Z3882,(R Z518 u3 3),(R Z518 u3 3)⟩,⟨Z1235,(R (R Z5349 u32 32) u96 96),Z1235,Z1235⟩,⟨(R (R (R Z2187 u74 74) u110 110) u122 122),Z5810,(R (R (R Z2187 u74 74) u110 110) u122 122),(R (R (R Z2187 u74 74) u110 110) u122 122)⟩,⟨(R u121 Z2962 121),Z7328,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4881,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1471 u30 30),Z5476,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2332,(R Z6595 u116 116),Z2332,Z2332⟩,⟨Z3328,(R Z7576 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z897,(R (R Z5075 u32 32) u96 96),Z897,Z897⟩,⟨(R Z1762 u100 100),(R (R Z5612 u32 32) u96 96),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2541 121),(R Z6885 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3546,(R Z7810 u116 116),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3610,Z35,Z35⟩,⟨(R (R Z943 u3 3) u23 23),(R (R Z5123 u32 32) u96 96),(R (R Z943 u3 3) u23 23),(R (R Z943 u3 3) u23 23)⟩,⟨Z1873,(R (R Z5634 u32 32) u96 96),Z1873,Z1873⟩,⟨Z2596,Z6927,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z341 7),Z3795,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1083,Z5263,Z1083,Z1083⟩,⟨Z2044,(R (R Z5700 u36 36) u100 100),Z2044,Z2044⟩,⟨(R u62 Z2792 62),(R Z7146 u74 74),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z555,Z4797,Z555,Z555⟩,⟨(R Z1313 u30 30),Z5377,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2234,Z5858,Z2234,Z2234⟩,⟨(R u121 Z3047 121),(R Z7393 u116 116),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z769,(R (R Z4940 u36 36) u100 100),Z769,Z769⟩,⟨(R (R Z1575 u23 23) u32 32),(R (R Z5525 u36 36) u100 100),(R (R Z1575 u23 23) u32 32),(R (R Z1575 u23 23) u32 32)⟩,⟨Z2420,(R (R Z6746 u74 74) u116 116),Z2420,Z2420⟩,⟨Z3412,(R Z7659 u119 119),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3665,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z973,Z5155,Z973,Z973⟩,⟨(R Z1919 u69 69),(R (R Z5652 u32 32) u96 96),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2659,(R Z6990 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u1 Z389 1),Z3828,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u94 Z1119 94),Z5297,(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R Z2082 u100 100),Z5739,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z2879,Z7185,Z2879,Z2879⟩⟩,⟨⟨(R (R Z595 u74 74) u92 92),(R (R Z4829 u32 32) u96 96),(R (R Z595 u74 74) u92 92),(R (R Z595 u74 74) u92 92)⟩,⟨Z1386,(R (R Z5418 u32 32) u96 96),Z1386,Z1386⟩,⟨Z2255,Z6077,Z2255,Z2255⟩,⟨(R (R (R Z3120 u92 92) u122 122) u128 128),(R Z7459 u116 116),(R (R (R Z3120 u92 92) u122 122) u128 128),(R (R (R Z3120 u92 92) u122 122) u128 128)⟩⟩,⟨⟨Z811,(R (R Z4988 u32 32) u96 96),Z811,Z811⟩,⟨(R u1 Z1672 1),Z5576,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2450 u79 79),Z6809,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3451,Z7712,Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z247,Z3715,Z247,Z247⟩,⟨Z989,Z5206,Z989,Z989⟩,⟨Z1951,(R (R Z5668 u36 36) u100 100),Z1951,Z1951⟩,⟨Z2684,(R Z7038 u74 74),Z2684,Z2684⟩⟩,⟨⟨Z459,Z3863,Z459,Z459⟩,⟨Z1209,Z5330,Z1209,Z1209⟩,⟨(R u121 Z2128 121),Z5778,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2941 57),(R Z7270 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z644,(R (R Z4846 u36 36) u100 100),Z644,Z644⟩,⟨(R u28 Z1410 28),(R (R Z5444 u36 36) u100 100),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2291,Z6425,Z2291,Z2291⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),Z7518,(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z866,Z5038,Z866,Z866⟩,⟨Z1732,(R (R Z5599 u32 32) u96 96),Z1732,Z1732⟩,⟨(R (R Z2503 u110 110) u128 128),Z6863,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3503,Z7783,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R Z298 u69 69),Z3756,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R (R Z1049 u5 5) u23 23),(R (R Z5241 u32 32) u96 96),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨(R u7 Z1993 7),(R (R Z5684 u36 36) u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2744,(R Z7091 u74 74),Z2744,Z2744⟩⟩,⟨⟨Z529,Z4737,Z529,Z529⟩,⟨(R u57 Z1245 57),(R (R Z5353 u36 36) u100 100),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2196,Z5820,Z2196,Z2196⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7349,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u94 Z681 94),Z4896,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u94 Z1478 94),Z5508,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6655,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3352,Z7599,Z3352,Z3352⟩⟩,⟨⟨Z904,Z5092,Z904,Z904⟩,⟨Z1776,(R (R Z5616 u32 32) u96 96),Z1776,Z1776⟩,⟨(R u121 Z2548 121),(R Z6889 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3551,(R Z7822 u119 119),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3581,(R Z7839 u119 119),(R u1 Z15 1)⟩,⟨Z911,(R (R Z5102 u32 32) u96 96),Z911,Z911⟩,⟨(R (R Z1790 u3 3) u36 36),(R (R Z5621 u32 32) u96 96),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨Z2561,(R Z6895 u74 74),Z2561,Z2561⟩⟩,⟨⟨(R u71 Z321 71),Z3763,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1067,(R (R Z5246 u32 32) u96 96),Z1067,Z1067⟩,⟨(R u71 Z2007 71),(R (R Z5689 u36 36) u100 100),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7112 u74 74),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z4756 u36 36) u100 100),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R u121 Z1271 121),(R (R Z5360 u36 36) u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,Z5833,Z2217,Z2217⟩,⟨(R u57 Z3020 57),Z7373,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z713 7),Z4906,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u94 Z1533 94) 126),(R (R Z5514 u32 32) u96 96),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨Z2401,Z6718,Z2401,Z2401⟩,⟨Z3372,Z7618,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3627,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z952,(R (R Z5130 u36 36) u100 100),Z952,Z952⟩,⟨(R Z1897 u5 5),(R (R Z5640 u32 32) u96 96),(R Z1897 u5 5),(R Z1897 u5 5)⟩,⟨Z2613,Z6940,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z362 71),Z3805,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1100 u30 30),Z5271,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2058,(R (R Z5705 u36 36) u100 100),Z2058,Z2058⟩,⟨Z2833,(R Z7159 u74 74),Z2833,Z2833⟩⟩,⟨⟨Z561,Z4810,Z561,Z561⟩,⟨(R u28 Z1346 28),Z5399,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2239,Z5866,Z2239,Z2239⟩,⟨(R u121 Z3058 121),Z7417,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z782 u32 32),(R (R Z4954 u36 36) u100 100),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1592,(R (R Z5530 u36 36) u100 100),Z1592,Z1592⟩,⟨Z2428,Z6773,Z2428,Z2428⟩,⟨Z3422,Z7674,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),Z3677,(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨(R u28 Z978 28),Z5176,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1924,(R (R Z5657 u36 36) u100 100),Z1924,Z1924⟩,⟨(R (R Z2664 u116 116) u119 119),(R Z7008 u119 119),(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩⟩,⟨⟨(R u65 Z427 65),Z3835,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1167 71),Z5302,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2093 57),Z5747,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2899 u64 64),Z7221,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨Z602,(R (R Z4834 u32 32) u96 96),Z602,Z602⟩,⟨(R Z1391 u92 92),(R (R Z5433 u32 32) u96 96),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2271,Z6271,Z2271,Z2271⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7475,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4993 u36 36) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5588 u32 32) u36 36) u96 96) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2459,Z6823,Z2459,Z2459⟩,⟨Z3470,Z7720,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z270 u5 5),Z3733,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1008,Z5218,Z1008,Z1008⟩,⟨(R Z1973 u118 118),(R (R Z5673 u36 36) u100 100),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R Z2692 u36 36),(R Z7059 u74 74),(R Z2692 u36 36),(R Z2692 u36 36)⟩⟩,⟨⟨Z493,Z3875,Z493,Z493⟩,⟨Z1224,(R (R Z5342 u32 32) u96 96),Z1224,Z1224⟩,⟨(R Z2159 u46 46),Z5794,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u57 Z2946 57),Z7294,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4866,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R (R u28 Z1420 28) u32 32),(R (R Z5449 u36 36) u100 100),(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨Z2308,Z6471,Z2308,Z2308⟩,⟨Z3318,Z7553,Z3318,Z3318⟩⟩,⟨⟨Z884,Z5053,Z884,Z884⟩,⟨Z1755,(R (R Z5605 u32 32) u96 96),Z1755,Z1755⟩,⟨(R u57 Z2509 57),(R Z6872 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,(R Z7790 u119 119),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3591,(R (R Z7851 u116 116) u119 119),(R u65 Z21 65)⟩,⟨Z917,(R (R Z5116 u32 32) u96 96),Z917,Z917⟩,⟨Z1808,(R (R Z5626 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2572,(R (R Z6899 u74 74) u116 116),Z2572,Z2572⟩⟩,⟨⟨Z334,Z3780,Z334,Z334⟩,⟨(R Z1074 u69 69),(R (R Z5253 u36 36) u100 100),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u71 Z2018 71),(R (R Z5693 u36 36) u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u62 Z2780 62),(R (R Z7126 u74 74) u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z548,(R (R Z4771 u32 32) u96 96),Z548,Z548⟩,⟨(R u121 Z1279 121),Z5368,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,Z5841,Z2223,Z2223⟩,⟨(R u57 Z3030 57),Z7383,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4924 u32 32) u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 (R u94 Z1545 94) 126),(R (R Z5518 u32 32) u96 96),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2407,(R Z6731 u74 74),Z2407,Z2407⟩,⟨Z3378,(R Z7622 u119 119),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z966 u67 67),(R (R Z5135 u36 36) u100 100),(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1902,(R (R Z5645 u32 32) u96 96),Z1902,Z1902⟩,⟨Z2622,Z6965,Z2622,Z2622⟩⟩,⟨⟨(R u71 Z366 71),Z3821,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u94 Z1104 94),Z5275,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2071,Z5712,Z2071,Z2071⟩,⟨Z2842,(R Z7167 u74 74),Z2842,Z2842⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4814 u36 36) u100 100),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1358,Z5408,Z1358,Z1358⟩,⟨Z2243,Z5872,Z2243,Z2243⟩,⟨Z3071,Z7430,Z3071,Z3071⟩⟩,⟨⟨Z799,(R (R (R (R Z4979 u32 32) u36 36) u96 96) u100 100),Z799,Z799⟩,⟨(R (R Z1602 u79 79) u96 96),Z5550,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2433,Z6784,Z2433,Z2433⟩,⟨Z3428,Z7682,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z181,Z3691,Z181,Z181⟩,⟨Z982,(R (R Z5195 u32 32) u96 96),Z982,Z982⟩,⟨Z1934,(R (R Z5661 u36 36) u100 100),Z1934,Z1934⟩,⟨Z2670,Z7023,Z2670,Z2670⟩⟩,⟨⟨(R Z436 u74 74),Z3841,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1195,Z5309,Z1195,Z1195⟩,⟨(R u121 Z2115 121),Z5758,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),Z7244,(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128),(R (R (R (R Z2926 u116 116) u118 118) u119 119) u128 128)⟩⟩,⟨⟨Z615,(R (R Z4838 u36 36) u100 100),Z615,Z615⟩,⟨(R u28 Z1397 28),(R (R Z5437 u32 32) u96 96),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2278,Z6325,Z2278,Z2278⟩,⟨Z3211,Z7483,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4999 u36 36) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1701 65),(R (R (R (R Z5592 u32 32) u36 36) u96 96) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6837 u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3488,(R Z7728 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z289,Z3739,Z289,Z289⟩,⟨(R (R Z1021 u92 92) u116 116),Z5234,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z1977,(R (R Z5677 u36 36) u100 100),Z1977,Z1977⟩,⟨Z2726,(R Z7073 u74 74),Z2726,Z2726⟩⟩,⟨⟨(R Z514 u3 3),Z3879,(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R Z1232 u96 96),(R (R Z5346 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2183 u110 110) u122 122),Z5802,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R u121 Z2956 121),Z7314,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z657,Z4875,Z657,Z657⟩,⟨Z1464,Z5460,Z1464,Z1464⟩,⟨(R Z2319 u46 46),Z6581,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3323,Z7561,Z3323,Z3323⟩⟩,⟨⟨Z891,Z5066,Z891,Z891⟩,⟨(R Z1759 u100 100),(R (R Z5609 u32 32) u96 96),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u57 Z2522 57),(R Z6880 u119 119),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3531,(R Z7794 u116 116),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3606,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z940 u3 3) u23 23),(R (R Z5120 u32 32) u96 96),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨(R (R Z1816 u67 67) u100 100),(R (R Z5631 u32 32) u96 96),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,⟨Z2584,Z6919,Z2584,Z2584⟩⟩,⟨⟨(R u7 Z338 7),Z3787,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1079,(R (R Z5257 u36 36) u100 100),Z1079,Z1079⟩,⟨Z2032,(R (R Z5697 u36 36) u100 100),Z2032,Z2032⟩,⟨(R u62 Z2787 62),(R Z7142 u74 74),(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u28 Z552 28),(R (R Z4786 u32 32) u96 96),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1291 28),Z5372,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2230,Z5852,Z2230,Z2230⟩,⟨(R u57 Z3034 57),Z7388,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z758,Z4933,Z758,Z758⟩,⟨Z1566,(R (R Z5522 u36 36) u100 100),Z1566,Z1566⟩,⟨Z2415,(R Z6739 u74 74),Z2415,Z2415⟩,⟨Z3386,Z7639,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3651,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z970,Z5146,Z970,Z970⟩,⟨Z1909,(R (R Z5649 u32 32) u96 96),Z1909,Z1909⟩,⟨Z2635,Z6978,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z370 71),Z3825,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u94 Z1113 94),Z5286,(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R Z2078 u100 100),Z5716,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R Z2850 u23 23),Z7179,(R Z2850 u23 23),(R Z2850 u23 23)⟩⟩,⟨⟨Z581,(R (R (R (R Z4826 u32 32) u36 36) u96 96) u100 100),Z581,Z581⟩,⟨Z1381,Z5414,Z1381,Z1381⟩,⟨Z2249,(R Z6031 u74 74),Z2249,Z2249⟩,⟨(R u28 Z3091 28),Z7455,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R (R Z4985 u32 32) u96 96),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1659,Z5565,Z1659,Z1659⟩,⟨Z2441,Z6800,Z2441,Z2441⟩,⟨Z3445,Z7701,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z3708,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨Z986,Z5202,Z986,Z986⟩,⟨(R Z1948 u46 46),(R (R Z5665 u36 36) u100 100),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2677,Z7031,Z2677,Z2677⟩⟩,⟨⟨Z453,Z3860,Z453,Z453⟩,⟨(R Z1205 u23 23),(R (R Z5315 u36 36) u100 100),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u121 Z2123 121),Z5772,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2938 57),(R Z7263 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z624 u5 5),(R (R Z4843 u36 36) u100 100),(R Z624 u5 5),(R Z624 u5 5)⟩,⟨(R u28 Z1404 28),(R (R Z5441 u32 32) u96 96),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2287,Z6379,Z2287,Z2287⟩,⟨(R Z3233 u64 64),Z7506,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z856 65),Z5030,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1717,(R (R (R (R Z5596 u32 32) u36 36) u96 96) u100 100),Z1717,Z1717⟩,⟨Z2489,Z6853,Z2489,Z2489⟩,⟨Z3498,(R Z7775 u119 119),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z295 u69 69),Z3753,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1044 u5 5) u23 23),(R (R Z5238 u32 32) u96 96),(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨(R u7 Z1987 7),(R (R Z5681 u36 36) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2740,(R Z7088 u74 74),Z2740,Z2740⟩⟩,⟨⟨(R Z519 u3 3),Z3883,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u57 Z1239 57),(R (R Z5350 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2188 u74 74) u110 110) u122 122),Z5815,(R (R (R Z2188 u74 74) u110 110) u122 122),(R (R (R Z2188 u74 74) u110 110) u122 122)⟩,⟨(R u121 Z2963 121),Z7337,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4882,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1472 u30 30),Z5480,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2334,Z6615,Z2334,Z2334⟩,⟨Z3335,Z7582,Z3335,Z3335⟩⟩,⟨⟨Z899,Z5088,Z899,Z899⟩,⟨Z1763,(R (R Z5613 u32 32) u96 96),Z1763,Z1763⟩,⟨(R u121 Z2542 121),(R Z6886 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3547,(R Z7813 u116 116),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3611,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z945,(R (R Z5124 u32 32) u96 96),Z945,Z945⟩,⟨Z1879,(R (R Z5636 u32 32) u96 96),Z1879,Z1879⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6928,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u7 Z342 7),Z3799,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1086,Z5264,Z1086,Z1086⟩,⟨(R Z2052 u36 36),(R (R Z5701 u36 36) u100 100),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2826,(R Z7148 u74 74),Z2826,Z2826⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4800 u32 32) u96 96),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u94 Z1319 94),Z5380,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2235,Z5861,Z2235,Z2235⟩,⟨(R u121 Z3048 121),(R Z7394 u119 119),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z771,Z4944,Z771,Z771⟩,⟨(R (R Z1577 u23 23) u32 32),(R (R Z5526 u36 36) u100 100),(R (R Z1577 u23 23) u32 32),(R (R Z1577 u23 23) u32 32)⟩,⟨Z2423,Z6749,Z2423,Z2423⟩,⟨Z3413,Z7661,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3666,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z974,Z5158,Z974,Z974⟩,⟨(R Z1920 u69 69),(R (R Z5653 u36 36) u100 100),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2660 u116 116) u119 119),Z7001,(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩⟩,⟨⟨(R u1 Z392 1),Z3829,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1125 u118 118),Z5298,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2083,Z5740,Z2083,Z2083⟩,⟨Z2884,Z7193,Z2884,Z2884⟩⟩,⟨⟨(R (R Z596 u74 74) u92 92),(R (R Z4830 u32 32) u96 96),(R (R Z596 u74 74) u92 92),(R (R Z596 u74 74) u92 92)⟩,⟨Z1387,Z5427,Z1387,Z1387⟩,⟨Z2258,Z6079,Z2258,Z2258⟩,⟨(R (R (R Z3121 u92 92) u116 116) u122 122),Z7462,(R (R (R Z3121 u92 92) u116 116) u122 122),(R (R (R Z3121 u92 92) u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4989 u32 32) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1675 1),Z5577,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2451 u79 79),Z6812,(R Z2451 u79 79),(R Z2451 u79 79)⟩,⟨Z3454,Z7714,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z265,Z3716,Z265,Z265⟩,⟨(R u28 Z990 28),(R (R Z5209 u32 32) u96 96),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1954,(R (R Z5669 u36 36) u100 100),Z1954,Z1954⟩,⟨(R Z2687 u36 36),(R Z7044 u74 74),(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨Z461,Z3866,Z461,Z461⟩,⟨Z1212,Z5332,Z1212,Z1212⟩,⟨Z2131,Z5781,Z2131,Z2131⟩,⟨(R u57 Z2942 57),Z7278,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R Z4847 u36 36) u100 100),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u28 Z1414 28),(R (R Z5445 u36 36) u100 100),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R Z2292 u100 100),Z6427,(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7533,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z873,Z5043,Z873,Z873⟩,⟨(R Z1735 u36 36),(R (R Z5601 u32 32) u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2504 u110 110) u128 128),Z6865,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3505,Z7784,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 Z304 7),Z3757,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1053,(R (R Z5242 u32 32) u96 96),Z1053,Z1053⟩,⟨(R u7 Z1995 7),(R (R Z5685 u36 36) u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2764,(R Z7092 u74 74),Z2764,Z2764⟩⟩,⟨⟨Z535,(R (R Z4738 u32 32) u96 96),Z535,Z535⟩,⟨(R u57 Z1248 57),(R (R Z5354 u36 36) u100 100),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2198,Z5821,Z2198,Z2198⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7351 u116 116),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u94 Z692 94),Z4897,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u94 Z1481 94),(R (R (R (R Z5509 u32 32) u36 36) u96 96) u100 100),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z6669 u119 119),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3353,(R Z7603 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z905,Z5095,Z905,Z905⟩,⟨Z1777,(R (R Z5617 u32 32) u96 96),Z1777,Z1777⟩,⟨(R u121 Z2550 121),(R Z6890 u74 74),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3566,Z7833,Z3566,Z3566⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38313 ok38313)
