import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s19204 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139653412798566) (lf 155653) (lf 155653)) (lf 1053944578930204834) (lf 102762974726248130400632852) (lf 1153061708850118878)) (node (node (lf 3288473609) (lf 8560054944608236683286) (lf 3288473609) (lf 3288473609)) (lf 12819308695) (lf 53332555735073) (lf 3408193)) (node (node (lf 972878684649324680) (lf 999900284157935664) (lf 972878684649324680) (lf 972878684649324680)) (lf 106115691323553) (lf 9076870067985174806694) (lf 3441023)) (node (lf 123705863938193) (lf 1486246156383649867) (lf 2007267) (lf 128658162139236))) (node (node (node (lf 2483101701) (lf 5460866824533992112136) (lf 2483101701) (lf 2483101701)) (lf 8707709976289488486540) (lf 8120967257) (lf 3350935)) (node (node (lf 1204243) (lf 936849887898239002) (lf 1204243) (lf 1204243)) (lf 2039993) (lf 9445746397716005126304) (lf 3178833)) (node (node (lf 18143888236565) (lf 972888582535184458) (lf 18143888236565) (lf 18143888236565)) (lf 1663171) (lf 131407546245323) (lf 116558702215196)) (node (lf 12013854883) (lf 14027432139) (lf 2023543) (lf 126456320278586))) (node (node (node (lf 9887652997286160605188) (lf 5903624713299868942348) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 12819243183) (lf 122060556288154) (lf 3293455)) (node (node (lf 10182981046450943836164) (lf 7969786163542802956324) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 12685107373) (lf 13134604257418583777378) (lf 3391845)) (node (node (lf 4228128799) (lf 7969903275824812474438) (lf 4228128799) (lf 4228128799)) (lf 1745029) (lf 7315497005) (lf 8634085127377715462188)) (node (lf 11745419427) (lf 14027448523) (lf 1693419988264583256) (lf 9371954907919625748556))) (node (node (node (lf 385055) (lf 7969732107153134878732) (lf 385055) (lf 385055)) (lf 864788446912544912) (lf 14832803997) (lf 3211553)) (node (node (lf 12416458903) (lf 999900283486847014) (lf 12416458903) (lf 12416458903)) (lf 140200686117023) (lf 135805726957799) (lf 3424633)) (node (lf 14966579351) (lf 14027382921) (lf 140203773485231) (lf 125358016593996)) (node (lf 10994520702001000833058) (lf 123709085573325) (lf 1941693) (lf 125359358771296)))) (node (node (node (node (lf 548883) (lf 9372063010803357253738) (lf 548883) (lf 548883)) (lf 26941055131661) (lf 14564368533) (lf 17249067257)) (node (node (lf 5436219409) (lf 909828289865531414) (lf 5436219409) (lf 5436219409)) (lf 12819259559) (lf 12986944727638820388896) (lf 3162439)) (node (node (lf 10404224882845128286226) (lf 7969885249331675054128) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115288670369) (lf 8121032807) (lf 105563585773596)) (node (lf 15101075617) (lf 15772262603) (lf 2023635) (lf 139653412798566))) (node (node (node (lf 11074084997) (lf 828753600028393480) (lf 11074084997) (lf 11074084997)) (lf 3288719403) (lf 1777877) (lf 3211529)) (node (node (lf 10134659219) (lf 891813892027105312) (lf 10134659219) (lf 10134659219)) (lf 11585104751532957843482) (lf 6913040483) (lf 3342673)) (node (node (lf 88521223397525) (lf 999913478834339920) (lf 88521223397525) (lf 88521223397525)) (lf 14161600707) (lf 129207851638955) (lf 116559775957036)) (node (lf 8338730055520019054755) (lf 8707854109071898132620) (lf 8523800679) (lf 116561118134336))) (node (node (node (lf 95118293082253) (lf 6493920523659648335884) (lf 95118293082253) (lf 95118293082253)) (lf 16040452267) (lf 6510321741) (lf 3162391)) (node (node (lf 14295474325) (lf 972878685588357156) (lf 14295474325) (lf 14295474325)) (lf 12684992669) (lf 15638241445) (lf 3391851)) (node (node (lf 6375596059) (lf 8781695123058330501190) (lf 6375596059) (lf 6375596059)) (lf 15369674885) (lf 15906676909) (lf 126455380754476)) (node (lf 3288653861) (lf 13893198023) (lf 9187586568371679461560) (lf 139651667968076))) (node (node (node (lf 1433745) (lf 7305703363693911605260) (lf 1433745) (lf 1433745)) (lf 105564995944592) (lf 8523603999) (lf 3211559)) (node (node (lf 14564139159) (lf 936849888971980842) (lf 14564139159) (lf 14564139159)) (lf 140200551866543) (lf 128108608413863) (lf 3187075)) (node (lf 53330676293661) (lf 1777873) (lf 1144045712696983726) (lf 125358553464916)) (node (lf 96218878664867) (lf 123709085556881) (lf 69826438225983) (lf 128657893703776)))) (node (node (node (node (lf 1597573) (lf 666609718919331852) (lf 1597573) (lf 1597573)) (lf 97318390292621) (lf 6376071239) (lf 17249018049)) (node (node (lf 14026940557) (lf 1071957876451164182) (lf 14026940557) (lf 14026940557)) (lf 855785096216887446) (lf 123710025179297) (lf 3293511)) (node (node (lf 10671595675) (lf 936853188446388286) (lf 10671595675) (lf 10671595675)) (lf 9445602264933595545776) (lf 16712016101) (lf 126454307012636)) (node (lf 2885984291) (lf 1053955576194228418) (lf 1728691) (lf 2080894))) (node (node (node (lf 11074183301) (lf 891813890416492552) (lf 11074183301) (lf 11074183301)) (lf 3154468903) (lf 2040025) (lf 3178765)) (node (node (lf 10403111059) (lf 7969849211738563002400) (lf 10403111059) (lf 10403111059)) (lf 105015911211163) (lf 15369789635) (lf 3162463)) (node (node (lf 121506840682637) (lf 1044953873154637912) (lf 121506840682637) (lf 121506840682637)) (lf 1745091) (lf 1062978719843958954) (lf 139649520484396)) (node (lf 125905692565637) (lf 6376005711) (lf 16712130791) (lf 128655746220096))) (node (node (node (lf 112711552966797) (lf 7453151215494289850380) (lf 112711552966797) (lf 112711552966797)) (lf 1450033) (lf 6241755165) (lf 3293463)) (node (node (lf 152834129715218) (lf 828755801064947750) (lf 152834129715218) (lf 152834129715218)) (lf 69823350956091) (lf 61029942616135) (lf 3285391)) (node (lf 10805829787) (lf 15503843527) (lf 13503516619794991923246) (lf 105565599039546)) (node (lf 7046832167) (lf 16040714439) (lf 1007725) (lf 8634103163766457532500))) (node (node (node (lf 1695919) (lf 891813890684928012) (lf 1695919) (lf 1695919)) (lf 1466531) (lf 15101321375) (lf 3195179)) (node (node (lf 12416360585) (lf 7969885246033140170794) (lf 12416360585) (lf 12416360585)) (lf 1581121) (lf 135805726941383) (lf 3416479)) (node (lf 10625756967207516225552) (lf 1777801) (lf 9372022478413690945710) (lf 136353669906516)) (node (lf 129205167038635) (lf 696403) (lf 14093884496544365527102) (lf 126459138850916)))) (node (node (node (node (lf 106663500726404) (lf 108864000188486) (lf 106663500726404) (lf 106663500726404)) (lf 130303739076749) (lf 6375923735) (lf 3195139)) (node (node (lf 11879587985) (lf 8560199059796312801302) (lf 11879587985) (lf 11879587985)) (lf 1107989974287171734) (lf 123709622460577) (lf 3244363)) (node (node (lf 12550660251) (lf 936857586492899398) (lf 12550660251) (lf 12550660251)) (lf 9445602263833815416992) (lf 61030076604459) (lf 8265060165114212745244)) (node (lf 11476967587) (lf 44535388921869) (lf 958549) (lf 8265096210403906191418))) (node (node (node (lf 145136608681988) (lf 1044936277747367944) (lf 145136608681988) (lf 145136608681988)) (lf 7449468967) (lf 14966939803) (lf 3162383)) (node (node (lf 14161240211) (lf 828753601907441700) (lf 14161240211) (lf 14161240211)) (lf 855787295844155546) (lf 15504007331) (lf 3342687)) (node (node (lf 8117414157133615890572) (lf 8560181067388035842110) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 1745101) (lf 7315742797) (lf 112161729380396)) (node (lf 125355399856260) (lf 7449731147) (lf 2023655) (lf 116561923440716))) (node (node (node (lf 918828892453707908) (lf 8559955859918876213260) (lf 918828892453707908) (lf 918828892453707908)) (lf 4362477613) (lf 1810589) (lf 3244315)) (node (node (lf 10134659209) (lf 891813892429758502) (lf 10134659209) (lf 10134659209)) (lf 12953575599) (lf 61029808136231) (lf 3424627)) (node (lf 10671579287) (lf 1908935) (lf 140203773485287) (lf 125357211287616)) (node (lf 7046733833) (lf 12396644407632502292496) (lf 2105581) (lf 128657088397396))) (node (node (node (lf 2214731789) (lf 828753600833699860) (lf 2214731789) (lf 2214731789)) (lf 12819308723) (lf 1843297) (lf 3391803)) (node (node (lf 14564139169) (lf 891813893100847152) (lf 14564139169) (lf 14564139169)) (lf 175926222913568) (lf 9076870068535266394278) (lf 3539325)) (node (lf 15100813471) (lf 1044953874766020744) (lf 1007715) (lf 128657893703776)) (node (lf 129205167022243) (lf 1728707) (lf 140204310388959) (lf 136354743648356))))) (node (node (node (node (node (lf 286725) (lf 9372063008604333998182) (lf 286725) (lf 286725)) (lf 1053944579064422562) (lf 12544308436063486623764) (lf 1153061708850118846)) (node (node (lf 5435957257) (lf 828759098526138390) (lf 5435957257) (lf 5435957257)) (lf 12416508055) (lf 53332287299617) (lf 3440961)) (node (node (lf 972878685320429704) (lf 1044936280431722544) (lf 972878685320429704) (lf 972878685320429704)) (lf 141300197744817) (lf 1908841) (lf 3506559)) (node (lf 123708011454621) (lf 1486246156383641666) (lf 2007251) (lf 1867876))) (node (node (node (lf 1409392645) (lf 828744803935240200) (lf 1409392645) (lf 1409392645)) (lf 8707709974640019669132) (lf 66526963769429) (lf 3514795)) (node (node (lf 1543675923) (lf 999900282681540634) (lf 1543675923) (lf 1543675923)) (lf 1531963) (lf 9445746397715736690848) (lf 3211601)) (node (node (lf 18143888236557) (lf 999910180299456586) (lf 18143888236557) (lf 18143888236557)) (lf 1728707) (lf 131407411962059) (lf 9150539909450900865052)) (node (lf 15235080355) (lf 114912724082829) (lf 8523817079) (lf 9371999934020294885434))) (node (node (node (lf 9887797112474236461060) (lf 6051198665889813790732) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 16040468655) (lf 120960373571738) (lf 3326223)) (node (node (lf 10537312403) (lf 891813892295540772) (lf 10537312403) (lf 10537312403)) (lf 12685107357) (lf 107598678076773038304280612) (lf 3424613)) (node (node (lf 6375612447) (lf 8781560015069509140550) (lf 6375612447) (lf 6375612447)) (lf 1876101) (lf 15906726117) (lf 123156845821996)) (node (lf 15503515811) (lf 14027448519) (lf 1693419988130267224) (lf 125358016593996))) (node (node (node (lf 647215) (lf 828753600296828940) (lf 647215) (lf 647215)) (lf 105564995961004) (lf 14832738461) (lf 3244321)) (node (node (lf 14563942551) (lf 1044936279760633894) (lf 14563942551) (lf 14563942551)) (lf 12819325103) (lf 131407277777095) (lf 3449251)) (node (lf 14966841503) (lf 15638143175) (lf 140203773452495) (lf 126457528238156)) (node (lf 10994736874783114616866) (lf 15101206735) (lf 1810621) (lf 8634112177562782056544)))) (node (node (node (node (lf 1161964990027153412) (lf 139654620758136) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 24741897609229) (lf 14832803989) (lf 17249067233)) (node (node (lf 9731940489) (lf 936849887629803542) (lf 9731940489) (lf 9731940489)) (lf 12819259543) (lf 123710025212113) (lf 3211591)) (node (node (lf 1270031589472165906) (lf 8560181059691454447664) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 141300197695665) (lf 8121032805) (lf 112160655638556)) (node (lf 8265006124671624773776) (lf 13893198019) (lf 2023603) (lf 1917034))) (node (node (node (lf 10000375941) (lf 7969741112153366380552) (lf 10000375941) (lf 10000375941)) (lf 3288719399) (lf 16711950553) (lf 3227913)) (node (node (lf 10403094675) (lf 909828290536620064) (lf 10403094675) (lf 10403094675)) (lf 105016045559979) (lf 7181475939) (lf 3391829)) (node (node (lf 88521223397517) (lf 1044949475108126800) (lf 88521223397517) (lf 88521223397517)) (lf 15235342531) (lf 1071986469458690250) (lf 123156845821996)) (node (lf 1351717) (lf 1695823) (lf 1040503) (lf 123158187999296))) (node (node (node (lf 112710479126669) (lf 828743704692031500) (lf 112710479126669) (lf 112710479126669)) (lf 12819226791) (lf 6510321693) (lf 3211543)) (node (node (lf 14295408773) (lf 999900283352629284) (lf 14295408773) (lf 14295408773)) (lf 864795044787617948) (lf 15906676901) (lf 3457387)) (node (node (lf 4228112407) (lf 8191327257303536304202) (lf 4228112407) (lf 4228112407)) (lf 1026937276964814980) (lf 15906480301) (lf 128654404042796)) (node (lf 2617548809) (lf 14966972619) (lf 1040507) (lf 8634085149367948017748))) (node (node (node (lf 1695889) (lf 7453277316283856453644) (lf 1695889) (lf 1695889)) (lf 1466419) (lf 12913288357932668928030) (lf 3227943)) (node (node (lf 10805747849) (lf 972878685991010346) (lf 10805747849) (lf 10805747849)) (lf 17114325167) (lf 131407143526599) (lf 3219847)) (node (lf 10625612834976808796176) (lf 1908945) (lf 1076488969238724782) (lf 126458065109076)) (node (lf 129204361732267) (lf 15101206673) (lf 14093884496544902529118) (lf 9371999954911015813216)))) (node (node (node (node (lf 1335443) (lf 101166210785318) (lf 1335443) (lf 1335443)) (lf 95119232770189) (lf 6376071191) (lf 17248821441)) (node (node (lf 10805715081) (lf 7969849206241004863510) (lf 10805715081) (lf 10805715081)) (lf 1107989974287270054) (lf 141302345490641) (lf 3342663)) (node (node (lf 102814874558611) (lf 972881985465417790) (lf 102814874558611) (lf 102814874558611)) (lf 9445602264933595545760) (lf 136355080093924) (lf 1277980)) (node (lf 2886000675) (lf 1679437) (lf 1108019663920054450) (lf 7822284280641524072506))) (node (node (node (lf 1220741) (lf 936849886690279432) (lf 1220741) (lf 1220741)) (lf 4228243499) (lf 14967087307) (lf 3195149)) (node (node (lf 12013723795) (lf 7969885240535582031904) (lf 12013723795) (lf 12013723795)) (lf 102816351084699) (lf 15369789603) (lf 3244383)) (node (node (lf 8117414157133615939732) (lf 1071975470918910040) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1876163) (lf 1071985919098699946) (lf 7822284272944942678060)) (node (lf 94569074278532) (lf 7449747535) (lf 2040055) (lf 139650862661696))) (node (node (node (lf 774704907479523460) (lf 7674512144379207122956) (lf 774704907479523460) (lf 774704907479523460)) (lf 3288719405) (lf 1843421) (lf 3326231)) (node (node (lf 1237139) (lf 828759099599880230) (lf 1237139) (lf 1237139)) (lf 69823350956063) (lf 61029942616103) (lf 3309935)) (node (lf 10805829783) (lf 126457663250626) (lf 13503584176538449985582) (lf 128655343566906)) (node (lf 7046750217) (lf 16040845519) (lf 893021) (lf 9371972926716181774420))) (node (node (node (lf 113261375897744) (lf 936849886958714892) (lf 113261375897744) (lf 113261375897744)) (lf 1466515) (lf 140202833862863) (lf 3244331)) (node (node (lf 14563844233) (lf 8560181056392919564330) (lf 14563844233) (lf 14563844233)) (lf 35738356162593) (lf 135805726941351) (lf 3441021)) (node (lf 106113677910173) (lf 1908873) (lf 1007735) (lf 139652204838996)) (node (lf 102816082649251) (lf 1745107) (lf 141304358887647) (lf 128658162139236)))) (node (node (node (node (lf 1089541) (lf 122058139672670) (lf 1089541) (lf 1089541)) (lf 6936768500368374268044) (lf 1777753) (lf 3227907)) (node (node (lf 14027071633) (lf 8560262110191096102934) (lf 14027071633) (lf 14027071633)) (lf 1107989973884518550) (lf 9445746397716005191888) (lf 3260747)) (node (node (lf 12550627475) (lf 972886383511928902) (lf 12550627475) (lf 12550627475)) (lf 1597507) (lf 109412288176133265261609002) (lf 112160655638556)) (node (lf 12013838499) (lf 51132727140365) (lf 2040053) (lf 8634031091878768312378))) (node (node (node (lf 1122437) (lf 1071957875511640072) (lf 1122437) (lf 1122437)) (lf 7449600047) (lf 14161633435) (lf 3211535)) (node (node (lf 7748434236364146507923) (lf 7969741127546529169444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846779546229620890) (lf 15772442819) (lf 3490145)) (node (node (lf 1302559) (lf 7969903271426765963326) (lf 1302559) (lf 1302559)) (lf 1876173) (lf 7315742765) (lf 8412670155297269645356)) (node (lf 1026915284114751620) (lf 6375989319) (lf 2039929) (lf 9371900864724097204300))) (node (node (node (lf 253969) (lf 8781316788803793485836) (lf 253969) (lf 253969)) (lf 4362477585) (lf 15101305045) (lf 3277083)) (node (node (lf 12416376981) (lf 909828290939273254) (lf 12416376981) (lf 12416376981)) (lf 12953575583) (lf 131407277777123) (lf 3252619)) (node (lf 12819095707) (lf 1630345) (lf 131407411994831) (lf 1572928)) (node (lf 7046832137) (lf 1513254010252525584) (lf 2105565) (lf 9371999948313946046548))) (node (node (node (lf 3288473613) (lf 7969714098252183502870) (lf 3288473613) (lf 3288473613)) (lf 12416606375) (lf 53332690018385) (lf 3277119)) (node (node (lf 14564139145) (lf 909828291610361904) (lf 14564139145) (lf 14564139145)) (lf 106115691421873) (lf 8781695141208057757862) (lf 3359103)) (node (lf 10805813393) (lf 1663051) (lf 1007699) (lf 1835104)) (node (lf 837765199746654370) (lf 1728659) (lf 140204310388927) (lf 139653278580836))))) (node (node (node (node (node (lf 548869) (lf 136355146301546) (lf 548869) (lf 548869)) (lf 1417261) (lf 12544308438262509879316) (lf 1153061708849987774)) (node (node (lf 3288604689) (lf 8781442895090918227990) (lf 3288604689) (lf 3288604689)) (lf 16577405095) (lf 12986944728738600517712) (lf 3522881)) (node (node (lf 972878685320413320) (lf 1071957878195994672) (lf 972878685320413320) (lf 972878685320413320)) (lf 141300197744801) (lf 66527500755045) (lf 94568469331996)) (node (lf 12953329809) (lf 13893214411) (lf 2007219) (lf 139653278580836))) (node (node (node (lf 2483134469) (lf 828752500516749320) (lf 2483134469) (lf 2483134469)) (lf 8707709976289488437388) (lf 15101272277) (lf 3383707)) (node (node (lf 1812111379) (lf 828753601639006240) (lf 1812111379) (lf 1812111379)) (lf 34638576050203) (lf 9445746396616225063072) (lf 3244369)) (node (node (lf 15944730714125) (lf 1071967774337515594) (lf 15944730714125) (lf 15944730714125)) (lf 1859779) (lf 131407411962027) (lf 9150593952646429409308)) (node (lf 12013887651) (lf 13758980237) (lf 8121147495) (lf 8265096213702441074752))) (node (node (node (lf 9887797121270329483268) (lf 6124985642184786214924) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 11745452199) (lf 1810525) (lf 3195157)) (node (node (lf 14295408787) (lf 909828290805055524) (lf 14295408787) (lf 14295408787)) (lf 12953559213) (lf 13134604257418583777316) (lf 3457381)) (node (node (lf 2080595991) (lf 8560226107782356140102) (lf 2080595991) (lf 2080595991)) (lf 15369674957) (lf 15906726093) (lf 125355869110316)) (node (lf 15503581351) (lf 14966989007) (lf 9445854497302812360888) (lf 126457528238156))) (node (node (node (lf 1216014783430770704) (lf 6494019602851450667020) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 97318457409680) (lf 1826911) (lf 3277089)) (node (node (lf 12416376969) (lf 1071957877524906022) (lf 12416376969) (lf 12416376969)) (lf 12819325087) (lf 131407277777063) (lf 3506553)) (node (lf 1318945) (lf 14564253833) (lf 140203773452463) (lf 1671244)) (node (lf 10994736881380318609451) (lf 15101206733) (lf 1153055660864929980) (lf 126458870415456)))) (node (node (node (node (lf 1204357) (lf 666609718516678668) (lf 1204357) (lf 1204357)) (lf 26941055082509) (lf 9003002018649834406036) (lf 17249067201)) (node (node (lf 10805715085) (lf 972878684648833046) (lf 10805715085) (lf 10805715085)) (lf 12819161239) (lf 123710025212065) (lf 3227975)) (node (node (lf 1270046982769180699) (lf 8560262124484747264048) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 141300197630113) (lf 15638257893) (lf 123155772080156)) (node (lf 1335331) (lf 129206509461699) (lf 1859795) (lf 139653681234026))) (node (node (node (lf 11074117765) (lf 828759097586614280) (lf 11074117765) (lf 11074117765)) (lf 4228259887) (lf 1843417) (lf 3260681)) (node (node (lf 12013707411) (lf 972878685319921696) (lf 12013707411) (lf 12013707411)) (lf 105015911276715) (lf 15504023779) (lf 3424597)) (node (node (lf 86322065875085) (lf 1071971072872398928) (lf 86322065875085) (lf 86322065875085)) (lf 14161633475) (lf 1071986469458690218) (lf 125355869110316)) (node (lf 6778363941) (lf 5436465227) (lf 974951) (lf 125357211287616))) (node (node (node (lf 95118293049477) (lf 7010429357724455305228) (lf 95118293049477) (lf 95118293049477)) (lf 16040452263) (lf 6241820749) (lf 3227927)) (node (node (lf 117108525670533) (lf 1044936279626416164) (lf 117108525670533) (lf 117108525670533)) (lf 1564735) (lf 9003074085041039229092) (lf 3162479)) (node (node (lf 6375596055) (lf 8781623067663315697738) (lf 6375596055) (lf 6375596055)) (lf 1630279) (lf 1957999) (lf 9150638997438796218412)) (node (lf 7046750245) (lf 16040714443) (lf 1007723) (lf 123159530176596))) (node (node (node (lf 1433759) (lf 7969786150348663422988) (lf 1433759) (lf 1433759)) (lf 3959840803) (lf 15101321423) (lf 3309863)) (node (node (lf 12416458901) (lf 999900283755282474) (lf 12416458901) (lf 12416458901)) (lf 17114325151) (lf 131407143526567) (lf 3375485)) (node (lf 10625756950164884652048) (lf 1712265) (lf 1144045712696787118) (lf 128657088397396)) (node (lf 102815948431523) (lf 1008921229322190992) (lf 14093884496544902529086) (lf 136354475212896)))) (node (node (node (node (lf 1597587) (lf 134702523793446) (lf 1597587) (lf 1597587)) (lf 103915460059277) (lf 7986683975) (lf 1157564758855778496)) (node (node (lf 11879456905) (lf 7969885235038023893014) (lf 11879456905) (lf 11879456905)) (lf 1107989974287270038) (lf 123710025113761) (lf 3162443)) (node (node (lf 10537361555) (lf 999903583229689918) (lf 10537361555) (lf 10537361555)) (lf 9445602264933595480224) (lf 1925227) (lf 139648446742556)) (node (lf 6644097059) (lf 51132727140427) (lf 991349) (lf 8265006138411358617658))) (node (node (node (lf 1351813) (lf 972878683709308936) (lf 1351813) (lf 1351813)) (lf 7449468971) (lf 14967005387) (lf 3244301)) (node (node (lf 14161207443) (lf 7969903254934091546656) (lf 14161207443) (lf 14161207443)) (lf 855787295844221098) (lf 15772475619) (lf 3277151)) (node (node (lf 8117414157133615939724) (lf 1044957171689521246) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 14295867587) (lf 1941613) (lf 7822338316140471222316)) (node (lf 125355869642914) (lf 5302214727) (lf 17114783975) (lf 8265096220299510841420))) (node (node (node (lf 918820095555379332) (lf 7969660049559096819724) (lf 918820095555379332) (lf 918820095555379332)) (lf 35737416622125) (lf 1810645) (lf 3162395)) (node (node (lf 1302679) (lf 7969786164642314584102) (lf 1302679) (lf 1302679)) (lf 11732696719070832476190) (lf 57731273252903) (lf 3342703)) (node (lf 12819112095) (lf 1712327) (lf 13503584176538181550126) (lf 1523770)) (node (lf 3288637449) (lf 8781650092566125297862) (lf 1711434936395595868) (lf 126458065109076))) (node (node (node (lf 1187857) (lf 972878683977744396) (lf 1187857) (lf 1187857)) (lf 12550824099) (lf 140202833862815) (lf 3260715)) (node (node (lf 12416458889) (lf 7969903260431649685546) (lf 12416458889) (lf 12416458889)) (lf 175926223028272) (lf 131407143297191) (lf 3473789)) (node (lf 123705863954589) (lf 15638143185) (lf 974947) (lf 125359358771296)) (node (lf 129204361715875) (lf 14295916739) (lf 141304358887615) (lf 9150639028225121796196)))) (node (node (node (node (lf 872488965) (lf 130854232694894) (lf 872488965) (lf 872488965)) (lf 8707709976289488486564) (lf 6510288981) (lf 3285391)) (node (node (lf 14027202705) (lf 8781695096670051434518) (lf 14027202705) (lf 14027202705)) (lf 1581241) (lf 8302034753247350751392) (lf 3342667)) (node (node (lf 837756402579759250) (lf 999907981276201030) (lf 837756402579759250) (lf 837756402579759250)) (lf 5033746499) (lf 109412288176133265261412394) (lf 8265096193911231774748)) (node (lf 15235063971) (lf 59928820162573) (lf 2007269) (lf 116560715481146))) (node (node (node (lf 1187977) (lf 5534689831825006821388) (lf 1187977) (lf 1187977)) (lf 11879702699) (lf 122060556353738) (lf 3244303)) (node (node (lf 1220629) (lf 7969759141945038684196) (lf 1220629) (lf 1220629)) (lf 855786745484361882) (lf 15772442787) (lf 3514795)) (node (node (lf 2214846491) (lf 8560262132181328658494) (lf 2214846491) (lf 2214846491)) (lf 1679493) (lf 7315693645) (lf 8634031084182186917932)) (node (lf 125355869642884) (lf 7449731143) (lf 13872496543863466164312) (lf 8634085144969901506636))) (node (node (node (lf 385041) (lf 6493929530858903093260) (lf 385041) (lf 385041)) (lf 106114751783085) (lf 15101305037) (lf 3326235)) (node (node (lf 14563860629) (lf 936849888703545382) (lf 14563860629) (lf 14563860629)) (lf 17114341567) (lf 128108608643271) (lf 3375481)) (node (lf 14966579355) (lf 14564335815) (lf 131407411994799) (lf 116561923440716)) (node (lf 1400875) (lf 1513262256791076880) (lf 2105533) (lf 136353669906516))) (node (node (node (lf 5435957261) (lf 828752501456273430) (lf 5435957261) (lf 5435957261)) (lf 12416606359) (lf 53332690018337) (lf 3309887)) (node (node (lf 972865490509791368) (lf 936849889374634032) (lf 972865490509791368) (lf 972865490509791368)) (lf 106115691421857) (lf 9076843046387410583718) (lf 3383707)) (node (lf 12953329821) (lf 1486230763086635074) (lf 811091) (lf 136354475212896)) (node (lf 1053937981860438178) (lf 1744981) (lf 140204310257855) (lf 128658296356966))))) (node (node (node (node (node (lf 286739) (lf 139653681234026) (lf 286739) (lf 286739)) (lf 26941055131685) (lf 14295916693) (lf 1148553160883421374)) (node (node (lf 5436088337) (lf 891813891356016662) (lf 5436088337) (lf 5436088337)) (lf 16577405079) (lf 12986944728738600517664) (lf 3547567)) (node (node (lf 1269787) (lf 7969849220534656024624) (lf 1269787) (lf 1269787)) (lf 106115557171377) (lf 7047274597) (lf 102265050841116)) (node (lf 15100813457) (lf 129206509478091) (lf 2023651) (lf 1884262))) (node (node (node (lf 9463472261) (lf 7969732104954111623176) (lf 9463472261) (lf 9463472261)) (lf 1433647) (lf 15101272277) (lf 3178761)) (node (node (lf 1812127763) (lf 7969786161343779700768) (lf 1812127763) (lf 1812127763)) (lf 11585104751532957909018) (lf 1859683) (lf 3260753)) (node (node (lf 18143888187405) (lf 972891881070067792) (lf 18143888187405) (lf 18143888187405)) (lf 13624729795) (lf 131407411765419) (lf 105564659515436)) (node (lf 15235113123) (lf 14027432077) (lf 991351) (lf 8634031095177303195712))) (node (node (node (lf 9887797121271134814221) (lf 6272559594774731063308) (lf 9887797121271134814221) (lf 9887797121271134814221)) (lf 12819226795) (lf 6510321749) (lf 3227925)) (node (node (lf 117108525670547) (lf 936849888569327652) (lf 117108525670547) (lf 117108525670547)) (lf 12953559197) (lf 15369789605) (lf 3506533)) (node (node (lf 4228112411) (lf 8781623065464292442182) (lf 4228112411) (lf 4228112411)) (lf 14295867525) (lf 15906726061) (lf 9371972904725949218860)) (node (lf 126455515504802) (lf 16040730831) (lf 9445854497302812229816) (lf 128656551526476))) (node (node (node (lf 1302673) (lf 7969759128750899150860) (lf 1302673) (lf 1302673)) (lf 105564995960976) (lf 8523620447) (lf 3326241)) (node (node (lf 14563860617) (lf 7969786166841337839658) (lf 14563860617) (lf 14563860617)) (lf 17114325179) (lf 135805324288199) (lf 3539321)) (node (lf 53328528777233) (lf 15637995657) (lf 1144045712696983758) (lf 123159530176596)) (node (lf 10994736881380318601250) (lf 14027432081) (lf 2089087) (lf 9371981940512506298464)))) (node (node (node (node (lf 1335429) (lf 1103463281961631756) (lf 1335429) (lf 1335429)) (lf 97318390292645) (lf 5973368903) (lf 17249018081)) (node (node (lf 11879456909) (lf 999900282413105174) (lf 11879456909) (lf 11879456909)) (lf 16577454231) (lf 123710025179345) (lf 3260743)) (node (node (lf 1270046982769172498) (lf 891817192172601406) (lf 1270046982769172498) (lf 1270046982769172498)) (lf 7121298999747529801888) (lf 16712016103) (lf 125354795368476)) (node (lf 2617548835) (lf 15772278987) (lf 1859763) (lf 2031736))) (node (node (node (lf 1155205) (lf 7969786148149640167432) (lf 1155205) (lf 1155205)) (lf 7449485359) (lf 16711950553) (lf 3326217)) (node (node (lf 14161191059) (lf 999900283084193824) (lf 14161191059) (lf 14161191059)) (lf 105015911276699) (lf 15772459235) (lf 3490133)) (node (node (lf 88521223348365) (lf 999917876880851032) (lf 88521223348365) (lf 88521223348365)) (lf 15235375299) (lf 1071986469458493610) (lf 1409068)) (node (lf 125905692565667) (lf 5436465223) (lf 17114800375) (lf 126456722931776))) (node (node (node (lf 112710479093893) (lf 7305577262904345001996) (lf 112710479093893) (lf 112710479093893)) (lf 16040583343) (lf 6241820701) (lf 3277079)) (node (node (lf 954848892909928580) (lf 1071957877390688292) (lf 954848892909928580) (lf 954848892909928580)) (lf 35738356244527) (lf 1892455) (lf 3260783)) (node (node (lf 6375858207) (lf 8560262142076933308496) (lf 6375858207) (lf 6375858207)) (lf 1468229558850871362) (lf 69826438324327) (lf 139649520484396)) (node (lf 3288653833) (lf 14966972615) (lf 1007675) (lf 9371954912317672259668))) (node (node (node (lf 1695903) (lf 8781442889593360089100) (lf 1695903) (lf 1695903)) (lf 1532083) (lf 17114603743) (lf 3162411)) (node (node (lf 14563942549) (lf 7969849217236121141290) (lf 14563942549) (lf 14563942549)) (lf 9371810785588751483038) (lf 127008828350631) (lf 3391869)) (node (lf 87046201075363972919820304) (lf 1908953) (lf 1144045712428351662) (lf 1736788)) (node (lf 129204227498147) (lf 1728595) (lf 14093884496544902398014) (lf 139653010145376)))) (node (node (node (node (lf 1597603) (lf 101166210834470) (lf 1597603) (lf 1597603)) (lf 97318390243469) (lf 5973270551) (lf 3187075)) (node (node (lf 14026940553) (lf 7969903249436533407766) (lf 14026940553) (lf 14026940553)) (lf 1107986675349635222) (lf 141302345490593) (lf 3195211)) (node (node (lf 12550643867) (lf 909835988728627270) (lf 12550643867) (lf 12550643867)) (lf 9445602264933327044768) (lf 61030076801099) (lf 7822338307344378200092)) (node (lf 11208532131) (lf 59928820162635) (lf 958565) (lf 112162668904506))) (node (node (node (lf 1122313) (lf 999900281473581064) (lf 1122313) (lf 1122313)) (lf 4228243495) (lf 14967005339) (lf 3326221)) (node (node (lf 12013756563) (lf 8781623044573571514400) (lf 12013756563) (lf 12013756563)) (lf 855787295844221082) (lf 15504007363) (lf 3318163)) (node (node (lf 8117414155484147122316) (lf 1071978769453793374) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 15369674947) (lf 7315742821) (lf 8265060173910305767468)) (node (lf 1026915284114751620) (lf 6375989323) (lf 2089207) (lf 8634031101774372962380))) (node (node (node (lf 918828891648401540) (lf 8191020978444014092300) (lf 918828891648401540) (lf 918828891648401540)) (lf 4362477615) (lf 1810637) (lf 3195163)) (node (node (lf 10805764245) (lf 855785095410728998) (lf 10805764245) (lf 10805764245)) (lf 12953575611) (lf 56631493189671) (lf 3482023)) (node (lf 14966595743) (lf 1777863) (lf 110621361574202983892762670) (lf 139650460008506)) (node (lf 7046832165) (lf 1712209) (lf 2105589) (lf 9371981933915436531796))) (node (node (node (lf 1140957193) (lf 999900281742016524) (lf 1140957193) (lf 1140957193)) (lf 12550824083) (lf 1144037465621381278) (lf 3309867)) (node (node (lf 14563942537) (lf 8560262121186212380714) (lf 14563942537) (lf 14563942537)) (lf 175926223028256) (lf 9076870068535266394310) (lf 3506557)) (node (lf 12953329823) (lf 15638077577) (lf 974931) (lf 126458870415456)) (node (lf 129205167055019) (lf 14295916691) (lf 141304358756543) (lf 9371999957110039068772)))) (node (node (node (node (lf 1409359877) (lf 1044953869060997208) (lf 1409359877) (lf 1409359877)) (lf 8707655931444491223180) (lf 8120901717) (lf 3318163)) (node (node (lf 7674638256168252833928) (lf 828753601236353050) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 16711688377) (lf 9445746397716005191840) (lf 3490125)) (node (node (lf 1286173) (lf 1071965575314260038) (lf 1286173) (lf 1286173)) (lf 1630403) (lf 109412288167125515646877738) (lf 8634031075386093895708)) (node (lf 11476983971) (lf 12249124504285601153036) (lf 2007253) (lf 9371900854828492554298))) (node (node (node (lf 1155085) (lf 5682263784414951669772) (lf 1155085) (lf 1155085)) (lf 11879702695) (lf 122060556353690) (lf 3260687)) (node (node (lf 1243008891726479364) (lf 828759099465662500) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 12953559227) (lf 8634112179769926238370) (lf 3375461)) (node (node (lf 2214846487) (lf 8781623061066245931070) (lf 2214846487) (lf 2214846487)) (lf 1876181) (lf 7315693613) (lf 116559775957036)) (node (lf 1324114368627269666) (lf 7449862223) (lf 1693419988264583272) (lf 123158993305676))) (node (node (node (lf 647185) (lf 8781325796003048243212) (lf 647185) (lf 647185)) (lf 106114751766673) (lf 15101304989) (lf 3178785)) (node (node (lf 10805764233) (lf 972878685722574886) (lf 10805764233) (lf 10805764233)) (lf 140200686117039) (lf 128108608643239) (lf 3408249)) (node (lf 12819095703) (lf 15638077639) (lf 140203773485263) (lf 123158993305676)) (node (lf 58827831877675) (lf 14027448525) (lf 1941725) (lf 139652204838996))) (node (node (node (lf 2214731785) (lf 828753600967917590) (lf 2214731785) (lf 2214731785)) (lf 12819308711) (lf 53332689952801) (lf 3350935)) (node (node (lf 972878685320429716) (lf 972878686393663536) (lf 972878685320429716) (lf 972878685320429716)) (lf 106115691389105) (lf 9076870068535266164902) (lf 3408255)) (node (lf 15100813469) (lf 12175328513094859710530) (lf 111830139851395718072385586) (lf 139653010145376)) (node (lf 1053944579064430763) (lf 12544308438262711230546) (lf 140203773386943) (lf 136354877866086))))))
set_option maxRecDepth 524288 in
private def p19204 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x110a523c02f00a927e60ab809b13f129160938040948712d42954a4188be04e251fc02700a928f61e3856a94770564058811c947301ac0348969096a15b251bc4d10aa1128e216849d8946176c24e49e1808227840b64a3582960342519c4c906960dbc22a840c946302ac0a88129023928be08e80b9087928b604e8264897712f425d44f1878a11da275c4eb09e2164a195c32b0652164a338c233054a19c2515c24101320c041304a29813a099a513c12302d528961d886bc860f0c1c2f24a23938a010a510c6a907b9287e2a28530943b090c1304a1b848609924dbc241136d286611a863c82130a9411986550cde042400381e682130a940a38108942f0bfc1208266942b09040b189fa92df058c4b74a1389060f62508c547044527863198660939f0f4c4e749d3879e0d4a4b7c24f12dd273e2ff89689343120c0b6499589c60d4a4c6c6bd132925a6127856e92cf047c0674955863e0d4a37cc4cf06a5087e0ce81ba8437087c2f0821a8beb093c2fa82ee8cdb19b401c41458c92051237bc091074e015a378c67703c517562ea868505ed0c9619283230b251bbe0a486bc8cdb19b40a246eb87660f6a242c60912cd0a6637a86bb09090a46148858b053118962e586248dd300cc4b446e3876a278236dc3b1139d1b5e2e589a08dab172c4aa46d3875e0d3a368c5cb131914762e6851c8a3f173428f451b8b9a146a201c599080510162cc84048803166420045bf8b2a16fa2f5c5cb0bd50aa62e782a8854f173c15345c38b2a170a1ffc59907fd17b62e585ec8be3172c2f844c58b2e1312260c5970981130e2cb84c28aff1b8c2bf46cd8de21bba005c6db0015191e36d86468d7b1ba44e946958dd21b32343c6e90d291a1634386848d771af435d46af8d7a1aba34fc6bd0d3d1b2e36b86ca8d8b1b5c362467f8cfe1b5235cc67f0d711aa633f86a88d6f1adc36946b58da21ad2332c6d10cc9186637586188bab1be42ea46f58dee1752377c6ef0ba91bce37a85d48c371bcc2ea400b8c36002a30cc6190015051605381448bdf172c2f7496b8b3625aa266c59d099910362cf840c8b8b166c2e245c98b3617222e3c59b0b8d283e30585e4897712ec00c4a0d892219f60ab8476862f1adc33e430f862e1774187469d8cfe1a7232ac6e90ca9282e111808f04cd282614e8266940f054c0394a05802e0d2a501c197037119c633881e6940309242b8463f879e1402032c63f00c927fe21684a493fb02741e1807293f702744fcc3c500e518c6318804493ef090c13349f5863e006231cc2f302d5185e03286170c71278631089e0937726ec0b849d7863a275a4f9c09d13dd27c61c983ec8d2f1bac34b49ef847a01ca4f6c08f13d708fc03949e980d601c413249e787a609342b64641803a01122aac0650c821adc369855493cb01ac13349e38c5619ca4f0c3ad13bf0c741a749dd849e15b24edc2490ad9276600280388c87190c03249d78a320e0a4eac62b0d49274e31c806493a30a9416a49cf88fe0f7233dc6d10cf519de35b8676939b11fc1d8896293971a841ee46938cfe1a4a318c63100c927260cc81b28c7718ec032496380ca0f744b18638938f01dc0208039138b18ac31a49c3854a07824e0c24105dd26e603689b8935316544d449bf84b20be24dec2d105e919e637886789377193433149b980ce099a4d7c08f135d26de04c8266936b1aa433f8636936708fc133499f811e085c4cf49b183121292341c6e10d0526be10b8264935b16fc4d5c5d50dbe1bc437746238c461aba4d4c5a30b7d1b8637186e08dfb190403246ab8de21aaa2f7c5ab08ce17ba37dc6fd0df61b624d3c3c700e52666035856c8ce301944cc86708cdf1ba433749a5832613640df466b8db619aa4d1c6630c571b6c31546338dd618ca312c6250bdd26862ca86250db1267e0168052933b1bac33846318c721ba431846218d26019431086428c7b18f4032499b80ca0d3c31e868d8db61a324c7c3c100e5187630e80648c9b1b6c326461d8c3a18fa324c6e90c91196e032898f0c4d193e368865a8c3b187432780d0828b051406846578dd6195a344c6e90d112666375863a932f0c0417749958cbe05b2336c6490dd2189a322c6eb0c89187e30f866c93271bfc364c6f10d91264633680650c3e19020dec24703fd06d60da800f0379263e3748638931b168c2f689530b791bb62f686258df6189437685d492ab168c4aa498b80de0bba4c4c1a10346164a311c6230dc91b662d186d88c2f185c35083da930f058c177898580e211da308c5b30b36184414f85c69307067400c498182d20bda36cc5cb0bdd17062ca85c08aff1b642bf46ad8dc61ab215cc2b7057209d40fe497f8b26004c00a84be92fb091c0fd497b848a07f24bcc2b7057606644bbc24703f925d616082ba92e718344b8c2c50bc9139e368864e89bb137427385928d87175436186e30de506760cd819d0b2525be1e9807292db11741d4496b8b6217224b4c015019d1ac637486b092cf166c2d785c692cb0c2413349638dd21a82249c2430add122e249848b0bc91a062ea82f50dde1bc43404961849207fa4afc19f03f525762ca85bf0986256e36f86c18de21b024acc0af017204ca4abc3e307d601ca4aac5bf0bda254e36e89518dfa1bea1fbc421083e1f321fac3f507ee00622dec5950b79) (ReplayFast.packedGroup 6 0x1ed61618457070a045c197843f0b220adc1d2813502f62bb2381c4670e050e2e2cc8a7a82f7012c0bd8134865f11641618b50865b0cb419742018f6a2d5c34f870504020b0c08b81350716006421f8137034a162406b80ed052d1ed6009801516a90e7e1cf86f48e2f1c643da871708921c723dac44b08a21ed238cc44d088e113c38c45d582d217525c7c2e70b6e18125c6c32707920e42518c5ab0c49130e36184c2818f0fd42068321018e0062304ca31093d16be30485ae971708f41014b89848e2e1e0ad82ee970b0f9c0394b838b36183c2f24a4f8a6e293a530c6df0d5629825c0c1a7033213325b8cb710e012dbe2e58b6e96ff153c3f247d58a9e1f525bec54f0f0d2dee4a885ee96f300d40dc4b7785f21a0c2df4011802206e25bac25f04492c3e37d85c08e0717bc3818b0e94d3169c5344b738bde1e325b8c6e113511dc62ca85990ee12dbe36686df13512db62e586cd0dbe2baa5b5c23d04cd2da636f85bc96cf067c12282028b5f16bc3024b6582a2062a5b1c1990371147e2e685370a3d2d863c3854f0f21147e255851e935726ac2e147538b9e17343a94b5f8b9617343c64b5d8f0614dc3c54a33806a28ca4f0c07913c119c60a3867095e3020c59d45058a0a2bc2591c08516452d6e03f816c95870f1456149d18466274251bc3bd146d2cd62a38b34861700941854b598292043a5a9c53715dd12360ab848c9573090455c4a45804629124e1c23313851b6e04386da93af0ed44eb49a5846a26924e3c01d138d1b562ca86d4969711645a94b4788aa2d2a59cc03516712c860118b2095cf151c5734ac581222b12320c0770c8129d63068b468b03150c53a44df89be16024afc24512bd1a7e5a78b5700ad0e7e34f839e94d70c841c842018722005c1968a6b04012d5e007801116ab07f4038839096a7045c2204b51822e10fc2c882ba969f01a403581fd002e0e425a6c3d3049201ca5a5c117166d2d261378292968f0b7457e4b45802600340dc4b43895e150c2664af983262be25a0c60b0c09200e40187f30a7a1f1a401c5390a6e1f0a2d6c5ad0b4e16ac4014b3f8b7212b427b4b3d8576083c4bc4b3b89060f7251fc08b147d2ce610784c9036f06640db4b3787e610fa4bdc4b900311c160cf897a8ad31c140d6870e8acf159c0388568966b07c410e4b3382fa0b1c30683128b03161c2c0858d13122cc611f81c6965f08b4596c08912c52cae0178052965314f42604af18b4a12a457885be88c7118c09c4b23824e2c8a593c12b00a9254e2f589530b8107860f0867715912c9649b89230a3223b2591c20d00812c86093807900850c2e1068044860f0c2c18346238c46170a58fc5a70b812c7637d89a89637045c13782b69633072c4634669895a133227fc6970cd113ee27f858709f52c5e2d185ea962b0e2429546d985a21b62589c2c305dd2c4618e837c961f111c24344c58a7e1312586c5490bc92c2e1f883fe905f07240e5882e9613247426c8936960f11642f24b05839e072c45f44fd895a13f2581c1cf11f12c0605b80ad02652bfe16082b695fb16dc301432f865e164a57dc3210066006257cc231037d2bde0968a82830306042e14af5879a148c197839095e70dec2204a8f857e2a3a578c6df0d8213024b8c61312e12bbe25584c095b716dc16e8ada95db05545524aeb8b4616f2542c44715092ba62f085df026a04cc015805695cf12bc0f5852c95cb0b242a5805104412b8e199834300312b862138a7880b300bc02c4adf91a2236c28c88e4885f10bc2e344c5835a1312553caa7090d2b7635783fe94c7118c1d4451d817a111c2ca84230dea186c3578a6283bf077c28e4adb8c1a181226dc4db0b251b1637986c509812b662e786cc938b007401c89c50c812b5e0be831294f729ec1ff4ad5848a067c0e34ad3847e2b1a568c02f00ad2b3e0d281a70b252b362ee85d704ea2b2e2c981a705752b2611486fc958f065c0e34ac594fa0b2402a4ac388ee2b0603383ec876f0edc35e4abf83b6238a55ec08f0422015a55dc15b056204722f6c5a90bd92ae604c8ab782aa01ca55ac0991567055c0394ab1847a0992557c23d041e2ab60cc81fa8df71bec36e495b92b616fa555c09b011a214a554c01d0732010a4eac9d507b52a9e35d86f4954b091c0394aa38146029c41f448d891a04c40c546198c3218a2550c2090326078254fc035153b13240dc4a9b806a00620c8c1910416078254cc60b0c012a5e2dc8592952b08a40c8820703c52a4e1de84d1069d2a46158897c84d3023c02b426384d201a41314a8f85ae09bc15a4a8d8f1e2a2e285878295130c6450a84a4950f12a42614a8587e22a12381c6bb0e052a1620e85ef08021ab43804a8381560472540c3d30add29fe04883ec94fb024402b4a7b8d5e1bd253cc45507e610322bec6ab0d8213042be83fe94ef0b44154451f8de61b2c28f4a69883e29a42004a75895e14aa539c183062529c616682b694df115c1c4843c94db1164535c117087d29a635786e50b81299e2d185c094cb091c1774a638dc210042bb85c0896312cc258801894c3108c1ff4a5f87e610f20c0c68305ed05d60c0817500e52976064840c94b7107c5284a5983e214b252bc9ab0b7929560f882b494a706640fe4a5193561702527c4ab0a3d29360468072949700340d94a4988ae)) (q (ReplayFast.packedGroup 6 0x1dc614b80b50b251db63af82928e531ca4494476b895e14c44e484cc8ebf09c43af46f7805e1bda381c0d301f91b0e38186c2826f04dc296475f84e600623aec24d038d1d362d189528e8f237c46481cb10691cee08a84428e5324b42f489108e0b111c22487ba8e0707540e488288dff20e448181cf11c51bd606a80fc8de7014453146ed8b220a4a36bc17f09391b2e48988ff05e622b2361c8d3160a20b2356c45f170518fe05680af0b2518960aa82ee8b63189446981d3105906c622c843c826f151c25786c3099a06bc01a8531064206c41e682c90b3a116431f85e50c2a1ab422c84af0b3a16c42ae8593003202b458080b7026e10fc0ab8a4c8d5b06c42a384af0a621b0c2668035035e1164190863f079a15bc0368019022a11dc21f469f832619c20d8c4af0a8e14c4164859d08be179434f81af03620c8431f845f0032045435646c38a8e132434f46af87f610fa356c43f092e030c099469f8592088c10e804913ed18fe1fd80188c4b07440ed88288bfb2dc458b45c58cde197a28fca6d1696146e1fc8390896f168c4ad44ab883e1f62200c117088505d624d84a508e605d21f4c5b909f10f962e585cd0fb50f862d586ec85d30f944ff42b985d22e7c15a417b87d20f8403940ed82f6264c0bd85c501da0ae43fa84210802111c25587d088031004255c26f0bf9100613782b902f603b43e883f10f021fdc2e287f50586045c22c82b7059a1c0c5cc8a68857309bc3c084ab057217f4223817b01da0b0c21087d3022e168c5a842b98bfa03b40bd84ab08421e04161811708b20adc16682b90a761cec3a38a8517321c0a15cc2c3022e0adc17282e3059a1e0415c83ef05761164076817b095610842ca85cd0dea1b0c3578401017a04cc34f81650a3e2d2a255c0ed0f7a05ee137817a880b12dc4bd417b82f61de40bd872b0956146c2d184048a3705ec3c0877e895705ec2e2877c880b12ac29b84048403168c58741f3888e1dba0bdc5fd0402179c0f982c3022e116415c82b70b12163416682e305ca05ec39484210e062e643b8417b8586045c15d870503ba0adc16684590a7e1894223875d0eda05ec23380730a360e142a6854f088218fc3b546258bce172c2cb86cd0de61b5c37f86cb08ca2dcc5798a4e840317f4100451f88ca2a9a0f9c1170a3e07ca2fec1170a3f0b0c15b859f07e62d1c15c85fd0ebd10162858b5484031e043c681f30f021f7c21184470586045c15d81dd08b216542e685370c36147c356837b08862d2c1f78465176107ce2e280ed0ff217143f681f30f02164415c41f3822e0b0c15d8977001e0adc16685c50e9a165c3c0880914f6111c30d86ad08b2202c0f982011752119405e86250aee10120f9c5c50f021d341618117056e0aec4bb880b034e1c14166897908b2165c0bd82e503e60e145a5846514611d3629f85370e9929ee2e287dc932703b43f047bd8b8a1fe20f0c22903c11e061618b9a88c709bc5bd8b48809f013c23145f196fe1fba2e2c5c50ef5146e28d89930be11cb63968b948a3712ac28d475f959625da2e2c75f0b8a045c07682c3057216441f983f912ee003c1a5420188b2045c10084408573116408b82c314da110c15c8ba68d871f4c2d58a7a8b5316a431245ef8b9a1b0a2e2c75f067203b45af87bd0f021da43968599088e1b3437f80ed0f0a045c16185ef0b891ef61618117067210c4076826f0b660a844bb85c90b8e2b345ae850307de1e2c3b78447083a2b723b8ca850e61171608b82c3149229b41c282b908ed14761ef8b84865f0cac1a940ed8a3a1d7c3b881170586147422c832f067609bc2d989770f7a003c2ec8ae9175203b42e24bb188022e645534b9d854217225c9cba708851dc6288851c8ebf0b9c5c9451d8f1e0b0c08b8b970a391d7622484470eb914763af8b9d0586045c19d877108b20cbc2328b5f0f8e1dbc28e8b5f0ede111c2118aa695d30b0c15c8ae90ecf01ac23b475f973a0cec3bc85cd0ece1d7c22687710f8e1eda5d7c6cd0dfe17aa28ec1650a3a04ca404c5cb0b9a20225d6c3cb07212eae22687be865f045c22c832f0881296e22487b88f6f169c52d473d88ca181239ac7350a8214e439e47358f6e14ec39a4ba9826604dc0468056952f15dc1c547bd975225e426647418b3a12b454b47378e8214e429d87368e831ef42a087408c47188c2014ba98b1e12cc4bb41f3835207cc0394b9d88c20fcc5a3811708860f2c5ce4ba7879611da5d2c5090f0d26ae2ca89aa84ef0adc13ac27504ee00625d1c4b303512e8611e81fc973f09243014b9d868a29aa3e3c7c70a7214ec39c4b5781922d5a15cc06d02c60ae25c9c5b304de0b0c5c94b9b822e2e5a34fc459026e04cc34f838514992e6605e816502652e5e13782e7056d29c613782e705691ed6218896a8bdf164453885ee865f116419787b504012e4e15a870517251f1e3e385410e952e563f9853f0e95014e015805297270a845a44b918b7212e42c94b7b8e0a0ad24bbc2bb12ee0ada528c59514a12dde46e81cf1065295e2ca8a5695df05a45bb470d88521032385c70b0ebe1144386470b8892112c385470f8ec2114438742bd84de0af24adc53712b62bba56ecaef0d8f2b7436346c38d862bba5abc17d02712d560d6895c8e5b14dc29d872c96a30adc2e082cd16f61b7253dc4670c49) (q (ReplayFast.packedGroup 6 0xa0c1408845109a08dc601c1410d792ff6107826297f3050411686bc93e708cc31e403b8076039c60180e981c2212a073c0e9109500ee073803a8edb08ac118884913e6211a247c3c70bfe123c23b403b81be00ec5fe8852807703941d783ad0766213c428885b064e2d545fc85b909ea00ec3b64c038756203c410810505060a1c13e884517fa074c4298859075e0ecc427885b09c60cba5fecbfd013a025c4248821020a30061418bff839e21125fec0d517ce20840828283108a2ff41aa884e97fb0eac1de885b00e6090c5fdc1cf10912fe61d883b310ae216c01e896e97c3072c54dc84b050621124d9c325153518860a5862083430d3c26a88588273067c0cb821b10a60ebc10288111082021c4d982c50446177c09c81a1146f0bfc42541a1833e211c0d0818d0026213415a8a370466047431d8be1107d26ce0cf81971366086a5fbc08907b928de0a0814b146d2fd6141884a97e709fc4254bf186b6213a5f7c0b115752fb6420881181ea212a1cfc1d1039e2164410839f06ee214a1cfc4d9077a02240e78821109603ec07a885510822cec352868d069e0c741cf841110a2204442b4beb90aa03ec4254a6b874229aa5f4c43910a128de41e80df108119fe420813d028619fc42b4811827a19fe21c883e873f0c74428831b146e21641178089075e190c37e86170d5219fc33b839307ba0e7c2a88553099e1364422881110ae10d45198843152a2cbe56a8846902302241ee847b0db617a442a8841109a03dc1258821101b2b1c0ea8842873f112418e880d102214e41cf4a37845e02241d781db03a22084425884501ea09fc420884d02822fa4549831b063a190c597861710a219fc23f8393146e215c28a8bac97d3076c410884b01ea21040e8884504fe21340a08089045e0ebc3104be781ca212a270c2170ded136e27084da97cb0b24024813894bb103452e8a828efb11643be4acb87a22b2a5f1c59d14052b2e56584f5002e0d4a59dc3af16752f864ce89c293b3276436949c580ee27125efc02b019d2f7601980ce977f020c5df48cd87a20d4a41cc9b507b5209656a8ad3044507360e688cd11c6072c41c41cd97ba074c0e6882497bb22e40ec882897b705e424f46ff8b621bfa5ecc0b702392f5e119861c8bab112c2ea4bd58a062f3a5e9c47717a3114c2214bcf8b6610c45ce4bcd824605b24cdc07d13352f2e346834e97931a4c5cc4bc78b9a14e422886cc96db2db421e4bc58032046c13b4bc38446023c02a44df95aa137c2964bc1879a25a25dfc03914432884317472b8eea06b43954bbd8306127a5ddc3a7148d12a625486c48bdf14dc2f74bb987d62ede0c384a496d3151c25a852c8d03173c340457d8afa2da24bac1ed12e92ed62a484cc94d30f4c5344b4b87122d2a5d9c3d30796290a15bc15d056d2ec62da855909f105be23f816e974f02041148064973f049c0118079008215045904993804e264a53ec02d14f927761e989dc973702ac057843e8ddb16243764b998282021c32149038ace15ac1e98604917f092410147ff8ffe233448181c911c51ffe3ff81d7039a234a3ffc8bf03a222e23fcc60d05c21812285c7f90a12142c3f847f98ff2141c3ff4b95804200e25c2c01d00812e0e053810a97030b1c09a4b7f959e07ea5bdc15b056228ba5bac31d076a0d3a5b9c01d00712dc6213829d020929ae1e08a6a96db057408e49bb827e26ec06849a1810e26824d9c09513652d561e4832706a52d4612189e509252d1e1908bac95d7150c5754b37877e155a524c38914912816229846f087d06ee01a8a0503752cd61d683da9647070c0d94b178bb21332587c42d0dad2c162ca845116dd2c0601a880a94ff0e8c53f4a67883e2954533499782aa265a4bdc01f014a048403f810b12f600e2579c27b050a0cba0ffc0a5027a042a0d3c1ff03f6069c295430588fa050c5ad42fd860a0bf42f249db8a4e276a575c4af0a592ba622a8b368e7b0b3439e4ae18c3e06fa52ec46114b92b7629383908e1b1184064870c906320a426c8830959b11345854a558dbe1aac58542c18582295252cc54714b12b2e27a875c954f008c59149d1828e2742200c45908010c2e1608b3480f701ec185448d811a1232522c07914891abe22c86ae835f15240d747a38b961e8a217c5b30c1e0a842174a858052260a53dc25f04ba01ca531c60b08a6298a536c5b50aca180a534c24315690b8617082df00e5298e23784a0890f05a422584868df71bec5754a4f80922dd24ccc0691331292e45682649483034c14b4a318b12162c05d49938116015a4bdc6570c5125e6279859292a70b1c0c18a4091cf058c17741af896606bc26648bd9702080a433c019022609da430c0c915c11e8e2e785cd0f451f062ee81388e0b1c143e7844d0f810ade0b182b6840f081c473886d04162302103c861040e0834433486190c2082445e42a785a20a9a357c1150d5d09860388260915b08f4121852c8ed712bc26680350ed509860358260905b004c525480b86420062404c59516d91fde12382028feb14640f14137895e04da3edc83511fe073c46f47d3852603a414d47d18496071a3dec24f0ae11dfe22c877e8f77244c49785e912651dfe1fd81150efe1e365d684428eff116421f811500311df6088843e8ef316e43af85928d871b0c4128b051171) (ReplayFast.packedGroup 6 0x2cdc28a81e681cb07f400a89d3109e212c5fa884509b202c441f800b028e18f4315868d01ca2a8c41041fd877a0ee460641a190b602c407d81a10b0e16d40f381fd07560efc1d9885710a6255c23b41fd8a2a133c42d883f028e0b340058015001a004c37e80650d6e193c33285570bd2215c0fe83cb176614cc2f0854704ee07ea0fec147014203ec039847708f2061c087884105a205c20f3c0b1107e051c1668bf5108a02cc0098063108e064c15281fd1386212c10280e51042072c41688428343216c058883f028e0b345fa8845016a02cc00580a10026203c2c984b500c6211c0c982a503fa079c28c8851040606840324203802a03ec1d583b30722147442941fd814219d40d0c64f021d018e1018aff03f9002e031885b0016203c13981a100bb0fec02e41a18016089c00981c680c708ec4268bf30015017627689788017089c00a800d01f6211411b822b0462213442488470016301c410805d04ea0ac41558063167a063e0e5884280c721141188847046e213402e82b1001608e442d806310ae0fec5e94063908a08c4423823910b6149c4288515046e213402e82b1107e0a8c115884901f6089c0058c0710422ae4420806301422d6432c865d0c561a741c18005136d0176422822b109203ec113800b046e21340398231108e08e442d80150026203c101897d04be299413985ff187a156442b80b5119a259441e400b908a1db44298231108e08ac4248237109a08e442d805d044e028400980fb101e0f4c42b86b90016265c177820304e6210417882ff0a4a11fc3b8828f137620f2005c23910b60f3442883d1109e0c741e988570462211c1158849046e213403180a1002a0034151827505620aac41f8b590cb21974346869d0706145459e8843031e002c010882106e6068235cc23910b60f3442883d1109e0c741e988570eda214c11888470456212411b884d00c6018411380a10026179c2af81fd0406083c15182b1108620fc0c78b590cb2197400586b9004211ac410847f17d91db611c885b01f60f1c3b64c3d8bf614942c94c3b829e0a044264c39802e0d4c466885b187221141ac8197108621641ad81d9104130e61e78857027608e41ac885903a620844088841186f050c4e64c358a9a12e42dc81c306b213e2597c5130a1621624fec3b3077a214c4fe884e9597090c039826707a62b6a406c849049a076c42c84e510191a4e0a5813b0d2630d4313862b0d12192406880091866216c565884f075e1b4c4f984cf165d30d609d80388d27052c09d80050002008406888430ca619345698693099e1b4c42784f510b630ce1d9823b0c7930c631386bd109630be426814b107a0504616c0e11081306e1e880fb13b3090c60349a78486269a4dbc07f007113ee1a6854d06d613ea11ac235029e050c4268841146e26da11ac3bd046a30b44ec84d9108a306c20c883c93b308d41de813b0c861a4c35e862713b130b609d86430d261af431384cf13b11fd611a87f4853f133c6168845047e099c13282c5104a1524289829f109530b607d84d910b60f4c615c24300e530a607d8227045e301c4244be197c22082613c35910b1303e35486da82bf0d64427413b8106021c0af40fb8276213c07d835b104103ee09d884f01f621145f0c3590aab074c42c413b81f6211409d883d02c2215c2aa8821082221540e9836f10b12a8e01c8005069d155609d883d02c2215c1b8841110a904ee2aa8853075e03ec422813b17c22104043841910ae058c0ae884d154608dc30e4be182ae106442b4af397ce20822aacc290aaa28461b588588aab03ec0e9884489df2b3c1014081810a02040afc841102220820a8c4e9038d03ee07d883d17ce054207dc151109603ec42a835b082e213a0a8c13b00da20840af8ac715aa210c508884703aa2f8442d8235109220f44258c2d04fe28a457988531082303c0418151184d057e2778859104204ec26784e509d2216c42783bd185620f40af816102a6213442b8841047617a403f8554985713bc42c84e912ca215c0b18157185530b6410884b03aa212418482ff18572bcc42049658832213a277c82100ce01b40ed884b10920a0c41e84ef12ca2102614c36d1041284642181d903aa21645088848984b0ef41d9884f06ba214a579c4ef10b2208403f884d00de203c612884303aa21244258a1110b630a442784e915e52846037806700da139450d82670ad62b541628a10985304ec11d83bd0832215c0ae8c2795461872612c4ef10b22abe0cb8a9e89df208440784ef10b62abc0ec88431096065c569828504f613b42c983fb13652abe557882089df20842778aaf83b62122277c82100fe2abc41f815d10ae203c0ec88431096065c20c8ad3050a09ec42784ef0b2602e44d94c23841e0992557caaf184a213c1de8c22984b2abc61183b306aa214a611c0a702761872557c821046a08ec1178847109a212455781d910852abe1728aae98432fcc4264c1f845a08ec424885b013a0f1c4f540f9882e034442a813f01f2210260ec14b13e52826504884a98372b4c5f08842983302645034c1786ce216260ac2f302e1304e152810e982304fc41e8141051a2132607c3ad075e30364288b55109d302e429809706be20840ed885897a7058c2ff852717a53026267856e980f02540394c05908200ec01b8075020a)))) (q (q (ReplayFast.packedGroup 6 0x39411c81cb1086212c18482ff108221340a08351108e30c44f9868d1545057e0388a0881cb057c4fb885b01ca080c422415f81ca21140df8859031e286c42d84d902bd063e0df885902be06fc07288451422214c10284cf10b200f441084d9075e0a7c42d81d7165e0764423820f031d076642b813b0462064c51b884d0b5e053c2b386fd0a2a1bc20ebc1bf10b200f441081cb0992210a072c4cf037e216411f8ad315aa03944298a2904ca0b141118549165e0dd430840e5899e06fc42c8ad5108e03ec0eb885b047e01cc072884f007a208411a829f10ad075e11f8a1b1596099c16288250a8e159a072c23f007a20840a880e4837f00f4410800b101e074c0ec88451086212c0cb8285076d04e64c481c6807b04e426781d7007a09dc424403d86ca075c09c84cf007a213c0df885b01f60ebc1cf824d00e60f340fe88510d4a098618e8bca83af04e40df885b06e62164005880f012a2124130884509e6075c421884b032e0ede13d89b284c30dcc1db885882730dcc42c8139108a09841dbc06900d60682130c03d109e0dcc42c8139108a13540df885b1022210407d839f04c221221cfc84506e6074442c4277807a213c0df885b1022210407d826180ca090c13b826710a601cc42882f102760ebc1e9831d10ae0d3c0a1847f0d1e19940b84139807a213c0df885b1022210407d824d15aa1d745638c11108e210c1cf8073078e04e44088841037e216c1e3885307a6215c23f813b07560f744e686a704521994424817105e209821cfc37310b202540eb8848807b00f40df885b183621241e8837310b203ec039824d03a221120dfc37310b206fc2688bf0837f06fc1b2c36d10a50d86424884306a308f461142ab845e18f2140c265040a1fd20dfcbeb037e213c09d83bd1022210459d86a50d521a341a7831d0822214442b867f079630a432141bf837e0d440df83c310a6204442083cf10ae11fc3f28365093906fe1b98859001606fc42481d103ae21144218029032e27d20dfcc291022210407d809513de301c4f58847048221140c9884d02820d8442981bf027619ac6194277879a27620fec81110820ebc1e9885708fe2fda0a8cad3108605440ec885882a330e40a84167879e255207cc853109602d6141827f107a1a4c426408182860eda032c09d134d017e07d805f048627ea02fc8211092073c4068844801701944278167107e002c1dd83b517d2215a005c00b108a07f442b8065109e017c04082771092090c11e885b108e136457c84ff073d017e032884f00be20f420b8855001621140fe885702ce20fc05080b5027e052c420884d050210e442d885109b20c7415589f910a61b4c34784e701f2212a155c49100d201c450682df022a2d9205ac05f016a20f2122c99115f1002e0fe885705560914423824d10b6002c11f88490102017c41e824b109a052c321869d073f059c41f8065109e10e44eb88508557017c41e81fd10ae09dc00580a10c3a052c610428187a617fc506427781f601d409d8073078a214a0fec05f107a01944b241e78a4e22fa0b3c10700be09cc087c3fb017503961e1885280cb01941e7885700be20f41d5814d0786214c09d80b58142002c30e406586b62084072884500ca21240ed8c2680cb004c07d8065047e02d2072c35b17c1019602f883d0016028400a80e5048608fc120823d10b6211442688470296019431e813b10a60d7c42c84d315f2187c3288a3481cb017c41e800b014203ec03980750132210409f861c816b27f442d84f5038d019633586f915f1017e02f806510b6090c424824d108a073c579406580ca017c05a80b30016203c0728849047e2114087816717ce20840e9885903ce137442741e7877a18ec09d84fb10a5059e0878065001607f431d8be71096208403f8c2c821f02c441f805f01ca2124120884d047a211c15280650142195c08740e59536073c1cf81d11042305c427406580be01c4058883f027a051c420884d10222ae4125882117fe212202fc05f00c72134140884a80bf02c441f80b30016028400982cd028e017c07280650c9e018c1d583d107a60f34321884f10ae214434e8b59063a0a940b3838280c7017c5fa8845016a02cc407806309b621640d0c0fb03a2074c4248c071041018e032864f00be0394058883f028e0b345fa8845016a02cc05080150026068413b885103ce018c609884684ef005402f88cd109e0394058883f0016051c05980b50342190c34e80650cf60b34009831d04ee018c2b888470bce274213bc5150705079e28a85270d3e211a0d0c1a110ae0eec466884e8343203c466884f03ce0ed4428406580be0394058883f028e02d4059800b101e01940d083af075a213c42884eb16a9068602f80b1107e051c0058bf5108a039403280fb075601cc0d0885710a627ec04b884904bf073c41041e78ad615bc29185f90b2506861d883bb10a6213c04e8c0b1091039607d8075027601cc1e3885280bf02c441f8147059a2fd442280b30016028400980fb10b6039403a813b00e6214c1e183c50782213c42b885109b217a4208885500be1b3c34d8b3713ae059e28a8063108d017e09d8853078a215c02f864f0d6a042c235816701c62102072c85b034202c441f800b028e2fd442281fd0dfa1adc072885703ce080e26c84d3184e213a0f3c5e90016) (ReplayFast.packedGroup 6 0xccc126869c80bb017432683710052065c3788ad503722f3c19f8aeb15c6034c44d8899113a220428c84ab10091cc65e489de80bb017439846f986421be2398c321032e00a43788ad5038e01c40dc86f986762bac1c8405d864200a40cb880b17c61d7c02e46f387660f72326c37106b60db4326894f082e2512326c37106b6065c01481c516622b543e8875d03722b8c050864d1292242c4798939076602240a58bd68c9b19340688417029624f2326c3af0c9a105c48688f7127a022460e41c5838a00a40cb81b9066608dc34e46f18de200a450146f186b62cfa073c60b1682127c073849a82bf057c1e68a588d9f00b40dc46b9830e027a35bc3f70fda10743ee46b58a8e12f40f7852c8d3f17c43f4469d8032071c1fd874080bb01743ae469b8a1a2cfa157c3cd15b9056e0ad82af17b11a4e0d687308d1f107c3b9438f871e114c23684408d0708a431e43a996560ea229fc53f0a7a1ce233fc5b708de2d0233dc1ef035117be2cb85ee8cef143433442f785a20bda33ac7d90a721ee2335c8c911fe072446f463180fa18c217bc2f70d0626a2328c5390ec918c61cc83ad0c6117b64a885ec846f09cc5714233846e08cc468464f95ea10f22c2c58b0b0a164427740cb96da110a062c0c501960062274c13d09d1039e04d80e68c8708ac550461f827a25ea247c163091d186e0438b3a8baf06245b8400d802600322e0c2c7149d16be0e78abe8b5b0ed458843618c260d820fec3eb03f915f604e8a1c8af317fc4ee4571896a2ec22b5c07716e5155e1e08a7e8aab0f344ed41ff824207fa292c5bb0b590a1e30582868a3b115452f4245825e091227fc091177513ee2cc87b689ef0b0c433445d84e61dc2006c00d0efd031e23080c685d3117417444f584e22e42279c08d148d13b60468b2689d700c44c144e980f22f32273c2091709138e0ad8aa485f70bec18185e489bb09242938a5289471124211857c85031834140442f833222fa1e1c5a70846111c52a85c0876f0fcc386427d858e09f21cfc4ad09fa279c27b4375838606a20c7c61308be0b1c544818e86cb16545b7436188be2ef21a8c59d1619039e1e380e6865f1adc2a8432b889a299a18cc50f0f690c460d68782822f0b0c22c811717510c26124856e85ff07e40d442ef8586045c4bb42818502181215ac59513590a7e07c84f884f309e42eb824f02c617fc22c83d302ce255c4ff427992de093c0b185ff08b20a7c15a82c7059a0f4c2a6843702ce184c4e785e50b7228e42c9828904f20c644ee8095013a29ec2a184a508360bbc281842f0f221b443c742ef836a073215ac24f02c617fc22c829f022e0bba155c13f02d90a7e09a8b8116250a1e2da84730ac61802140c60d06260c44534860284fb0a7456b413380de2b02015c135005604ca13bc61b0af2130212fca010f7a0ad2122c08d047300ac02a42358a8a2c52118c453141d083e2bc895c84070b2409941fd830e128a0ecc5731355075e1e58ab283a717642f08310837f16242c8829483431d74296418f8c260b1c539416782c611da0afc54703e214c20a8c389143d04ee19a801881f7152c37940f98b1e161c14940e98762053c35e40e7849e2ada072c085055502d62ed87c080bf021c512403d805e202a01dc5670ade0f34298401b95762a4422c8be48017002c01e88210036211411582370462072c424884d108e210c42582ff17f9006e005803d104203ec5f9884d045a307c07c88488017006c01d884f01ca01ac034800b108a017c1d983ad10b6214419381a1132a216202fc0e5007a2084429809d17f5002e072803d1042002c421805f10a602740ea884880bf00ec42783b10766215c42d84f502cd002e07280690076213c0cb800b007a071c27a885b0766309455580fc807700f41d783bd0776214c42d805f10ad006e01d801b17e6211200dc00b107a039403a803d1042073c4248099108204fc00d4063832e26ca01dc00b107a21340a580e500ea006e01e88210d7a187431380010071002e54d800b02a22122005c06301ca002c427803b00d601a401e882117ea21140e588430036133c26c84d510b6216460484c9165e0dbc15084848037039403a803d1042072c4218099108205040e988591672075c423400b81ce039401e88210016214c555809d020a3004424400b81ca01ac01e8821101e002c42d80e91092026408280b5050e09f4422832f09c61552005c00b01d22122005c03d1042002c072807500d6203c04c8105050e09f4602832f0656189c61a8019003600e2074c03d07ae039412880e9013d0396072813b108a054601e825e829b006419981b8827700f441080e503b6216401e882103aa2abc42140e5807a208442481bf10b2057c0c7885301ca211411f84e902a103960c78853109203ec0a680e507660762072c20303fa211c118818f10a604ec42480e50489080e4258849142e30ba0a6c1fd108e064c118884b031e214c09d884902be01c41d583cf07920f4442b885110b6080c61d814d1079080e37e8677050107f601e882103960d820c7c849037e21641af815f837e28444278853075e04ec0af80fb13d621140c781fd108e099c4fb884b0482216c4268c2f13e619ac4d241fd81f627ba0c7c15f01f627ac422884f031e0766615885a83af27cc3358af8831f0ebc01e88210276)) (q (ReplayFast.packedGroup 6 0x298a294c42d099513f60f681a88997184c4d842e98c26062417444758b6a039a1f5c189020903d61f183eb05c214a423a80f512ad113e08280a90205098613087b908a21c82062c429018a103215bc41f0e6d046608c844f0882164415b444f8232110a202c5cd07ca108c3f543e98fae108c3f34031806200620e1c4530b0e070a1c5c0ab14f10cae237815b16810bb611b838a84c3113c226871a846f15ec1ff41fd880a13e202dc05b067e2a2a0e1c58d08de193c32541b395aa1f7202dcba50656016c0d982eb05da0a1c039846f03f906ce5d28a8b095a140c0d981af07d20cac2db859d046e02ba0d9cba503860fa40d9819715160cac02d82e70a0615c419d87c704c10fa601a81c284c316541fb87530f7a1b3436f8b1e80b72e94195805b08a61bc202dc32b038600d4545859d095a0ccc3af85b70a061f0402d40638ca21e2a02dc32b038600d4545859d095a0ccc3bc87ed07ee1d7c28185b700b6132c19d882d04c606cc03183e904c215c427e8293053615943e3835501c20354039809f00b203b43de87308fdb0a743028b230dd91cc63a986698b4e2942302c2c50501070e0e18ba4897316dc39841c38a062a2c5a1832b0b3a12b45da834306661de43af84b905ce070c02e44b99516167425683430656140c19987790ebe19a42f085d9176a2d0c2db86050b6e140c0578437172e12e229cc7fd0a721f123dec7bd14b61f323dec44717550cae545833f0655128601d8aea86572a2c3b7879106760cac3b2439f873e0da433485df0bb22d0c25287bd09410e7e33485df0bb22d0c252849f06aa0e7a3eec1c7047e08723e7c06900e20fb23e0c1af015d1ef61ab839e84c312b42dc826107d20f4427e41a195aa06823dbc4b30f4b071c07c479f8b9e1e7a16dc29d05b60354148479988421e62381c0c30e05016e1ad805b09f91cde21087ce8e6b108420f87a48e3b1cdc2118734852f107c38e42958b1e161c14b829504c21f4239ec06b00de062a22ac5b705da11d430241bf890e1cf44c041a7858e2d5a088c1bf0271015e57483cb015500ae0b982c708b2044401580571701032e0d3852e81570fcc22a80cb0156110a3dac58d08791ece2f180ca8ecf019c3b344b98972070e0e183e912c206a23bfc59f07e6164a3b9c59f07ea1de23b8c5cf0ead1db6175807284ff0b8c1728072820309fc14681008d9f087436782208de30a1c36386f08c430a743104731885a039a378c42d0c161cc44ab86f081cf114c073474f88a6129424f847112ad031619880c4853f16e41208243053d1d361398a408ac70a74216818e82eb182c22f842d02ea1cc44ab410f822a043a2aec5650ac601ca140c2dd05010d8623384210e99063e0c1818f06c1156e2ad855d00e51d06110819d0d9d1ce62cb86c48e6311d45ed46f988de2b6a140c5b7053a0a02378cbb700e5182622d860b07e629e4502846f0c111b8e441887d03aa208a363c2eb01e904ee1a3813a8d6f282c10e417588be05d234ec5a70569194e305846f171d15de2378a6e82eb182c0ba451b88de281428d844087170e2c2bb8a508a5316d414387f88947113425185750aee1b1c59442bb8a520aea0a8c457071205445bd84408a47114c237858d0b0e10f4291864a8c33063430c40e788de039c3254187830e298a325c46f1531188616e8b328bcb151c2f2461d81322daa1f4c1c307d1185e48d88df09b224ca2a5c2c31635014616480510a960892251c53d0945142622785088b0b050c0b6453191861364467450b846a16345374509883e2c2a255c1d510550fe62c8805d03f20aea197c59305662dfa124c52b0a6209245bf4285848e161205cc0b9175109862598197099907165178440829b1d3c12c87b2808b0eb41cc83d9136a01120a5c087186d03d63058a6c815f164c02ec3fb07f2006202dc37300ba0dc41ad8029032e0a140e28b3115aa071c3e8875d179e01c4113850b0df20ccc19d833f15c61d7c05780f501d60a540a68a3109da0cbc050805b111a09840a586170c3a01f44364261865e1884483405b865e028435b847904c212ac02d83dd0d4a1a8c34686970a122224443831d0b5a2a4c1cc885e8a13052c20b890e895703441978889110e2cb418e888510ba13444cd4261865e192c32986970d522fdc1ee807d10d6219443789d710d102be0cb837300ba07145e7836d0eba2cc42858ae300520ccc3af84c717c61f440e3807115aa0cfc37c822700da0a141b884ab04c2043c07880af17a21adc493426186e62f3c1b8835b021e18fc05785b717a21e3c35b850904c112ae05584aa8c9b107c3d4415582aa062a310c88d1226185e0a580890c2e21d41cc8920865f0ebc1d983ad1285098613088b7116a22c445388b310f60ecc4ef80890c41098632683b304c2225c4498731112909861d98087027e0984484894111e22b2428c832e84c304fc043869d120e24ec47782610d051a7634e873111e91a7609f808713e630dc5cc868d0d52277c1ee894b08f211da326c087127e251c4a681410dc505360a68a30850b065c01481b901a62b8a0a6c197005206e457180b70172131c0a6837106b60db45f1828501ea222c493841712310a1607f82850b2512ae5f18197037203fc263823715c60a1405c8592829b065c01480b1029901760148197037201740cb8029046e) (q (ReplayFast.packedGroup 6 0xc0c0e24265847a0b5c16c81d30a9205dc14e82c7005608745b388bd06e61b0a11ec1770ac60fdc0e98177047a1884292805b0b7a1b7c355805b005605dc31085630f7a1e8c2928a57047f2c2c33a423d951e07b60f684f683a705dc3108563005603b429281858f461f1c3de872282ef00ac0bb823d067e1c5c33b8535030a0b7416b87a3095a14345da866900b6074a11ec33f030a0b7429281770e2e00ac16b805b09261c5c1804185867e05dc1fb818483a71c5c15b871d06c906261b984cc830b00ac0c281890cee1784140418994ea16dc306829d12060934149874d04e22b8a0c2c29d005606140c484ad0a1a19dc18a835703a61a6c11f89e90ad906260c281770e2e0a740bb802b00b6062411e830d04ba1edc18a423d83120a7415f8a8f047a2b5416d86ed01f20a4418a80e313d209941898477169e176c21e4189853a0c3c0e980e306de0a520c2c1770e2e016c0c2850d0cee207c29a89aa830b05dc38b802b00b616540c281890f4614942de86df00c61b320c4c29d151e2b5416d829101a606240f68ae2831308f44f48ba1180e306400780cf819e04120c2c177053a1c5c015805b0b2a0c3c0e9818503121e8c29285bd0dbe132c1628a470449132e3e386cc83130a741878a8f15aa0a4406f84aa82ef0cfc0c4802b05ba05dc02d826109270fac1b2868e87d7107c33a4189867e05dc20d818882ef0cfc2168176862b0dbc5da417782ee152433b802b00b6062416b82dd0f460c542d2853909bd0c5613083018f46018c52b4177885a05dc015805b03120b5c16e83010f461f1c130880914ae16842d2879d0f110626309829d03120c4c2f184cb06da1dc41f54177885a124c01581770a920b1418a821d044a2d9c51f84aa82ef00ac02d87c702ee0b5c3d184de80af0e2c53c832100ad0c563098549058a089416b84f30629069e23081a68c971c9c3ef45298f7a26aa186c7a30f8e0c3226fc2611355124e16e817686eb09c41ba430d8a4a295a14ac295099905de0c4829d061d00ae19f852907ee150c33b802b02ee124c2a184af115a0b142ce8459038a25cc36381ef04222b8c08a830c892700ac1628b4306e6150c33b836f043a2b542554177868600ac2a182c50ea619dc56a8b4306e60dbc14e8746805700ac5a1854313d205dc16383730cee0dbc2ce8459160e0c1c306849309be1d1a015c177058e0ccc1a18b4306e6150c33b836f0a5212bc2ce8b0700561cdc30687e708b20d0c571805d022a14fa0bbcb430a8612bc14e81770c961e6239bc2bf0fd905de39b87f9057e2d0c1b985430cee0dbc3fe87eb02ee29d23fecb4306e6150c33b836f095e1ff23fccb4306e6150c33b836f095e1fe400987fd834212aa3fcc34306661fb45a183730a8619dc1b78ae305021faa3f6c2d7151e07e45e24737853a2d0c1b985430cee0dbc257830f05b20b5c16e87370fd712bc2a187e78956257c3eec1c10d8d14a65a1845306d614a23eac5b90efd1f0e1b787c28f7311241b2479d8a1a0e7a27bc343066613da24dc36b06de126a2a0c72f0a821d923ccc37306de04143b8c44f17b91ade1b2877083ab232441a81d511fd05de0bb81850abd08de11b86cc8c472b540e086b687e30fc4311413783de04da3cbc2ff15c51cfe4df873e894312bc5a1854306de0dcc13184ab15aa0684223c1c109410aa615484468f2b173c3ce41a9896206a40574793896202ba2b0c7cf1451157e2b0855f00e509a601682688e4b1ee42a0873e85bf183416f8a6c8e470fdc52845598e4a10743914187850e061c2ac801482f705ec4b6474f849e1d3a0bcc5dd085a1f540bc46cb82ce1b2a2bbc5870b1215dc3a7460392c206f430141f583ea01ca3a7cb8711ce10fa0bcc07302f21d3a2bbc24f048e14b2261c5750985148e20f879889471e5c226879c82a311bc291857702a2128a223c795088e1e4a254c5970951142e232854d0a151f5e1c383d48fab10b42f185dd17711f0e1b584a48f831e34223869e8f1b1f7c3ea87d88ed7172c5d7475397860872307c60f0b8d130e2cb84c2880b172c202473783f61b1a398c3cb0a5d14fe5c9843e861b176c1868b8089ab14fc3a285410f85116e22d897089a71cc426984d5123d1cc646c84d111c91b1e01d852c8c970264525451b897614b2255c4ab105e209c0e788c08957235425588ba841722e4431820b11a1002e00f801d00150d4603f8170838b11641a840e78b6e039a00ac4550b6e114c329846f0c9607141e683910a36005408e42878b6e192a0c3c455050e1b1c0bd818700e51bce379832108850fa62d285a307d11b8629e836484ef16fc36f86e10d8209da327c3f10c9d1c9e22687c88a7714ec397471b8dbe16543898bc70ec91bce1f9878d15d11bc61118b8b0449128e2c48b40853f06b4393423f847e0a7a211c4230945194604486f289cf01dc273420f8ae6083a2bdc0870af505be043816e8657162c195400d802a003222ac60b08a90a1615682848c9f111c53042778b2e09da2e8c3d317a5083e2e8820e8c7f02145fc405f8286017a2efc3f314b915ee1d78a1282df050c0b742978a861daa09bc547026d02ae210829680af02ac1c8806f1506015a195c591065628121f2c41f07c902e62ef85930c7e02e2015c067005515c62ec85dd043915965b0878a84d3085c13440f581ea) (ReplayFast.packedGroup 6 0x13e45218363018d02ee01580590ac602be05787650e161b8205cc77b08461dba057c0b90b3e02bc3c5871b135102e613086e10ec902be2a3845a80b300343c14049841e130c15a402b8f2200ac397805b13521b7c36084c4805700343fd805b001a012402c84d500561d843dc877480b3003402d85a30b96135438782b48093016c00684d506ca1d8422687688057109c064818f0bae264c0788952801b003401585490ced00ae00684ad005616741a4833707e61de2015c02b001a16e42568049068619dc2ec85e10172003405780490f8e00ac2dc805b00b203b405d87050b46061205dc365056d02be024800d005616e425683430cee17642f080af017302ec30180b8817709bc07682b902e902be00680490f8e00ac2dc805b0b861b7c02c80ed0f7a046a02cc50d02fe0e7a015c0490f8e00ac20d805907ee11d4006405980921f1c02d826102021b7c2d385be8057003433b85d90b7200ac02d80d502ee170c36f86e50dce061c35586bb0d0a0bb44d585cd015e1e9a024c00d0a8619da006c33f02260d0c199802b01fa03842a48059059203d408b875f0b6e05e400684b30962034c14d82eb0fee088c10e804904cd003607a85b70b3a0d0c199802b01fa03842a480590592016c05d85c3022e1d7c2c983ef03120c540bc86e70d0a1b7c3558679001a11643c981a903d20774255874704a2099c30e821117ca04d405e80db020e100c14d867501ce0b344d582f50551045e1a183330b6e15242ce84af0ebe164c0bc867b00b903f602c80e1059203d417381ed14e103d602c802b01c20b242dd80bb0c2a0712070c33f01760fdc070805b0b861b7c35580bb00b21e040c187bd0b2a26ac07e879481c302ec02c802b00b603d4076811701c21f0438286d50e6a0b4429141178f461f1c29440f581ea044e1fb80bb80b202ec09b817f050e19fc53182eb147902ee02c8861026e01641a1811700b206cc089813700560fac02d85250b7e1b744a880bb0f46106c0df8465033e0ad20d9c02b036604dc3d187c70226106c02c805b0a4a0ad40e984650dae05fc1a181bf06da1c0c25841d38a4a16fc36e8951033d06fe0bf845f037d06ce09b811300b2016c20d81b308ca1b5c1f1851e837f1b5c24f836b162d06ce29285bf0dbe1f1c2a582cd163a192c08041798c4606ca08bc00d0961044e09b81130f46016c0ea85c30dbe1aac11f89aa822704dc02c802b00b6045c05dc2c308be05fc05d854904de0d0c57184b10c4613f205dc2c304de044c06180d312b202ea08bc26f0a960bbc16682e505c6003c4ab8117017a10b436b846504020fc43ef404580fa011209bcb4300b2117c0bf81370c161f0a09bc05902fe2d0c015805b0a4a21840e985bf0dba254409b817906d62c3c232819f8946192c36c864c82f3106c02c8b4306e60ccc1a18703033e006209bc05900b605fc29285bf0dbe074c20d8b430b2a04dc1b9833306861c0c00c8179033f12bc2a1826f033d04de015805902fe074c20d8b430a8204dc0df41d3805601640bf8b43094204dc0e941d58ede11343b2419f8f2e067c3ee41d386de06fe1b9870315c5046e2ca811b10121e7c36641838ba62c2c3924059867e016208dc59501fa1b7c2de8573152d03f6355823680b3016c07e811b00b205dc33a869d0b9a1f620bbc0150e2d039e2e785cd0f3502be3e581bf0e3d016608d80fd00b2108420d80e70f99016608d802b00b2152407e85a70f52016c2e186e70d0a1b9435d84af168616dc2ce872109721f341b78aef037e09442ee833306860dcc3af80af0c4612aa08dc0fd023605dc031878b0b9a13ea0bbc0150e31046e07e805b1686046c22287190c1611bc24d411b883e29542e140fd8ede107c3b7852500b616fc36f86ab04c22c2a02cc05900b603f438b87c70d3a17343c540fd81fa016400a40fd80b2016c3e380fd0a4a16fc36f8261020316541f286cc81fb01643e380d580b6098406a40e187d21c7420282b481ab07645af8a5680b3046c2578b430a8601640bb85b703120d0c199836f0ebe03540098bdd07ee0404015826309550356257859d015d016608d8059095e2d0c2a1802b0b3a05dc2db818906860ccc1b582630ebe164c1f7818301aa2b540d0801317ba0fdc015826306de1c5c0ea802b04c6081c02d82830b8603f436f86e702ca1aac34283ff0e7e1cca06ac5b70dda0a6c07080d5013e157a0c1c52b086a181a0bbc11b07ee03d208dc02b04c62d0c1b58543095e062402c859d0d72046c16581770462060a0dec0711315060e1a183330ebe12bc2a1859d08a615dc05781bd0c4a092c1238ba282ef01642a184af03122d0c1b5802b04c61ae40bb811b00b6060a0dec4af0a86004c5ee834306661d7c5a1836b06de06243cc80fd093a1bd4141846d03ea2e8a0c1c5250b2a16fc36f82610a8205e635b86cc823701642a184af03122d0c1b5802b04c61ae408d82e705c609fc36382b1071d046e02c8543095e06245a1836b0056098c35c811b02ef1154305855f15f9046e1a183330ebe150c257811b05fe07e4223411b86860ccc571811b071e2f1415e81f702f103d6250802b805605dc16381d3095a14341a186770b722ed407a80ed030606f405cc375066616743af80b915c5060e2ec827c81eb16e4286818301ea0e7a0e9c33f02ee0b1c0e9823d04ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1a5c319804711b60c741cc837c808f01d40348527037e01ec45c819914a6079c10282b10362011a0dfc39306420aba0d9c143030e153403088dd076201d4409881703521a9435983d907260e641cd839d11b60c84157823307c211aa0c3c8e5030e234c04a88290132229403088dd0db61a940d4c62b0ad5061e03088dd045e19440a586a5114a18ac0498186813b00c446c88e1013a238404688a5011e234c03088dd03522344114814a835300bc047808b00d21b0c1098a53036e132414b409d811e234c03088dd07622fdc04688a500c22374352868d0322023c469806111ba01ac40a822d045e08a446b88e511a2149c1d28391169e005c18d832d042a079c36985fb099e097a018c8e1013a06a446d83270062218c04788d3045e08a447288d1074a0aba018c8e100c223741d880310c6a18dc31586a90312234c04a81868063238404e81a911b60c9c0d98829012a024c46988a5045e08a447288d1055e0e4c03d8b2108ae22e443c8b9b033200c20d9c06111ba0ec403a8a210ad506c6091889e8353018446e83b103521a9431581b111a6023c04a818710c506c61ac85af035b0d6c41441a980c2237403a83d90732218c0478bf711a5027603088dd11c20ec404e8863011e02344698189114a018446e819180be1a820c4c06117ee237204ec8e1013a21fc209818586ae237a04ec06b00d202744528093183220a446983590b5d02c6414801d11a6018446e83b100ea01a41cc804507b2081410486a10d86234437780e9155a227c15888d6813b018446e88e100be01d4313835b16e620a2048c1a711b5018603a8091012e218c414801d00c200e2040c1b711a10186313866f030a239404888630136229440a808100c2050c0a0813d027e238446b889f10fe09e451d8bef054623440c880b1117102060c288e5012e0244431809b114a027446980750312020431486330c5620a4535852711a21a0c2738113034f048c0d0c439113d067e4e2807b040a082445c818f89ba2342040c081064e18a431986270cde061447280971052026c452809110c60274469806707ce29ac157851511a208a42738209023e048c0f2889f0546113c08e418991b606241aa88d88313020446f86270d120614472809b114a027446983b516ea18fc20884cf11ae273c4704081813622940c288e5031e01d41eb809d11a6024443180971052106c040887906ba0622040c62d0cca18a431986271026205c0938aa7148a2c845cf816d02d6139c45c82050892095446884dd0532020446d418f82860504470848f11ad062646c862d0cca0614472809b114a0244431809d11a601d40c483b50226236c247843911ae227c1798a268313189c31f88d7091e238420c80dd10fd061e2b58828830b0274469822f012e20a40488863003a026c4528075102a0d5446c83bd136e189c31f86bd11ae050c09e813f11c2227c43f86c3016302c4145828f136610dc0ce41838d422bc202ec05d0e76006209dc16109e10146028842f15c9036e064813b04e6036a080c5970201015e2a7853700ad05ee08887ac8017002c01c40ab815615620bbc593033a02dc5804175876a18f208cc29f0eb102f601a802f0de1012602d804881730b0c22c8545071202e45a581190b06163424580bc805b00b45628a7d0432122a0b9cad50fba06820a8c07113c904de2d9860e826b0efc1de891c82370f1c2b7411784e625fa089c8d907762382088c2590e8903860ce80e08187030c0c5410f865210f2083c511179d04062cc876881fb07cc3bd40f5835a1cba078c5b30b360444148404b80d215140a8804b071205ea073c26f0581031e2db80c681c32b3c3a940db81a6043a06ac387019503365be878a818f0b9c5a440bd8a8a25b42958a1f00962d3205dc58d09760454524404f819a013a05cc3890801004600b801080b31b4428586fa80af2a1c2f686be802b02bc024400d801a00543c1402b88aa16dc2af860115fa11cc3b640158eca005401580bd01721c2a00ac015005602f432987168057005413780bd04c2114429e805b0e2a26a436f86c10a0a130402c84a70fa90056015805b0f16015c05d80150e1502ee02d85ee80af14f406a80bb018e1c2c2138056817316dc070402b81720814015851500b6039c05e80db04c1039e29e80d50176031c22284510e2a0fcc4d482d105ee1b7c3738b1d0daa19e43428465077e050c4de843f04b6095c083863b054e29dc4ce826d03c5036e38584250c1102e602d80db0b6e02ec05c870b01c3070c195877e817314f405c40db8a7a036c38a869308a2012206dc53d160a1c4a05dc53d04c202ea06ac707160a1d5a015c02b0a7a016c384875108a2031e2e7869c817b14f402d80bb8b2a09dc2ba85730d8902be057878280b31d8c2288710805700ac30682dd00b609f4015860500b102be29e876480b3003402c80af0e16135405cc72f035a0122057c6f900571e4400685bb151a016401584b70f1500ae3b2802b01760164057800d017202f4063854d06c21dea063c59f08c2151c17d830704ba1ad40d382110a5a2da43d240bd8a8e14f42e082c5043a08940f581ef009a0fd405e854d0aaa17f423281b0817b1ee41fa859f0b76031c26784b50ee616e452180bd0b260e3413d828900e605cc18740c795aa144c14e87fe817b1ddc2dc84b50a02) (ReplayFast.packedGroup 6 0x102446f841111c2011e1e283ec808b090c1e68a06806301f441c8042804b038c43f402187660ec44728a6911c1006e1cc83d88007006c012889f0062218c09288790066008400d8025113e00c4431812510f202b40018ae912cd00c60018021004a2ba444f801b023e0234452812110f202b45ef40258036047c03088dd000623841d8802100ce02dc0ad811d11ae0acc0a788d1004a218c045808f011a20a446988a5174e11fc179866506a10096010801b023e056c46b80b700ce047415988d1000623840a7806111ba0ec403a802511a6025441481a913e50096010801b023e02dc033811d056623440ad88d70466000c470814f00c2237403a8251041200c44148093114a11fc0128c148063018446e80210b1e162c2c88815006e007431886c302ee236a00dc01b114a024c04c80308037008400d88d7051621fc00188e10832104c0c288d88037000c470814300c2237423f801b10c601d40b68025800623840a1806111ba11fc1d880750cbe199c35886a908d60f642f385e9073223944cc88db0a4e08cc35e401b80c2237400188e1004201d4047808d11a6229400d828b11ae0bcc116816f01d2197a00dc06111ba000c470808d114a11fc045807510fe0aac331862b0832011c1ac88d88007006c414800306e2237a001c01b1052022c431809511a6008403488a500f6018446e807500ce120c012811f0246069c44f88db01222f641d6804505460acc00181e111a1009600d88290116218c0108069114a01ec03088dd1342199c354809d004a0c7c19088d911b60e642bd409d80c2237403488a5004201ec4d086610c66120c00d88290116218c04a88d300ea2784021809d07320c8446d407b828204fc46b828b10fd009604588630042162c2c88815004a008c45c8879015a2a1200dc069006e01ec0818021006e01a4452835711b2027c04788d300f621fc09f806111ba0ebc03a802f016618ac34188d1034a164403380a911ae03944728285055a174405b8af7003502ce01b80210d86011c0cd8a9c815300dc03488a506ae236404f808f11a6018446e83af0c7e189c1b7804680f700dc03488a50042018446e80750516235c03d8879020a007c1ab803911b2189c1d7809f011e18fc469407b804202cc138826f0516235c03488a500c2237406e8afb11be236c1d6807b023e0e2c5ee407b8282018446e89a10306198c46981a9011e218a034c06b00d22ad44698067149a218c04988290042162c2c8806111ba20542b586270cde01ec1c9839911b60c8421c8bad113e145404e89c7024a21e40568033003213ac0d288b9152a234204ec02100d208141068209117223440cd803504ea07ea03dc56b0c5218cc00e80210b16164403a8069102a271403d8043040a082404888b9023e234444f819b006a087c0fd812504ea0cdc3748878812300842c7858b0b2201a440a820504120cbc4684047905215ac431808f0dfd00c641488d3004216bc361819b153d008602388df013a20a40488863011a229403088dd0906023c469803100ea20540c788d9075e06c4472822f0ca2105c5df86a110fe007c010863f0d7a21e445c88d7027a02a4147889f064a10dc27541b180c223740c788d9075e0244431802f008e237c04e8829011a229404788d3006220542d781830362235a0c1c63f030506c603580670bfe059c4b4857908a6129426d85dd0c2617d421b83f8831f02740488863011e029e1ac86fe8123029c035803100d202444528ab511a6027441489c5040a083410488b911a200d40db84c90b5d04361d688da814f01ac01880690122229455a88d3013a20a4232806111ba01d4409839307320e6c1ce88db168e10e428a889f014e23941d9822f0ad6189c34a86bd0aa615440a385a8814f0e4c018806111ba0e6446d8439113e2d1c28a8435086601ac0348091114a2ad4469809d105220540df8af50a4223442c98229041217e405381b103c9029e40a82a3054a235c17e874e81230274414801d008e237c018806111ba120c4db86290c5a18bc31986650d5213a444f809107320432048c06111ba01d402183d9075a024204ec09d06b6236204ec08b10c6024c452804711be00c403088dd031e0e6446d8439113e048c09e81b303fe042c43c80a7013906ce32e86a90c35063e03088dd012622940458863008e237c2bd86a30c662c8443c80b1882e027606c887e808f0dc4018809d00d601a41ab88d9013e229455a8046813f218c414801d00c223741d7807502ca06a404f86350cb2198c34c86a504a215ac31380b107b213a40c4c399030f227c086c43911b502c603088dd075e01d4409848101620e641ce88db0872227c091813d02d6043435e82cf0d0102c603a80430b5a024204ec08b011e20a446981db06de238a023c36f0dfd00c6018806111ba238423f88a5012620a404c88d308f6237c1b785ae8063018446e88e10062236404e8863008e229404980991052234c00e818711b602c41298044830f024c414809911a6061c03088dd076201d40c483d90d461b0c3198641040a08240c741898132234c049882900d60e4c0df88d106420e4428a8189036306a43394189841208a419081e3152a063445c8b0107f616bc20c8a330297035c43f404780c223740a5818700c223741d881b310520254469822d0452235c46881890d46)) (q (ReplayFast.packedGroup 6 0x2c46d83990065002e1b8882911ba01f4000803f06ae236400586270caa02c4452808d11c21064012408d800201f401f808d001502c646e800110f20244470843903fe227a056c56b011b10e4046889e80630ebc0008879004600c41cc88db00fa120c30d86a70cca05b42748143113e02ae21c88e08123000443c812708fe0242046c00110f2049405286270c521954319810b000221e409280030292051c47088d707962bb455c808c8153047c09384ff10c5027e04f8092814f090c12788d300a6235a04fc0010c3e21e2029c0850c7100b623c802d114a126401bc41111bd00b61dd800110f2000c0a18079024e2634113898f02b2106443f4021800221e423c80a50292049420888df0932229427486610cae042a00dc02f10c50016000887902c2055c0ae887f114a227c09082aa800300dc46f802d000211e4001802111b2001446e84ff10c6014c46d83b5003620a42b580770c4e18b420884170cca238443f83c5092a058445284e9113e2a0c039827f044e300c46b407b86da2372029c00511ba0db4414802d09fe218c01088d90ad618b4332803711be000423c80a6800b008446c8053000a1a92029c02111b200dc46f83af000211e404f882900f6014c43188db0ad618b433280a78822105c470887f0872035c44f84e91149027e01088d9006e237c075861b1149014e0008479010601ec02983d8800b00dc46f802d000211e43158411082e02c4470887f1052035c2b588a5000a218a010c1ad004202761aa88dc80430274431801d063e000423c802107260e6446d83c9171a2efc00183b10766238447284710ab60d4a010c56b0c5e1aa431686650c5218cc03b800108f20f641d883b3075a238447288db0872067c44f88d309d20084452409d805a13fc46e835b1052020c03d86a50c562e5445c899f014d01ee01684ff11ba000c11c800108f2020c0454067874a236c1d6835b06b220a4471808301161a8435e822700f616c201bc42d000100b60338863025e2294096889f027a047c000803706aa00b4049c36d105100b623c807f02da198c332862b005a2e5445c402d8dee0e9c40a84e1042600b446988d102262e9a01bc06710c604bc452812d113e04f408f800108f22374043816d0cce1aa401b88d9075e0f7201bc1ad00ce218c09788a5025a227c09e800108f2047c46e808702da199c35486630c5600dc5ca88b9011609a4053408b87260e9408683d880cf000408f8479003620a403388a501162374048c0770ad6024c31688e10cca1612045c08b113e019c452801b10520004048809986d2237a048c077023e11e4001856b0c5218b4319866502da0c140a088e111ae0f142718a15011b234427388d28117019c452801b1052000423c84e90352198a033c01b0252227c0a581451052189c2b5401b81e6006c46f406182fe2292019c56b00ee288a000c00106d20d5446f88d90116000400180330742019a019c00300020d5446c836d10520da446f88db00660184096841110c623842b583c50c4e1a1c4f885ac80c3056451d841111c2031c278403380c200041b580d7114a0da446f889f006613fc4318123179e02aa019c00300020d5446c836911be104447083c502c201cc23b82eb08b21bb4221400191ba023446f80010906229406b887f011a237c019841711b100ce46e8001011a237c24188a5012223840ab803300060262000c00101ae21fc04888e10002055c019808d11be000c20b88d901330c7c1ac83cf13a619f42da80730aba0b7c06181fc80a70e644314001811a237c000801b86b6036404588d88003237445280870122238404688df1052000400288630ad6024c31786a9034e236c1d6801a800b021c001805304720e4c1d288db075a0f6435286a30c561a5c4db8b95000a22e41bf899f04262b7c469896f0306235a000c82911ba229404888e1023e024c00088628127021c2b586290c5a18cc3328aa909d2061a000c11f1052023446f88dd025a227c09e89a10cc619843158657136e00040854091811a237c46e8091023e024c43f80d91052027404c88a4813b024c0a54099860a025660786668127023420988de8123023446f8091114a035c209887e81230234048887f02ca040c1ad841911b1024646e808d11be11ec06c88290db6050c04386a50d4e064431586650ad62e541a8886304ae22e44cf88d2811b02341ab88d8811b03bc45280dd10fe04fc07988dd010e0ebc20c88e100660dbc046889f011e196431e809311a6024443181231705024e00180e5045a23944b788d6812303cc07788a501ba21fc09f88dd010e0dbc1d7808f0c7a089c03d408f91c60d34414868d0c5615ac01c8863000a1bfc0e686d309a6090c4d7408d905210e40ae88db011a18ac2b588630dfe0734096899e811b0ebc00186a502ea089c03983d311ca1bac50c822f07260e6446888d3157a218a03dc9af0399018603d840911be018446e80030672101c1b983591052236404688630e1a08e2046c56b0c5a18bc33286a90822105c470887f01ae229424184e9031215ea03dc40911be018403d88d901620de2045c41710fd01ee064806111ba000c19c840708160cc4523835b10c620a403e856b0c5e1aa403d8b55119a236c47283990dd501ee062881509e901a61d8847b177d019e1e083ec80c30ce4001835511b2) (q (ReplayFast.packedGroup 6 0x22940be8005114a001c0a9802111b2237c20888e1004620a40008879003e047c00588db063a034c01286ed0012218c095889f014a009c46e8083064600e430c8018804f13c417589f880130014452800702a6002c46d88d9063a0ed400180090ad60f14278862715da17fc3438adf0705009646c88df082223840108829000221e400f811f00060094431800900660f144f84025800a229446c88df08222384005812b091a110a011c00500c1008600288a501be001e46c8005114a21fc0108829000e21fc46c8419082e238446f800110f2007c00588db11b20ed401188dd0106275401c402391b2002c46d8023074e16b443181a90d31008e00288a50922000c023400790fe001c46e88d9082e0262003c3930016236c46c8005114a0e64431802f09da227c00380831052008607b841711bd001e000887911b20014452841711be03dc414801f0cd9001601388d9000e0094431800511ba11fc0a1800110f2000c1ad88290042019c0114027800a00dc003802510c6001446e847f010e050c001837106de023c33186a5004e05b2011c11f148d001e04c8007000a050c000887908fa024c010c01f136e268c5ad4007800202a443c40058016236c00283b5075a027446c40058046239400388d70282008446f88e1000221e400180411052007c03f89b7007e18a4316822d046618cc33288d3169a00c400288630906084437b88dc8083008c472800711ae008447081650002000c02280410466010c5a6404591c200840b28001010e021446e88d300ca010e0b080fe8083238401188e507a6001c46b81410042237c000887900061af432f80410242227c0ae80730486234c1798171090601ea020c1410d7a197c4d0807a806305040008879024e0094522805302d6081446982f10af9008e00388d70282000443c823b0062218c0118079004a00fc0494031800e235c11d8141000221e40188829003e01fc01fc65b136d00c600388d70476008446f807b0282000c0438483173226343548027823e022c5234007804e024c03f800110f2007c47081630006009c1e28aa511a226dc3148633000e218c093804109ce081446982411459001e31486450c4e19bc0008879003e058c00183c5154a234400588db0dee13fc4b78205023e23943fa8007017d009e01088df000221e446e8483004e20a400f8bbe804f008446f88dd000623844b788e506b6236400588db063a009c1b988e2804f2a4c34686a50c35008601088e0804b000443c81270011008600588db06ae236418e83b5000221e4001836906e20dbc46e882911c6021c00f8039011e189c3448649069e134c4b788d7028227cc4688b4d02ba058444f887f014a0342005c00b000221e4010886306ae23640138009024e0494452889f01c60092013c36900150086190800b074a00bc010842906950086005836f005e000c1d2805515a206bc01e802708b20082013c02f00060e9402a83cb0d5d0086005836f00060e9456881af007a000443c80211052007c1b488dd010600e4313802f00aa0c841c886af022a00c2010c3710017002c1ad802111c2009c46f400b804223841bd800a804f104446c40218042218c1d2802680631454164811f086a227c0008003102a080c2f281d702ae125c0f588d10212235c2fb853e804f10d41e580270042218c0008003102a2b44017832108662d1c52382c9081a080c2f2834b03ae055c24b8ae70abe11da016c0df1051009e055802711ba008443188df08f600c4016812b114a050c043809502d900b6010886306f600b400540318042218c1bd800b023e00b61d28a3e804f0084431837b074610e44708027023e28fc0054027887600844318439004e1df427f402780060084431898f09fe0084431843911c20e8c1e0837b02561abc452814306420e440058515044e009c4c98019040a07ac0c686b511a2078c2e280a6804300b4452802111c2068401688a5000221e4093809f001100b61bd802d001623840568828805b0d6c1b688d9000221e40048125113e037c012c87f08721064470402186f6002c0008879024e0db4004400b91be236c00088791052007c005806911b9002e00183c100160e841f6400b87420dac37f81cd06aa09a446c8863005a008444f40098062002c37f800b11a600c44148009006a13244e3820504120202005c031004a08144148009006a000443c800b014a227c051887f0142237403e8023000600cc2b583990c56236c40584390332238446883b1012222940228a2b11ca235c0a78a18801300fc00188b900120814105820d1562234a004c8dd00fa000443c8023008218d4346808d11c6010c00580a310fe002400180df06e20d6c45288df11b2120c4f083af069e05040a184d311ae25bc470408d86e6010e0218025938e20a2005c00110f2008c0058031105200cc2b589c7072618a4102864501820ff40128043037613241bc4025800221e40118025006220a42b586290c8a03041fe89c7040a00cc1c98b8d008600d40dd84c7011a234c10489c911a102362a180031495010e102803f00061b0c558820a80630d6c46e88d90016237c20b887f0062037c45240258016237403e800110f2008c46d8399008618d432380c1000221e401188dd11be236c1cc807d008618dc35483ad083a0f62005c8dd000221e401183711052) (ReplayFast.packedGroup 6 0x1a7a02fc3b100be272a005c00b00530244051400b8156002c497876700fe02640648933005223ac47f808704b2034449080d50a321d2c067809f1262013c2b88ac700ed00a647f8ad500021f6c33581d10052066454e893081ab160405c8ad50fb619ac0148b6281a302ac3b383cb01061b2a05cc52f0a6617642c3804e810b058405c400b8156002c04288008017033c498800b015600dc056807786e61f6a01bc0ab15aa00dc126809f034600ec2ec804e80171194068891b0c2e002c3dd828d08322232005c0cf1262023400585d900ed002e055800b00ef027c027400b8bba2b54005807715a601f2068c0cf06b224c2067c503018d032603f8a80818f027c04540798026003c25d81f90a59006e00d815480a7006c03c40418036014a004c041001100fe01f8008818b006c0de4073803601ca061c01b0299030600d817a817f006c0a840bd803626e205dc137001102e60788008816f041c00440b580361582059c01b0e7902c618c8008815f2f3c00440ad80362d42055c485001102a600d8b86814f006c2fa40a58036261a051c96b001102862188008813f16cc004409d8036062a04cc01b04cd025600d87b08127006c3d740918a1e0022047c01b04c50236288800881171724004404f8b8e0022025c01b0f5500ae15080088047002421884850f22002400d8431090a012c287802b118e013c011892d0ace2d442a388fd0392022c000404f8012006c02585110056023446340238012012c287802b019a153421884850d6a008c004804b0a1e1f440e3804f00fe1ca2045c037034605ca025c08b125500ae00483190012022c4958511005616cc0478929006a10dc025408f8012006c2188927011624ac2888011082224641b3835300e205445638b7711f9022e5ea800880570024218803f0012006c288802b118e022c046c263023223f407a8110811700ac045802380020dcc011408b801200ac2188319011601dc2ee85b30b8d022e0048431090a0c642a385670aca24b203bc01b02f100ae004851100222d140da8035005600640c68199032e23a41b98009003608142188485114220cc5bb88fd1372085c4e08873122201dc00e89c313c600e2027c04f0011002e00d81b50016053413188c081030204062408780361d6a042c4670fc9006e00d800880af1fa43f780570fc1020e03f81d681030d041fa407f80da261203ec6cf032e15c203dc58d0b1e0aec2214063801e02f2018c5450061016e02d806280f31cac08c85d50ad1015e283805680e70ac45c4406980921fc2028c26f00a1014e3a482590f5d012e02981b8805f012c017406780960382032c04b022d018e025813880c3012c124405d809613ba02dc04b0ef10166025845c80ab012c567405380960672028c04b0b2500562a380e703e200544b78730809f10ac09b404b8b360022024c7f30a9e1fea020c04101d9011e0da86c2808b113c067404387a619f2020c2c30d5900fe2d98b9c806f13943ae4033827a050c451403180e20352017c741043900b628184a88057006413a8974804f03d43a2402591f2243c17988a880472c64419402184b21d0a00fc5f10fc5006e2188610801300243c7401584fe039a006c1cb0a61002e3498784801300243c585cd0016018c02d800d0ede1d94226869c80170cec3c185a70016002600f877b003600543ad800d0ede107c58f86df0d562b343b2805b01721d54010879100121154025802a80430b4402c401f801a0f0c3b7401b801a1dbc20f8b1f0dbe1aac2848712802b00343b7841f163e1b7c355801501fa2c2a00ac00d0ede107c58f86df0d562b341748764801b0ce43b2801b0ef611241db800d0356016c19f80150f05006e19c833f0f0602bc43087650e26003422881ab0091002e3c5805b12b500262ca85e70c1618343bd875b0016108402d85c30dbe1b9437386bb0d0a0024389844b02d2121c0c0848905f211940a7822d0762022437e831705aa2b641f98a6f068a2d72004c60b0ef6002c210805b0b6e0022005c60b07ee1dbc3bd805b0c9e170a004c60d0eb6002416685f70302059406480b5074a1472004c5dd0012059402780c9066a1d7c53c877f01b6068c3e940098c1a1d6c2ed85c30dce1a1436f86c905f209441f98781068e00242f9800b017608d2005c6c10f160d145a9878280131d54303843d14de1534028837b0f161cbc29d81de800f2b8434840059076073c4824003906220ea000c003000221e400588db000a229400380091052007c1aa831f06b2237404180390c52191400d83930732218c56884f3023e04c401784ed113e029406083fd069606bc02e401b801220a40008879003e001c1aa88dd010600e431786a900162cd446d400986b6001e00288a5000e054c46c800b0006002400d88df08222384010818b004623741e284f105c2034c06382810dda1eca011c8d9000e0014452800901be20a400588db000221e400f80830072189c343802310c613cc1c985ac8047236400588db073216b2010c8d90036237c20888e10012001445280070016236c1da8479092a23740168005114a002c46d800110f2007c04180390c5e1aa41ec8393073213cc431401b800a2294071800680130014452800701c60084414811f000a229446c88df08222384011817f02fa002437680248013002400d4023800a)))) (q (q (ReplayFast.packedGroup 5 0x40218b09000611ec00681cb00222d1401a8b390ebe146c14982cd00ad010e0148786808300f401fc6ff0d860234008403d807a00fc05e80bf13d900fe01f809f009e17742ec808b011a01f201fc09f007e022a01ec09f009e022c2ec85dd007a00fe0488ad4807b088c110809115a500e6055879080670004002800309b22c0a00ec0b50042004c1bd84110039009604684d50a0602ac000802907720094010831d09b20d3c345869707060df428a85cd0a2e0e5439c8068804b02341b38046803f007c20e878c802f00a40e3800f002e068c04f805b01160fcc012402d8a9a0eb41bd802901562404044822f0066000456a802d164a23b405c8083100e025416982d104b218ec4ce81e4806707440e7893506e620da00ec02901562b0c3e78901023600b400e8000805b24dc48080ab15aa00b405c80cd018500760e8836b1269004e0108029001602ac01f804300262b0c3e78133124601044c78557026a08bc03a8097013621dc41b805f003a00e4313866f0d7a18fc09f8033122a223c03980a9051a23b415186430001004e055800b0052008401f8043004602241d7803d002601040648925079611dc20b81611121010649b89230ace148457a85550075004e055800b0052010c009800100da01fc49b881b1246159c2908af50aaa2f0428a88ed122a064c33888a30156027c02c8b490dda0a4c027808b023a09c42ee808d0e1a1b3c26a80fd018610543b540138156004c03f824d126d004e0148ad5038e003c0098017013e013c04585d9006e146c4928bad126d00f6055800b0052008401f8043007a012c0008083005a010420b8048810701fc1258914809713643c3403d8052002c05582cd082e01240208093100200f416887a1013e2d22024c0290046012c02f854d0156134426c800115aa00f403b876700fe020c56388c5017202dc07a804880ef24d404681b5018203d4465403d80522b54055802d00fe248c44780d303822c0401e821a80bf02ac45788ab00fe0f2c026c167010a11da025c00b09061dea021c8fb12020f2c23b8161082e220a01fc0210822002a016cad5158e027c2b8804e80430084011836b015d008647c8089001602ac010848308f622a448e87670cfa010c04183ab0166247c48b80b1005a0f6c3e286a30d2e0e042a787c8805b116448b839910e22b440268245025629e422185890646022c012c08d0695008647c808901561fbc3df804b04ae00844548025076211a44b140258156206448e87670106245c05b80b1007e0e541cb87e1005a1f92010c8f90096095c010808901560594012805f123a1d9c4b780a5123e027c00a808b0122) (q (ReplayFast.packedGroup 4 0x654003834e8023057c18584bd16f1003e04f800d00060f341e3806f00d6022c05d833901f60cf41b9809d0089003604f800301160034232800f07be0d641c283d4801f00342328003017e02ec005800f00260dec00e83d4801f027c1ac808a801b027c04583590006027c02785d90bba176c0068011126e0f141e58019002a02041db83f3001e019a00ac09f01160234001806b015600340628011126e00541e283cb0032200c05d881d007216ac07e876a8033000c035809f011602ec19c80fb067a0dcc00d8044802300e4014800d0156000c062806b00220f7c06680150fad004600180bf00d600a405d800b007200740098023005a0054066400d813e013c00180bf00e2022c04685dd0bb202ec01e8b490dda03e4017805d0a5600161bd83870025000e04f808b000a0dac0014005813e0dcc04540038006001404f808b011a00a402785dd0bb200f4055896906121bb401740058006027c045808d007a001435a8b790d850016001800d013e022c0468029009e17642ee804100220fcc01480bb001600f400080ab000a00cc00f4011813e01940178055097e00640288062801b00a401e803f06a5000e04f8029009e176c05d80ab017a11dc0018b55021e0d4a001c0bb0156027c02780bd08ee00a40568023011602342ec800b007a) (ReplayFast.packedGroup 3 0x118c00482cd0752004c00280170049001600081b50072172c40e8053119d000e0388001013e022c02785db0bb202ac047800304de0014003803707a60a4c006803b00e61102006c09f07a6013c2ed87b4800f09bc038809f009e17742ed85d9015601e40e382930a5602e4039807a800b02ec002400380e2027c02785d9017600040478003019600c41bd8012800702ac062809f009e17640458001006e0f3437680f900c1000601c85cb015600f404f80bb0002013c045800b005202342d5800300de0eac05f800d0a9a0f441e98567001e004c010831d082217ac40d89010e0208ac2078011014e0a4c135857f09ae))) (q (ReplayFast.packedGroup 2 0x1e05d80ab00fe0132002c001036a002c23d872b0822230a001c0bb0002023c001837b070a004a001c001013e022c04680030e5a02ec055856700de01ac038804f0bb600e42d583d508ca0014003833907e6177c3794007820203f4066876a800b02ec000809f01160234396804f0bba176c2ec808f0046) (q (ReplayFast.packedGroup 1 0x6d400388c3082e1044371813b1195001e1888026800b000404740038052027c04583590002027c045808d0a0602ec04780230006001400380771201) (ReplayFast.packedGroup 0 0xac05080bb0156001400180010016031c046835f06ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19204 : (runProg 6 (evenMask 217) (s19204,get4 s19204 0) p19204).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h56 h64 h76 h84 h90 h91 h98 h100 h107 h109 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4301 u26 26) u56 56) u90 90) u120 120)
  have u67 := (R (R (R (R Z4302 u26 26) u56 56) u90 90) u120 120)
  have u5 := (R (R (R (R Z4303 u26 26) u56 56) u90 90) u120 120)
  have u69 := (R (R (R (R Z4304 u26 26) u56 56) u90 90) u120 120)
  have u20 := (R (R (R (R (R Z5085 u26 26) u56 56) u84 84) u90 90) u120 120)
  have u43 := (R (R (R (R (R Z5387 u26 26) u56 56) u90 90) u107 107) u120 120)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s19204 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5867 u56 56) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1074 u69 69),Z2159,(R Z3258 u125 125)⟩,⟨⟨(R u7 Z340 7),Z7236,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u91 Z1373 91),Z2469,Z3615⟩,⟨⟨(R u76 Z596 76),(R Z7694 u28 28),(R u76 Z596 76),(R u76 Z596 76)⟩,Z1640,Z2665,Z3883⟩,⟨Z799,(R (R Z1895 u5 5) u45 45),(R u121 Z2951 121),(R (R Z5404 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6713,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1126,(R u43 Z2248 43),Z3328⟩,⟨⟨Z387,(R Z7357 u28 28),Z387,Z387⟩,(R u91 (R u76 Z1430 76) 91),Z2504,Z3689⟩,⟨⟨Z653,(R Z7755 u28 28),Z653,Z653⟩,(R u98 (R u65 Z1692 65) 98),Z2748,(R (R Z5018 u56 56) u120 120)⟩,⟨(R u65 Z851 65),(R u98 Z1951 98),Z3018,(R (R Z5578 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6886,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u71 Z1163 71),(R (R u109 Z2345 109) u125 125),Z3388⟩,⟨⟨(R Z462 u12 12),Z7518,(R Z462 u12 12),(R Z462 u12 12)⟩,(R u126 Z1535 126),(R Z2581 u34 34),Z3776⟩,⟨⟨(R u7 Z713 7),Z7819,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u100 (R u98 Z1753 98) 100),(R u62 Z2792 62),Z5294⟩,⟨(R u91 Z954 91),(R u71 Z2007 71),(R (R Z3094 u28 28) u64 64),Z5737⟩⟩,⟨⟨⟨(R u7 Z314 7),Z6955,(R u7 Z314 7),(R u7 Z314 7)⟩,(R Z1229 u84 84),(R u126 Z2393 126),Z3470⟩,⟨⟨(R u76 Z578 76),(R Z7594 u28 28),(R u76 Z578 76),(R u76 Z578 76)⟩,Z1589,Z2644,Z3860⟩,⟨(R u71 Z749 71),(R u100 Z1851 100),Z2866,(R (R Z5367 u26 26) u90 90)⟩,⟨(R Z1044 u5 5),Z2058,(R u126 Z3208 126),(R (R Z5840 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5871,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1079,(R u98 Z2177 98),(R u126 Z3291 126)⟩,⟨⟨(R u7 Z344 7),(R Z7251 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u91 Z1378 91),(R Z2480 u64 64),Z3642⟩,⟨⟨(R Z620 u5 5),Z7714,(R Z620 u5 5),(R Z620 u5 5)⟩,Z1649,(R u20 Z2675 20),(R (R Z4939 u26 26) u90 90)⟩,⟨(R u76 Z803 76),(R u109 Z1905 109),(R u121 Z2956 121),(R (R Z5411 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6808 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u7 Z1132 7),(R u100 (R u76 Z2283 76) 100),Z3352⟩,⟨⟨(R u65 Z415 65),(R Z7446 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1471 u30 30),(R u57 Z2509 57),Z3696⟩,⟨⟨Z679,(R Z7760 u28 28),Z679,Z679⟩,(R u65 Z1700 65),Z2764,(R (R Z5198 u26 26) u90 90)⟩,⟨Z859,Z1974,(R u57 Z3029 57),(R (R Z5614 u56 56) u120 120)⟩⟩,⟨⟨⟨Z287,Z6890,Z287,Z287⟩,(R u71 Z1171 71),(R u62 Z2362 62),Z3422⟩,⟨⟨(R u76 Z479 76),(R Z7527 u28 28),(R u76 Z479 76),(R u76 Z479 76)⟩,(R u126 Z1546 126),(R u98 Z2602 98),Z3803⟩,⟨⟨(R u7 Z720 7),Z7832,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u98 Z1758 98),(R u126 Z2816 126),(R (R Z5304 u56 56) u120 120)⟩,⟨(R u20 Z971 20),(R u71 Z2016 71),Z3121,(R (R Z5751 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z6985,(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R Z1234 u84 84) u120 120),(R u43 Z2420 43),Z3500⟩,⟨⟨(R u76 Z582 76),(R Z7647 u28 28),(R u76 Z582 76),(R u76 Z582 76)⟩,Z1594,Z2649,Z3866⟩,⟨Z774,(R u100 (R u98 Z1855 98) 100),(R Z2873 u120 120),(R (R Z5376 u26 26) u90 90)⟩,⟨Z1050,Z2071,Z3231,(R (R Z5847 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6031,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1105,(R u43 Z2194 43),(R u126 Z3303 126)⟩,⟨⟨(R u71 Z364 71),(R Z7256 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,(R u91 Z1388 91),Z2487,Z3649⟩,⟨⟨(R u109 Z629 109),(R Z7736 u28 28),(R u109 Z629 109),(R u109 Z629 109)⟩,Z1654,(R u100 Z2706 100),(R (R Z4947 u26 26) u90 90)⟩,⟨(R u1 Z817 1),(R Z1920 u69 69),(R u121 Z2963 121),(R (R (R (R Z5416 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6841 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u7 Z1141 7),(R u100 (R u76 Z2288 76) 100),Z3372⟩,⟨⟨(R u65 Z424 65),Z7457,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1487,(R u121 Z2541 121),Z3750⟩,⟨⟨Z693,(R Z7764 u28 28),Z693,Z693⟩,(R u100 (R u98 Z1740 98) 100),(R Z2770 u125 125),(R (R Z5207 u26 26) u90 90)⟩,⟨Z909,(R u7 Z1986 7),(R u121 Z3046 121),(R (R Z5647 u56 56) u120 120)⟩⟩,⟨⟨⟨Z293,Z6895,Z293,Z293⟩,Z1182,(R u62 Z2368 62),Z3428⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u27 27),(R Z7568 u28 28),(R (R (R Z514 u3 3) u12 12) u27 27),(R (R (R Z514 u3 3) u12 12) u27 27)⟩,Z1557,Z2619,Z3823⟩,⟨(R u71 Z733 71),(R u100 Z1797 100),(R Z2848 u56 56),(R (R Z5327 u26 26) u90 90)⟩,⟨(R u20 Z977 20),(R u71 Z2022 71),(R u62 Z3181 62),Z5775⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6994 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,(R u121 (R u91 Z1276 91) 121),(R u109 Z2431 109),Z3519⟩,⟨⟨(R u76 Z586 76),Z7669,(R u76 Z586 76),(R u76 Z586 76)⟩,Z1606,Z2656,Z3875⟩,⟨(R Z783 u12 12),(R u100 (R u98 Z1859 98) 100),Z2877,(R (R Z5380 u26 26) u90 90)⟩,⟨Z1058,(R u57 (R u43 Z2086 43) 57),(R Z3235 u64 64),(R (R Z5854 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6543 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1121,(R u43 Z2207 43),Z3319⟩,⟨⟨(R u71 Z368 71),Z7281,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u91 Z1392 91),Z2498,Z3665⟩,⟨⟨(R u109 Z641 109),(R Z7749 u28 28),(R u109 Z641 109),(R u109 Z641 109)⟩,Z1658,Z2735,Z5005⟩,⟨(R u65 Z843 65),Z1928,(R u62 (R u57 Z2971 57) 62),Z5544⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),(R Z6846 u28 28),(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,(R u7 Z1148 7),(R u109 Z2336 109),Z3382⟩,⟨⟨(R u65 Z431 65),(R Z7491 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1497 u125 125),(R u121 Z2548 121),Z3757⟩,⟨⟨Z704,Z7780,Z704,Z704⟩,(R u100 (R u98 Z1749 98) 100),(R u62 Z2780 62),(R (R Z5265 u56 56) u120 120)⟩,⟨(R (R Z914 u84 84) u90 90),(R u7 Z1993 7),(R u121 (R u91 Z3059 91) 121),(R (R Z5714 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6899,(R Z298 u69 69),(R Z298 u69 69)⟩,(R u20 Z1193 20),(R u126 (R u109 Z2384 109) 126),Z3445⟩,⟨⟨(R u76 Z574 76),(R Z7590 u28 28),(R u76 Z574 76),(R u76 Z574 76)⟩,(R u91 Z1584 91),Z2632,Z3837⟩,⟨(R u71 Z742 71),(R u100 (R u98 Z1847 98) 100),Z2862,(R (R Z5346 u26 26) u90 90)⟩,⟨(R u20 Z986 20),(R Z2052 u36 36),(R u126 Z3201 126),(R (R Z5783 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z7097 u28 28),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u91 Z1368 91),Z2454,Z3591⟩,⟨⟨(R u76 Z591 76),(R Z7690 u28 28),(R u76 Z591 76),(R u76 Z591 76)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),Z2661,Z3879⟩,⟨(R u76 Z791 76),(R u100 Z1869 100),(R u57 Z2942 57),(R (R Z5399 u26 26) u90 90)⟩,⟨Z1067,(R u121 (R u109 Z2126 109) 121),Z3254,(R (R Z5860 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5868,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1075 u69 69),(R Z2160 u34 34),(R Z3259 u125 125)⟩,⟨⟨(R u7 Z341 7),(R Z7238 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u91 Z1375 91),Z2472,Z3616⟩,⟨⟨(R u76 Z597 76),(R Z7695 u28 28),(R u76 Z597 76),(R u76 Z597 76)⟩,Z1641,Z2666,Z3885⟩,⟨Z800,(R (R Z1897 u5 5) u45 45),(R u121 Z2952 121),(R (R (R (R Z5405 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6754 u28 28),(R u1 Z40 1),(R u1 Z40 1)⟩,Z1127,Z2254,Z3337⟩,⟨⟨(R u1 Z389 1),(R Z7359 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1447,Z2505,Z3690⟩,⟨⟨Z654,(R Z7756 u28 28),Z654,Z654⟩,(R u98 (R u65 Z1694 65) 98),Z2757,Z5019⟩,⟨(R u65 Z853 65),Z1954,(R u57 Z3019 57),Z5583⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6887,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u71 Z1165 71),(R (R u109 Z2346 109) u125 125),Z3390⟩,⟨⟨(R u76 Z467 76),(R Z7524 u28 28),(R u76 Z467 76),(R u76 Z467 76)⟩,(R u126 Z1536 126),Z2582,Z3778⟩,⟨⟨(R u7 Z714 7),Z7822,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u100 (R u98 Z1754 98) 100),(R u126 Z2803 126),(R (R Z5295 u56 56) u120 120)⟩,⟨(R u91 Z958 91),(R u71 Z2010 71),(R (R Z3097 u28 28) u64 64),(R (R Z5740 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R Z6961 u28 28),(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R Z1230 u84 84) u120 120),(R u126 Z2394 126),Z3471⟩,⟨⟨(R u76 Z579 76),(R Z7595 u28 28),(R u76 Z579 76),(R u76 Z579 76)⟩,(R u91 Z1590 91),Z2645,Z3861⟩,⟨(R u71 Z751 71),(R u100 Z1852 100),Z2868,(R (R Z5368 u26 26) u90 90)⟩,⟨(R Z1046 u5 5),(R u100 Z2061 100),(R u126 Z3209 126),Z5843⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5872 u56 56) u120 120),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1082,(R u98 Z2180 98),(R u126 Z3293 126)⟩,⟨⟨(R u71 Z361 71),(R Z7252 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u91 Z1379 91),Z2482,Z3644⟩,⟨⟨(R (R Z621 u5 5) u45 45),Z7716,(R (R Z621 u5 5) u45 45),(R (R Z621 u5 5) u45 45)⟩,Z1650,(R u20 Z2681 20),(R (R Z4941 u26 26) u90 90)⟩,⟨Z808,(R u109 Z1908 109),(R u121 Z2957 121),(R (R (R (R Z5412 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6814,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u7 Z1135 7),(R u100 Z2285 100),Z3353⟩,⟨⟨(R u65 Z418 65),(R Z7447 u28 28),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1475,(R u57 Z2512 57),Z3708⟩,⟨⟨Z680,(R Z7761 u28 28),Z680,Z680⟩,(R u65 Z1701 65),(R Z2766 u125 125),(R (R Z5201 u26 26) u90 90)⟩,⟨Z864,Z1977,(R u57 (R u43 Z3030 43) 57),(R (R Z5635 u56 56) u120 120)⟩⟩,⟨⟨⟨Z288,(R Z6891 u28 28),Z288,Z288⟩,(R u71 Z1172 71),(R u62 Z2364 62),Z3424⟩,⟨⟨(R u76 Z481 76),(R Z7528 u28 28),(R u76 Z481 76),(R u76 Z481 76)⟩,(R Z1547 u90 90),(R u98 Z2605 98),Z3806⟩,⟨⟨(R u7 Z722 7),Z7837,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u98 Z1763 98),(R u126 Z2818 126),(R (R Z5307 u56 56) u120 120)⟩,⟨(R u20 Z973 20),(R u71 Z2018 71),(R u62 (R u57 Z3125 57) 62),Z5770⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6986,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1235,(R Z2425 u45 45),Z3501⟩,⟨⟨(R u76 Z583 76),(R Z7648 u28 28),(R u76 Z583 76),(R u76 Z583 76)⟩,(R u91 Z1597 91),Z2651,Z3868⟩,⟨(R Z779 u12 12),(R u100 (R u98 Z1856 98) 100),(R Z2874 u120 120),(R (R Z5377 u26 26) u90 90)⟩,⟨Z1053,(R u100 Z2074 100),(R Z3232 u64 64),Z5849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6409 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1108,(R u43 Z2196 43),(R u126 Z3306 126)⟩,⟨⟨(R u71 Z365 71),Z7261,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u91 Z1389 91),Z2488,Z3651⟩,⟨⟨Z631,(R Z7737 u28 28),Z631,Z631⟩,Z1655,(R (R Z2714 u84 84) u120 120),(R (R (R (R Z4949 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u1 Z823 1),Z1924,(R (R u121 Z2964 121) u125 125),Z5511⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z6843 u28 28),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,(R u7 Z1143 7),(R u109 Z2323 109),Z3373⟩,⟨⟨(R u65 Z427 65),Z7470,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1490,(R u121 Z2542 121),Z3753⟩,⟨⟨Z701,(R Z7765 u28 28),Z701,Z701⟩,(R u100 (R u98 Z1741 98) 100),(R Z2771 u125 125),Z5237⟩,⟨(R (R Z911 u84 84) u90 90),(R u7 Z1987 7),(R u121 (R u91 Z3048 91) 121),(R (R Z5651 u56 56) u120 120)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6896,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u20 Z1183 20),(R u126 (R u109 Z2377 109) 126),Z3430⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z7578 u28 28),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,Z1563,Z2620,Z3824⟩,⟨(R u71 Z736 71),(R (R Z1817 u67 67) u107 107),(R Z2849 u56 56),(R (R Z5336 u26 26) u90 90)⟩,⟨(R u20 Z980 20),(R u71 Z2023 71),(R u62 Z3191 62),Z5778⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z6996 u28 28),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R u121 (R u91 Z1277 91) 121),Z2435,Z3521⟩,⟨⟨(R u76 Z587 76),Z7671,(R u76 Z587 76),(R u76 Z587 76)⟩,Z1614,Z2657,Z3876⟩,⟨Z787,(R u100 (R u98 Z1860 98) 100),(R u57 Z2938 57),(R (R Z5381 u26 26) u90 90)⟩,⟨Z1060,(R u121 (R u109 Z2115 109) 121),Z3245,(R (R Z5857 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6557 u28 28),Z35,Z35⟩,Z1123,Z2242,Z3321⟩,⟨⟨(R u71 Z369 71),Z7288,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u91 Z1393 91),Z2501,Z3666⟩,⟨⟨(R u109 Z644 109),(R Z7750 u28 28),(R u109 Z644 109),(R u109 Z644 109)⟩,Z1659,Z2741,(R (R Z5009 u56 56) u120 120)⟩,⟨(R u65 Z845 65),Z1939,(R u126 (R u121 Z2992 121) 126),Z5547⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),(R Z6847 u28 28),(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,(R u7 Z1149 7),(R u109 Z2339 109),Z3384⟩,⟨⟨Z436,Z7497,Z436,Z436⟩,(R Z1498 u125 125),(R u121 Z2550 121),Z3762⟩,⟨⟨Z705,Z7783,Z705,Z705⟩,(R u100 (R u98 Z1750 98) 100),(R u62 Z2781 62),Z5271⟩,⟨(R Z915 u90 90),(R u7 Z1995 7),Z3071,Z5716⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6900,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u20 Z1199 20),(R u126 Z2386 126),Z3446⟩,⟨⟨(R u76 Z575 76),(R Z7591 u28 28),(R u76 Z575 76),(R u76 Z575 76)⟩,(R u91 Z1585 91),Z2640,Z3854⟩,⟨(R u71 Z745 71),(R u100 (R u98 Z1848 98) 100),Z2863,(R (R (R (R Z5349 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u20 Z989 20),(R (R Z2053 u36 36) u56 56),(R u126 Z3202 126),Z5785⟩⟩,⟨⟨⟨(R u7 Z337 7),Z7198,(R u7 Z337 7),(R u7 Z337 7)⟩,(R u91 Z1369 91),Z2459,Z3610⟩,⟨⟨(R u76 Z592 76),(R Z7691 u28 28),(R u76 Z592 76),(R u76 Z592 76)⟩,Z1634,Z2662,Z3880⟩,⟨(R u76 Z795 76),Z1871,(R u57 Z2943 57),(R (R (R (R Z5400 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R Z1070 u69 69),(R u121 (R u109 Z2128 109) 121),Z3255,(R (R Z5861 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5869 u56 56) u120 120),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1076,(R Z2161 u34 34),(R Z3260 u125 125)⟩,⟨⟨(R u7 Z342 7),Z7247,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u91 Z1376 91),(R Z2475 u64 64),Z3619⟩,⟨⟨(R u76 Z598 76),(R Z7696 u28 28),(R u76 Z598 76),(R u76 Z598 76)⟩,Z1642,Z2668,(R (R Z4921 u26 26) u90 90)⟩,⟨(R u76 Z801 76),(R u109 Z1899 109),(R u121 Z2953 121),(R (R Z5407 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6796 u28 28),(R u1 Z41 1),(R u1 Z41 1)⟩,Z1128,(R u100 Z2279 100),Z3341⟩,⟨⟨(R u1 Z392 1),(R Z7413 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1461,Z2506,Z3691⟩,⟨⟨Z657,(R Z7758 u28 28),Z657,Z657⟩,(R u98 (R u65 Z1695 65) 98),Z2758,Z5040⟩,⟨(R u65 Z854 65),(R u98 Z1957 98),(R u57 Z3020 57),Z5610⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6888,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u71 Z1167 71),Z2348,Z3413⟩,⟨⟨(R u76 Z470 76),(R Z7525 u28 28),(R u76 Z470 76),(R u76 Z470 76)⟩,(R u126 Z1541 126),(R Z2586 u34 34),Z3780⟩,⟨⟨(R u7 Z716 7),Z7825,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u98 Z1755 98),(R u126 Z2806 126),(R (R Z5300 u56 56) u120 120)⟩,⟨(R u91 Z961 91),(R u71 Z2012 71),Z3119,(R (R Z5744 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6971,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R Z1231 u84 84) u120 120),Z2401,Z3472⟩,⟨⟨(R u76 Z580 76),(R Z7596 u28 28),(R u76 Z580 76),(R u76 Z580 76)⟩,(R u91 Z1591 91),Z2646,Z3863⟩,⟨Z758,(R u100 Z1853 100),Z2869,(R (R (R (R Z5370 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R Z1047 u5 5),(R u100 Z2067 100),(R u126 (R Z3210 u125 125) 126),(R (R Z5844 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6029,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1088,Z2185,(R u126 Z3294 126)⟩,⟨⟨(R u71 Z362 71),(R Z7253 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u91 Z1384 91),Z2484,Z3645⟩,⟨⟨(R (R Z623 u5 5) u45 45),Z7728,(R (R Z623 u5 5) u45 45),(R (R Z623 u5 5) u45 45)⟩,Z1652,(R u100 Z2695 100),(R (R Z4945 u26 26) u90 90)⟩,⟨Z811,Z1909,(R u121 Z2961 121),(R (R Z5414 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6829 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u7 Z1137 7),(R u100 (R u76 Z2286 76) 100),Z3355⟩,⟨⟨(R u65 Z421 65),(R Z7449 u28 28),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1484,(R u121 Z2535 121),Z3710⟩,⟨⟨Z683,(R Z7762 u28 28),Z683,Z683⟩,(R u65 Z1703 65),(R Z2767 u125 125),(R (R Z5202 u26 26) u90 90)⟩,⟨(R u20 Z877 20),(R u7 Z1981 7),(R u57 (R u43 Z3032 43) 57),(R (R Z5640 u56 56) u120 120)⟩⟩,⟨⟨⟨Z290,Z6892,Z290,Z290⟩,(R u71 Z1174 71),(R u62 Z2365 62),Z3425⟩,⟨⟨Z484,(R Z7529 u28 28),Z484,Z484⟩,Z1553,Z2608,Z3818⟩,⟨⟨(R u7 Z723 7),Z7839,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1765,Z2825,Z5308⟩,⟨(R u20 Z974 20),(R u71 Z2019 71),(R u62 (R u57 Z3129 57) 62),(R (R Z5771 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6988,(R u71 Z330 71),(R u71 Z330 71)⟩,(R u57 Z1253 57),(R u109 Z2429 109),Z3505⟩,⟨⟨(R u76 Z584 76),(R Z7649 u28 28),(R u76 Z584 76),(R u76 Z584 76)⟩,(R u91 Z1598 91),Z2652,Z3873⟩,⟨(R Z780 u12 12),(R u100 (R u98 Z1857 98) 100),(R Z2875 u120 120),(R (R Z5378 u26 26) u90 90)⟩,⟨Z1054,(R Z2080 u120 120),(R Z3233 u64 64),(R (R Z5850 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6410 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1110,(R u43 Z2197 43),(R Z3315 u120 120)⟩,⟨⟨(R u71 Z366 71),Z7274,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u91 Z1390 91),Z2489,Z3661⟩,⟨⟨(R u109 Z632 109),(R Z7738 u28 28),(R u109 Z632 109),(R u109 Z632 109)⟩,Z1656,Z2719,(R (R Z4951 u26 26) u90 90)⟩,⟨(R u1 Z827 1),Z1926,(R u62 (R u57 Z2966 57) 62),Z5514⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z6844 u28 28),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,(R u7 Z1145 7),(R u109 Z2332 109),Z3375⟩,⟨⟨(R u65 Z428 65),Z7475,(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1495 u125 125),(R u121 Z2544 121),Z3754⟩,⟨⟨Z702,(R Z7766 u28 28),Z702,Z702⟩,(R u98 Z1743 98),Z2772,Z5258⟩,⟨(R (R Z912 u84 84) u90 90),(R u7 Z1990 7),(R u121 Z3055 121),Z5710⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6897,(R Z295 u69 69),(R Z295 u69 69)⟩,Z1184,(R u126 (R u109 Z2380 109) 126),Z3441⟩,⟨⟨(R u91 (R u76 Z525 76) 91),Z7584,(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,(R Z1579 u27 27),Z2623,Z3825⟩,⟨(R u71 Z739 71),(R u100 (R u98 Z1845 98) 100),(R Z2850 u56 56),(R (R (R (R Z5337 u26 26) u56 56) u90 90) u120 120)⟩,⟨(R u20 Z982 20),Z2024,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z5780 u56 56) u120 120)⟩⟩,⟨⟨⟨Z334,(R Z6997 u28 28),Z334,Z334⟩,(R u121 Z1279 121),Z2437,Z3522⟩,⟨⟨(R u76 Z589 76),Z7674,(R u76 Z589 76),(R u76 Z589 76)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2658,Z3877⟩,⟨Z788,(R u100 Z1861 100),(R u57 Z2939 57),(R (R Z5397 u26 26) u90 90)⟩,⟨Z1062,(R u121 Z2117 121),Z3246,Z5858⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6565 u28 28),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1124,(R u43 Z2243 43),Z3324⟩,⟨⟨(R u71 Z370 71),Z7292,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u91 (R u76 Z1426 76) 91),Z2502,Z3670⟩,⟨⟨(R Z646 u69 69),(R Z7751 u28 28),(R Z646 u69 69),(R Z646 u69 69)⟩,(R u1 Z1672 1),Z2743,Z5014⟩,⟨(R u65 Z847 65),Z1940,(R u126 (R u121 Z2996 121) 126),(R (R Z5548 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z6884,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,(R u71 Z1158 71),(R (R u109 Z2342 109) u125 125),Z3385⟩,⟨⟨Z440,Z7508,Z440,Z440⟩,(R Z1499 u125 125),(R u121 Z2551 121),Z3763⟩,⟨⟨(R u7 Z707 7),Z7792,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u100 (R u98 Z1751 98) 100),(R u62 Z2789 62),Z5273⟩,⟨(R (R Z916 u84 84) u90 90),(R u7 Z1996 7),(R Z3092 u64 64),Z5734⟩⟩,⟨⟨⟨(R u7 Z305 7),Z6906,(R u7 Z305 7),(R u7 Z305 7)⟩,Z1210,(R u126 Z2388 126),Z3449⟩,⟨⟨(R u76 Z576 76),(R Z7592 u28 28),(R u76 Z576 76),(R u76 Z576 76)⟩,(R u91 Z1586 91),Z2642,Z3858⟩,⟨(R u71 Z746 71),(R u100 Z1849 100),Z2864,(R (R Z5363 u26 26) u90 90)⟩,⟨Z1023,(R (R Z2055 u36 36) u56 56),(R u126 Z3203 126),(R (R Z5786 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z7205 u28 28),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u91 Z1370 91),Z2461,Z3611⟩,⟨⟨(R u76 Z594 76),(R Z7692 u28 28),(R u76 Z594 76),(R u76 Z594 76)⟩,Z1635,Z2663,Z3881⟩,⟨(R u76 Z796 76),(R (R Z1893 u5 5) u45 45),(R u57 Z2945 57),(R (R Z5401 u26 26) u90 90)⟩,⟨(R Z1072 u69 69),Z2136,Z3256,(R (R Z5863 u56 56) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5870 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1077,(R u98 Z2171 98),(R Z3263 u125 125)⟩,⟨⟨(R u7 Z343 7),(R Z7250 u28 28),(R u7 Z343 7),(R u7 Z343 7)⟩,(R u91 Z1377 91),(R Z2477 u64 64),Z3620⟩,⟨⟨Z599,Z7701,Z599,Z599⟩,Z1643,(R u20 Z2670 20),(R (R Z4938 u26 26) u90 90)⟩,⟨(R u76 Z802 76),Z1900,(R u121 Z2955 121),(R (R (R (R Z5409 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6802,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1129,(R u76 Z2281 76),Z3351⟩,⟨⟨(R u1 Z398 1),Z7440,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1470 u30 30),Z2507,Z3692⟩,⟨⟨Z663,(R Z7759 u28 28),Z663,Z663⟩,(R u65 Z1698 65),Z2761,(R (R Z5195 u26 26) u90 90)⟩,⟨(R u65 Z856 65),(R u98 Z1963 98),(R u57 (R u43 Z3021 43) 57),Z5613⟩⟩,⟨⟨⟨(R Z271 u5 5),Z6889,(R Z271 u5 5),(R Z271 u5 5)⟩,(R u71 Z1169 71),(R u62 Z2360 62),Z3415⟩,⟨⟨Z473,(R Z7526 u28 28),Z473,Z473⟩,(R u126 Z1542 126),(R u98 Z2596 98),Z3782⟩,⟨⟨(R u7 Z719 7),Z7829,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u98 Z1756 98),(R u126 Z2807 126),Z5302⟩,⟨(R (R Z966 u67 67) u84 84),(R u71 Z2013 71),Z3120,(R (R Z5747 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6978,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1233 u84 84) u120 120),(R u43 Z2407 43),Z3475⟩,⟨⟨(R u76 Z581 76),Z7639,(R u76 Z581 76),(R u76 Z581 76)⟩,(R u91 Z1592 91),Z2647,Z3864⟩,⟨Z773,(R u100 Z1854 100),(R Z2872 u120 120),(R (R Z5375 u26 26) u90 90)⟩,⟨(R Z1049 u5 5),(R u100 Z2069 100),Z3211,Z5846⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6030,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1103,(R u43 Z2191 43),(R u126 Z3302 126)⟩,⟨⟨(R u71 Z363 71),(R Z7254 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u91 Z1386 91),Z2485,Z3647⟩,⟨⟨(R (R Z625 u5 5) u45 45),(R Z7734 u28 28),(R (R Z625 u5 5) u45 45),(R (R Z625 u5 5) u45 45)⟩,Z1653,(R u100 Z2700 100),(R (R Z4946 u26 26) u90 90)⟩,⟨(R u1 Z814 1),(R u109 Z1911 109),(R u121 Z2962 121),(R (R (R (R Z5415 u26 26) u56 56) u90 90) u120 120)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z6835,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,(R u7 Z1139 7),(R u76 Z2287 76),Z3359⟩,⟨⟨(R u65 Z422 65),(R Z7450 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1485,(R u121 Z2538 121),Z3713⟩,⟨⟨Z689,(R Z7763 u28 28),Z689,Z689⟩,(R u65 Z1704 65),(R Z2769 u125 125),(R (R (R (R Z5205 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z897,(R u7 Z1984 7),(R u121 Z3045 121),(R (R Z5644 u56 56) u120 120)⟩⟩,⟨⟨⟨Z291,Z6894,Z291,Z291⟩,(R u71 Z1175 71),(R u62 Z2367 62),Z3427⟩,⟨⟨(R Z491 u90 90),(R Z7530 u28 28),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1555,Z2613,Z3822⟩,⟨⟨(R u7 Z725 7),Z7844,(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1788 u3 3) u36 36),Z2836,(R (R Z5311 u56 56) u120 120)⟩,⟨(R u20 Z976 20),(R u71 Z2021 71),(R u62 (R u57 Z3131 57) 62),Z5773⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6991,(R u71 Z331 71),(R u71 Z331 71)⟩,(R u121 (R u91 Z1274 91) 121),(R u109 Z2430 109),Z3517⟩,⟨⟨(R u76 Z585 76),Z7656,(R u76 Z585 76),(R u76 Z585 76)⟩,Z1603,Z2655,Z3874⟩,⟨Z782,(R u100 (R u98 Z1858 98) 100),(R Z2876 u120 120),(R (R (R (R Z5379 u26 26) u56 56) u90 90) u120 120)⟩,⟨Z1056,Z2083,(R Z3234 u64 64),(R (R Z5851 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6411 u28 28),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1114,(R u43 Z2198 43),Z3318⟩,⟨⟨(R u71 Z367 71),Z7279,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u91 Z1391 91),Z2490,Z3663⟩,⟨⟨(R u109 Z635 109),(R Z7748 u28 28),(R u109 Z635 109),(R u109 Z635 109)⟩,Z1657,Z2731,Z5002⟩,⟨(R u65 Z840 65),Z1927,(R u62 (R u57 Z2970 57) 62),(R (R Z5539 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,(R Z6845 u28 28),Z141,Z141⟩,(R u7 Z1146 7),(R u109 Z2334 109),Z3380⟩,⟨⟨(R u65 Z430 65),Z7485,(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1496 u125 125),(R u121 Z2547 121),Z3756⟩,⟨⟨Z703,(R Z7767 u28 28),Z703,Z703⟩,(R u98 Z1746 98),(R u62 Z2777 62),Z5261⟩,⟨(R Z913 u84 84),(R u7 Z1992 7),(R u121 (R u91 Z3057 91) 121),Z5713⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6898,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u20 Z1187 20),(R u126 (R u109 Z2382 109) 126),Z3443⟩,⟨⟨(R u76 Z573 76),(R Z7588 u28 28),(R u76 Z573 76),(R u76 Z573 76)⟩,(R u91 Z1580 91),Z2629,Z3830⟩,⟨(R u71 Z740 71),(R u100 (R u98 Z1846 98) 100),Z2851,(R (R Z5339 u26 26) u90 90)⟩,⟨(R u20 Z983 20),Z2030,(R u126 Z3200 126),Z5782⟩⟩,⟨⟨⟨(R u7 Z335 7),(R Z6998 u28 28),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u121 Z1280 121),(R Z2452 u107 107),Z3524⟩,⟨⟨(R u76 Z590 76),Z7683,(R u76 Z590 76),(R u76 Z590 76)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z2660,Z3878⟩,⟨(R u76 Z790 76),(R u100 Z1863 100),(R u57 Z2940 57),(R (R Z5398 u26 26) u90 90)⟩,⟨Z1064,(R u121 Z2119 121),Z3247,Z5859⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z6695,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1125,(R u43 Z2245 43),Z3326⟩,⟨⟨Z386,(R Z7322 u28 28),Z386,Z386⟩,(R u91 Z1427 91),Z2503,Z3677⟩,⟨⟨Z652,(R Z7753 u28 28),Z652,Z652⟩,(R u98 (R u65 Z1689 65) 98),Z2744,Z5017⟩,⟨(R u65 Z849 65),(R Z1949 u34 34),(R u126 (R u121 Z2997 121) 126),Z5550⟩⟩,⟨⟨⟨Z247,Z6885,Z247,Z247⟩,(R u71 Z1161 71),(R (R u109 Z2344 109) u125 125),Z3386⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R Z7512 u28 28),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,(R u126 Z1530 126),Z2556,Z3775⟩,⟨⟨(R u7 Z710 7),Z7793,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u100 (R u98 Z1752 98) 100),(R u62 Z2790 62),(R (R Z5274 u56 56) u120 120)⟩,⟨(R (R Z943 u3 3) u27 27),(R u7 Z1997 7),(R (R Z3093 u28 28) u64 64),(R (R Z5735 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z6916,(R u7 Z306 7),(R u7 Z306 7)⟩,Z1222,(R u126 Z2390 126),Z3469⟩,⟨⟨(R u76 Z577 76),(R Z7593 u28 28),(R u76 Z577 76),(R u76 Z577 76)⟩,Z1588,Z2643,Z3859⟩,⟨(R u71 Z748 71),(R u100 Z1850 100),Z2865,(R (R Z5366 u26 26) u90 90)⟩,⟨Z1032,(R u100 Z2057 100),(R u126 Z3207 126),(R (R Z5787 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z7217 u28 28),(R u7 Z339 7),(R u7 Z339 7)⟩,(R u91 Z1372 91),Z2463,Z3613⟩,⟨⟨(R u76 Z595 76),(R Z7693 u28 28),(R u76 Z595 76),(R u76 Z595 76)⟩,Z1637,Z2664,Z3882⟩,⟨(R u76 Z797 76),(R Z1894 u5 5),(R u57 Z2948 57),(R (R Z5402 u26 26) u90 90)⟩,⟨(R Z1073 u69 69),(R Z2157 u34 34),Z3257,(R (R Z5866 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19204 ok19204)
