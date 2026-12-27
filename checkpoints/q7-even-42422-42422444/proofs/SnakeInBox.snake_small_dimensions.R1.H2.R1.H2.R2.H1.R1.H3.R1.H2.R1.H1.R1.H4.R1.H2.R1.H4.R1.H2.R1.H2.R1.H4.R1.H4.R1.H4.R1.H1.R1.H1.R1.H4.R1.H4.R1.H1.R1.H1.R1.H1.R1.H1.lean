import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s37892 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359031) (lf 909835983359918150) (lf 90117)) (node (lf 10805829785) (lf 963853890255241240) (lf 10805829785) (lf 10805829785)) (node (lf 117111747289221) (lf 8486466144289054965814) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789603) (lf 1130534359360454692) (lf 15369789603) (lf 15369789603))) (node (node (lf 221195) (lf 3359083) (lf 221195) (lf 221195)) (node (lf 101166211170440) (lf 125351036928028) (lf 101166211170440) (lf 101166211170440)) (node (lf 8117504253868195217548) (lf 9371972922318135263308) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856897103) (lf 1130534361910591562) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14161191059) (lf 125351036682251) (lf 14161191059) (lf 14161191059)) (node (lf 12282405043) (lf 9371756731943835041836) (lf 12282405043) (lf 12282405043)) (node (lf 48933972254741) (lf 9371972930014716657754) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 936849886958714892) (lf 8121147495) (lf 8121147495))) (node (node (lf 119307817394327) (lf 83566776254488) (lf 119307817394327) (lf 119307817394327)) (node (lf 483381) (lf 8486322028001467220020) (lf 483381) (lf 483381)) (node (lf 15101272217) (lf 1130517865075179532) (lf 15101272217) (lf 15101272217)) (node (lf 3227907) (lf 87967910314016) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1204359) (lf 3260743) (lf 1204359) (lf 1204359)) (node (lf 15235063971) (lf 8855464059666025971736) (lf 15235063971) (lf 15235063971)) (node (lf 127008023109831) (lf 1144014369366818870) (lf 127008023109831) (lf 127008023109831)) (node (lf 1099008066820014244) (lf 1130511270018580522) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 139271) (lf 3375481) (lf 139271) (lf 139271)) (node (lf 11678343330) (lf 1008922871206674460) (lf 11678343330) (lf 11678343330)) (node (lf 14027448523) (lf 9371927890719907987540) (lf 14027448523) (lf 14027448523)) (node (lf 1080995317645164718) (lf 5903624711100845686792) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117110136283283) (lf 963869285364187188) (lf 117110136283283) (lf 117110136283283)) (node (lf 1499191) (lf 94565114003500) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834291348) (lf 1035953265735155812) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781943) (lf 828755799856988180) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738724379) (lf 7895981166252251250712) (lf 50031738724379) (lf 50031738724379)) (node (lf 12819292335) (lf 8265060178308352278580) (lf 12819292335) (lf 12819292335)) (node (lf 14832853197) (lf 1130493676490096662) (lf 14832853197) (lf 14832853197)) (node (lf 3195149) (lf 7969885243834116915238) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3424597) (lf 4630814725) (lf 4630814725)) (node (lf 125906229436579) (lf 963864884028997660) (lf 125906229436579) (lf 125906229436579)) (node (lf 118761216065672) (lf 1080981565829988410) (lf 118761216065672) (lf 118761216065672)) (node (lf 135805726941351) (lf 16845176880) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1302663) (lf 98965106622475) (lf 1302663) (lf 1302663)) (node (lf 129753983303820) (lf 119853881704476) (lf 129753983303820) (lf 129753983303820)) (node (lf 15101206735) (lf 9150666041026793046100) (lf 15101206735) (lf 15101206735)) (node (lf 132507124990160) (lf 101164197412872) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 84023517438318590189256710) (lf 100062672109579) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105015642841239) (lf 8486457131592242069548) (lf 105015642841239) (lf 105015642841239)) (node (lf 972895731106496662) (lf 1144050653250650218) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2056429) (lf 828750302432985110) (lf 2056429) (lf 2056429))) (node (node (lf 2214830107) (lf 7822239225953552613400) (lf 2214830107) (lf 2214830107)) (node (lf 5033746499) (lf 8855401024664405458996) (lf 5033746499) (lf 5033746499)) (node (lf 105785658228184424664121374) (lf 137999044444186) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277079) (lf 130854232637488) (lf 3277079) (lf 3277079)))) (node (node (node (lf 581639) (lf 3318163) (lf 581639) (lf 581639)) (node (lf 10847144912193109417990) (lf 1035926877187244060) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 119860593524939) (lf 1080990361923141690) (lf 119860593524939) (lf 119860593524939)) (node (lf 1630363545429098570) (lf 1130534361105285182) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5436088337) (lf 94567060045852) (lf 5436088337) (lf 5436088337)) (node (lf 12819226791) (lf 1144040757645852700) (lf 12819226791) (lf 12819226791)) (node (lf 5704933443) (lf 9150611998930776129622) (lf 5704933443) (lf 5704933443)) (node (lf 2023651) (lf 7305577262904345001996) (lf 2023651) (lf 2023651))) (node (node (lf 48929945346069) (lf 1144031962157006934) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711622839) (lf 9371972904725949218860) (lf 16711622839) (lf 16711622839)) (node (lf 12691792317210438565912) (lf 137997836861448) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 1153061709118619838) (lf 972859989193064470) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 10805829787) (lf 918817893981454360) (lf 10805829787) (lf 10805829787)) (node (lf 11953868503918561476612) (lf 9371981916323250487348) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 141302345441441) (lf 1130512368859136032) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227943) (lf 111063023206474) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286727) (lf 3244351) (lf 108858631241798) (lf 286727)) (node (lf 15100813457) (lf 8265123213309972791320) (lf 15100813457) (lf 15100813457)) (node (lf 12027664488512300269574) (lf 8265123229802647207990) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1876069) (lf 138001058676774) (lf 1876069) (lf 1876069))) (node (node (lf 42334217805837) (lf 3162479) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827026571307) (lf 136347495383068) (lf 58827026571307) (lf 58827026571307)) (node (lf 8707854109071898083468) (lf 9150666036628746534988) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 110620845065368920025317422) (lf 1130534362313244752) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 12013756563) (lf 136348502523932) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 8043600165833586163756) (lf 12282388627) (lf 12282388627)) (node (lf 1531270608053633044) (lf 9371981937213971415130) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8523800663) (lf 936825695286984716) (lf 8523800663) (lf 8523800663))) (node (node (lf 88520954912905) (lf 981868287690506264) (lf 88520954912905) (lf 88520954912905)) (node (lf 434205) (lf 954862082686664756) (lf 434205) (lf 434205)) (node (lf 52232909840411) (lf 1130491477332590612) (lf 52232909840411) (lf 52232909840411)) (node (lf 3350935) (lf 828755801064947750) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3195211) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 9150620972045170425880) (lf 12013887651) (lf 12013887651)) (node (lf 13356277897) (lf 1080976068271767610) (lf 13356277897) (lf 13356277897)) (node (lf 57731273252903) (lf 1130522265135022122) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 385035) (lf 3473785) (lf 385035) (lf 385035)) (node (lf 26941055131661) (lf 1080980466318344220) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 9150593983432754987092) (lf 16040714443) (lf 16040714443)) (node (lf 1974385) (lf 828744803935240200) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283269) (lf 1026919680147488820) (lf 117110136283269) (lf 117110136283269)) (node (lf 11437260579116744491030) (lf 7822338316140471222316) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 48934106488855) (lf 1117018059967381604) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693419988264484952) (lf 936849887495585812) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 85231410240267290920763402) (lf 9371720692151699734552) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 17114325151) (lf 9371864822732938641460) (lf 17114325151) (lf 17114325151)) (node (lf 1008927827197329612) (lf 138001058545686) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3326221) (lf 936839988938145830) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 13221568645) (lf 13221568645)) (node (lf 12148056197) (lf 94565113888796) (lf 12148056197) (lf 12148056197)) (node (lf 58829979639883) (lf 119853881704506) (lf 58829979639883) (lf 58829979639883)) (node (lf 1108016365720846502) (lf 138002266783818) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695903) (lf 810731504870522904) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 123152416636956) (lf 3288719399) (lf 3288719399)) (node (lf 16174948557) (lf 981902373625217110) (lf 16174948557) (lf 16174948557)) (node (lf 974947) (lf 972852292611670024) (lf 974947) (lf 974947))) (node (node (lf 118207768879251) (lf 117656804573242) (lf 118207768879251) (lf 118207768879251)) (node (lf 7010591510958326464662) (lf 8486466138791496826924) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108003719927611542) (lf 1130488177992351752) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 2105565) (lf 7305658333195195957270) (lf 2105565) (lf 2105565))) (node (node (lf 1946329101) (lf 954846689523875864) (lf 1946329101) (lf 1946329101)) (node (lf 15235326147) (lf 8486484157588052852788) (lf 15235326147) (lf 15235326147)) (node (lf 53332690018385) (lf 1130512368456482842) (lf 53332690018385) (lf 53332690018385)) (node (lf 3522841) (lf 130849266450480) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1630343) (lf 3490145) (lf 1630343) (lf 1630343)) (node (lf 15503515811) (lf 1144013269854748700) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921925) (lf 136347495776314) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177933) (lf 138001863393348) (lf 16175177933) (lf 16175177933))) (node (node (lf 14026940557) (lf 100064618266652) (lf 14026940557) (lf 14026940557)) (node (lf 62125695688749) (lf 1117024657037197340) (lf 62125695688749) (lf 62125695688749)) (node (lf 5839151123) (lf 9150621006130030886998) (lf 5839151123) (lf 5839151123)) (node (lf 2056403) (lf 666609716973174796) (lf 2056403) (lf 2056403))) (node (node (lf 18143619751945) (lf 1144034161180262490) (lf 18143619751945) (lf 18143619751945)) (node (lf 12416622745) (lf 9371981911925203976236) (lf 12416622745) (lf 12416622745)) (node (lf 123709622509781) (lf 1130484879725854732) (lf 123709622509781) (lf 123709622509781)) (node (lf 17249067233) (lf 7969714100451206758426) (lf 17249067233) (lf 17249067233))) (node (node (lf 12819095707) (lf 8043735262827291246616) (lf 12819095707) (lf 12819095707)) (node (lf 13758931139) (lf 963870381587251254) (lf 13758931139) (lf 13758931139)) (node (lf 1153045214430691488) (lf 137999447556128) (lf 1153045214430691488) (lf 1153045214430691488)) (node (lf 3162411) (lf 1071971072872398928) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 286739) (lf 3178821) (lf 8781623067663315697738) (lf 286739)) (node (lf 2885984291) (lf 8412724187497681911832) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821735768159698950) (lf 8855419040162426601526) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603338648727339044) (lf 1130517866820010022) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 112711552868493) (lf 3375473) (lf 112711552868493) (lf 112711552868493)) (node (lf 90067113590792198824411146) (lf 1026932871938015260) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 8486466160781729382484) (lf 6376005711) (lf 6376005711)) (node (lf 132507192058063) (lf 16845176926) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 29139004497941) (lf 918828891043889196) (lf 29139004497941) (lf 29139004497941)) (node (lf 1387137825643986964) (lf 9150404810258172526636) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 117112149942421) (lf 9372026973210245202010) (lf 117112149942421) (lf 117112149942421)) (node (lf 17114800375) (lf 828744804740546580) (lf 17114800375) (lf 17114800375))) (node (node (lf 119307817394313) (lf 83569997479960) (lf 119307817394313) (lf 119307817394313)) (node (lf 69823216705583) (lf 1026919677798334516) (lf 69823216705583) (lf 69823216705583)) (node (lf 1558295504352788506) (lf 1130512368053829652) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3383707) (lf 891813892429758502) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3391821) (lf 872488965) (lf 872488965)) (node (lf 55528894275619) (lf 1143997876692402200) (lf 55528894275619) (lf 55528894275619)) (node (lf 14564335813) (lf 981901273039798330) (lf 14564335813) (lf 14564335813)) (node (lf 65428391780391) (lf 16845832240) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 385055) (lf 3219847) (lf 385055) (lf 385055)) (node (lf 26941055082509) (lf 1026938369496236060) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 9150611997831264501844) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129454063665) (lf 693629116385280008) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7822230218758660702340) (lf 1080962875676033076) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 101717107957927) (lf 8412634126500250615852) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232641372183) (lf 9372063007504822370404) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153058410315284696) (lf 1071957876316946452) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 120407194820755) (lf 7896017195049270280216) (lf 120407194820755) (lf 120407194820755)) (node (lf 12752191648) (lf 8486457135990288580660) (lf 12752191648) (lf 12752191648)) (node (lf 53332690001951) (lf 1130517865746268182) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260687) (lf 101166479032362) (lf 3260687) (lf 3260687)))) (node (node (node (lf 11074183301) (lf 3227993) (lf 11074183301) (lf 11074183301)) (node (lf 125906229436549) (lf 819754091852234780) (lf 125906229436549) (lf 125906229436549)) (node (lf 99740291233317385855918090) (lf 1080987063388209210) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9076870067985174806694) (lf 138004682702958) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1140957193) (lf 918817891967762439) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 1035953265466703900) (lf 4228243499) (lf 4228243499)) (node (lf 16175079633) (lf 8412724221582542372950) (lf 16175079633) (lf 16175079633)) (node (lf 811059) (lf 5903624713299868942348) (lf 811059) (lf 811059))) (node (node (lf 6715326495144419672198) (lf 136348502523962) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 9076653869361651826838) (lf 8486484153190006341676) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106603545) (lf 1130496974085505032) (lf 48934106603545) (lf 48934106603545)) (node (lf 2089087) (lf 972878684648833046) (lf 2089087) (lf 2089087))) (node (node (lf 4228128799) (lf 1035911484024504344) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 8486511179185817124916) (lf 14161633475) (lf 14161633475)) (node (lf 1585320401457315920) (lf 137999044821018) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293467) (lf 104465953521726) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1188959098322862084) (lf 3424613) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 8486322024707295297670) (lf 1026920777309929500) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495239061920104460) (lf 9150539935839179931724) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906480301) (lf 1130517868967493702) (lf 15906480301) (lf 15906480301))) (node (node (lf 936836693155217544) (lf 112155286536199) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 11216124826914795126800) (lf 7527082324569524437036) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916691) (lf 9372026971011221946454) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 6272586616372495335436) (lf 1728691) (lf 1728691))) (node (node (lf 10330573015638421454868) (lf 125353386131556) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 16711622809) (lf 9150666019036560490540) (lf 16711622809) (lf 16711622809)) (node (lf 15101272279) (lf 1130493675819008012) (lf 15101272279) (lf 15101272279)) (node (lf 2105593) (lf 101165405372442) (lf 2105593) (lf 2105593))) (node (node (lf 53328528793625) (lf 954846691000483864) (lf 53328528793625) (lf 53328528793625)) (node (lf 125907840311491) (lf 100062672142390) (lf 125907840311491) (lf 125907840311491)) (node (lf 1859683) (lf 137999715532836) (lf 1859683) (lf 1859683)) (node (lf 3309867) (lf 12348883038) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 114356189380688) (lf 1106053)) (node (lf 3422904355) (lf 9150593950447406153752) (lf 3422904355) (lf 3422904355)) (node (lf 14430101703) (lf 8855464076158700388406) (lf 14430101703) (lf 14430101703)) (node (lf 1099008066820260036) (lf 1130534359494672422) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 918828891648401540) (lf 3482023) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 95669055742114) (lf 1117004865827602460) (lf 95669055742114) (lf 95669055742114)) (node (lf 7449731147) (lf 9371909876321398472788) (lf 7449731147) (lf 7449731147)) (node (lf 140203773452495) (lf 5682227753418909384712) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 83417800140907063963435012) (lf 98965106671668) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1098979476296319124) (lf 981879282807029804) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9003002018649834406084) (lf 9150621011627589025888) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783975) (lf 6125039689778361270292) (lf 17114783975) (lf 17114783975))) (node (node (lf 7969822190145161576584) (lf 6641602569237720039448) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 11732412989545260630046) (lf 1116991671687921716) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 9224362949183415074970) (lf 134700107366420) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260681) (lf 101166210596902) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1409392645) (lf 3260753) (lf 1409392645) (lf 1409392645)) (node (lf 12148056227) (lf 819749693805658140) (lf 12148056227) (lf 12148056227)) (node (lf 118761216065732) (lf 1117009263874179130) (lf 118761216065732) (lf 118761216065732)) (node (lf 131407143526599) (lf 138002265882672) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1187975) (lf 3408255) (lf 1187975) (lf 1187975)) (node (lf 130303739125901) (lf 1144031961552699420) (lf 130303739125901) (lf 130303739125901)) (node (lf 101553901350691461298487312) (lf 9371981933915436531796) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 132507192107217) (lf 747672311242735624) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 30238247673875) (lf 963870384875814966) (lf 30238247673875) (lf 30238247673875)) (node (lf 101717107859607) (lf 9150503889449974857772) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 9150666050922397696102) (lf 119311441649815) (lf 119311441649815)) (node (lf 1153058410180837560) (lf 972858889681436692) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 14631002258) (lf 8486313005409049673752) (lf 14631002258) (lf 14631002258)) (node (lf 17181376672) (lf 8043744285419708792884) (lf 17181376672) (lf 17181376672)) (node (lf 69825364451407) (lf 1130491477735243802) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227925) (lf 972870984980430890) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1105927) (lf 3440987) (lf 1105927) (lf 1105927)) (node (lf 56628540203047) (lf 963869282075574300) (lf 56628540203047) (lf 56628540203047)) (node (lf 120410282221763) (lf 1080989262411497530) (lf 120410282221763) (lf 120410282221763)) (node (lf 66528037642341) (lf 1130517868430622782) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 2214731785) (lf 1080947482513244184) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 1144039658134208540) (lf 7449600047) (lf 7449600047)) (node (lf 8855446076609906966672) (lf 9150593984532266614870) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2056437) (lf 666609713886167052) (lf 2056437) (lf 2056437))) (node (node (lf 7896026205551422750854) (lf 1117009264881107028) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 101717107974297) (lf 9150593961442522431532) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526963769429) (lf 1130512367248523272) (lf 66526963769429) (lf 66526963769429)) (node (lf 1720444884563509310) (lf 7969885235038023893014) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 6375596059) (lf 1143997876692008984) (lf 6375596059) (lf 6375596059)) (node (lf 55531042021443) (lf 8855464075059188760628) (lf 55531042021443) (lf 55531042021443)) (node (lf 1585320401054597152) (lf 1130494776672829472) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277089) (lf 108863999950918) (lf 3277089) (lf 3277089)))) (node (node (node (lf 10268844169) (lf 3424615) (lf 10268844169) (lf 10268844169)) (node (lf 12416491657) (lf 116553870163996) (lf 12416491657) (lf 12416491657)) (node (lf 114912724033677) (lf 9150593979034708475980) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826572574827) (lf 1130517869235929162) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1812127763) (lf 123154362794012) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 8412526040109193527340) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 8855446081551400173658) (lf 14698569923) (lf 14698569923)) (node (lf 2007253) (lf 828753600296828940) (lf 2007253) (lf 2007253))) (node (node (lf 84122774184073) (lf 139647037456490) (lf 84122774184073) (lf 84122774184073)) (node (lf 3959775259) (lf 7527091336166825705524) (lf 3959775259) (lf 3959775259)) (node (lf 123709622493337) (lf 138001058463756) (lf 123709622493337) (lf 123709622493337)) (node (lf 3162371) (lf 828753601639006240) (lf 3162371) (lf 3162371))) (node (node (lf 10625473221738958618640) (lf 8043744270026546003992) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15369674949) (lf 7896161326730020814902) (lf 15369674949) (lf 15369674949)) (node (lf 7181492323) (lf 1130517866685792292) (lf 7181492323) (lf 7181492323)) (node (lf 3309873) (lf 909834883848290372) (lf 3309873) (lf 3309873)))))) (node (node (node (node (node (lf 155653) (lf 3408183) (lf 8781560015069509140550) (lf 155653)) (node (lf 15100813471) (lf 8855401009271242670104) (lf 15100813471) (lf 15100813471)) (node (lf 125908377182341) (lf 8855401025763917086774) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007363) (lf 1130496976098770982) (lf 15504007363) (lf 15504007363))) (node (node (lf 352267) (lf 3391851) (lf 352267) (lf 352267)) (node (lf 12349390984) (lf 126450682773532) (lf 12349390984) (lf 12349390984)) (node (lf 8707800064226900869260) (lf 8855473095452583051340) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826572574799) (lf 1130522267685158992) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10403111059) (lf 126450682527755) (lf 10403111059) (lf 10403111059)) (node (lf 12148170915) (lf 819749694074175532) (lf 12148170915) (lf 12148170915)) (node (lf 1531272257522516036) (lf 1035947768177016922) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 8121147479) (lf 972878683977744396) (lf 8121147479) (lf 8121147479))) (node (node (lf 101715094462601) (lf 918817891967795224) (lf 101715094462601) (lf 101715094462601)) (node (lf 483373) (lf 8855256909476329340980) (lf 483373) (lf 483373)) (node (lf 16711884953) (lf 137998105296908) (lf 16711884953) (lf 16711884953)) (node (lf 3252619) (lf 828753601907441700) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335431) (lf 3293511) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 9150611964845915668504) (lf 11476983971) (lf 11476983971)) (node (lf 8486466157489704943750) (lf 9372026953419035902006) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 1130512369530224682) (lf 1892455) (lf 1892455))) (node (node (lf 253969) (lf 3408249) (lf 253969) (lf 253969)) (node (lf 1417261) (lf 1026937269984591900) (lf 1417261) (lf 1417261)) (node (lf 14027448519) (lf 8412724220483030745172) (lf 14027448519) (lf 14027448519)) (node (lf 1144046262788145326) (lf 828743704423596040) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 99516071190661) (lf 981883683873701940) (lf 99516071190661) (lf 99516071190661)) (node (lf 34638307680295) (lf 1080958476085575724) (lf 34638307680295) (lf 34638307680295)) (node (lf 1761367) (lf 8855473108646722584676) (lf 1761367) (lf 1761367)) (node (lf 16577650871) (lf 101165002260500) (lf 16577650871) (lf 16577650871))) (node (node (lf 50029859659795) (lf 8043555118842196099096) (lf 50029859659795) (lf 50029859659795)) (node (lf 12819292319) (lf 8412634130898297126964) (lf 12819292319) (lf 12819292319)) (node (lf 15101305045) (lf 1130494776001740822) (lf 15101305045) (lf 15101305045)) (node (lf 3244301) (lf 891803991993270310) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3473749) (lf 9463472261) (lf 9463472261)) (node (lf 12148121765) (lf 1008900880973791260) (lf 12148121765) (lf 12148121765)) (node (lf 118761216049288) (lf 1144031961552699450) (lf 118761216049288) (lf 118761216049288)) (node (lf 131407143297191) (lf 138004682096688) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433735) (lf 136348502523915) (lf 1433735) (lf 1433735)) (node (lf 129753983254668) (lf 1080983764853276700) (lf 129753983254668) (lf 129753983254668)) (node (lf 16174948559) (lf 9372026969911710318676) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011731837136) (lf 891787499318853640) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 84023517546408279848181766) (lf 1080963975187660854) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 105015642742935) (lf 9150539918246993887276) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108004270019068054) (lf 9372063014101892137072) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 2056413) (lf 7969714098252183502870) (lf 2056413) (lf 2056413))) (node (node (lf 15944730714125) (lf 7896026202248525037592) (lf 15944730714125) (lf 15944730714125)) (node (lf 13356277955) (lf 9371909858729212428340) (lf 13356277955) (lf 13356277955)) (node (lf 105785658228184424395685918) (lf 138001058578458) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3293463) (lf 972891874627551280) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1122439) (lf 3375457) (lf 1122439) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 98963160465436) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119860459299010) (lf 1117019159478976570) (lf 119860459299010) (lf 119860459299010)) (node (lf 1630363545429098538) (lf 1130514570298343492) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 5436219409) (lf 94560953008139) (lf 5436219409) (lf 5436219409)) (node (lf 16040452263) (lf 131948912394268) (lf 16040452263) (lf 16040452263)) (node (lf 5704933395) (lf 9371972927815693402198) (lf 5704933395) (lf 5704933395)) (node (lf 2023635) (lf 7453151215494289850380) (lf 2023635) (lf 2023635))) (node (node (lf 18143619768329) (lf 1026940570868416602) (lf 18143619768329) (lf 18143619768329)) (node (lf 12416639129) (lf 1035922479409578028) (lf 12416639129) (lf 12416639129)) (node (lf 12691900403601495457816) (lf 137997836943368) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 1153061709118554302) (lf 972859989864153110) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 10805829783) (lf 8855355973274968883224) (lf 10805829783) (lf 10805829783)) (node (lf 11953940561512599404548) (lf 1144013269855191092) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 141302345375905) (lf 1130514567882424352) (lf 141302345375905) (lf 141302345375905)) (node (lf 3260711) (lf 111063023288394) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 155659) (lf 3277119) (lf 1071965570348073030) (lf 155659)) (node (lf 1008894837821472912) (lf 981868288764755992) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12027736546106338197510) (lf 8412697182392592056374) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 55531981545509) (lf 1130507971215212582) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 80999653353768227677749252) (lf 3244399) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 139646432919580) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 8043744303011894837332) (lf 1695823) (lf 1695823)) (node (lf 110621361578709332567638062) (lf 138003205570648) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 14161240211) (lf 139647037456412) (lf 14161240211) (lf 14161240211)) (node (lf 1482805) (lf 8264961094718503436332) (lf 1482805) (lf 1482805)) (node (lf 1531272257522401300) (lf 1080983764853407834) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 7986798679) (lf 972854492306014220) (lf 7986798679) (lf 7986798679))) (node (node (lf 119307817394325) (lf 1008889885857382424) (lf 119307817394325) (lf 119307817394325)) (node (lf 368669) (lf 963869282075623476) (lf 368669) (lf 368669)) (node (lf 50033349713947) (lf 1130493676355878932) (lf 50033349713947) (lf 50033349713947)) (node (lf 3482023) (lf 101166210220070) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597603) (lf 3260747) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 9371981900930087698456) (lf 15235113123) (lf 15235113123)) (node (lf 14564335815) (lf 1117004865827602490) (lf 14564335815) (lf 14564335815)) (node (lf 61029808365639) (lf 138000118562858) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 647179) (lf 3506553) (lf 647179) (lf 647179)) (node (lf 3020251173) (lf 1117009263874179100) (lf 3020251173) (lf 3020251173)) (node (lf 16040714439) (lf 9371954912317672259668) (lf 16040714439) (lf 16040714439)) (node (lf 62129856913489) (lf 7969669054559328321544) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 810731505810817156) (lf 1026919677798285323) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11437512784544503578646) (lf 7896125292435443646508) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232641470535) (lf 1144039658134257764) (lf 52232641470535) (lf 52232641470535)) (node (lf 206716307161192) (lf 972878684514615316) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 85232590831888008332066826) (lf 810731499703140376) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1144019320927797406) (lf 7896161325630509187124) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332690034775) (lf 1130507970141470742) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162383) (lf 972868785286086694) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 10000375941) (lf 10000375941)) (node (lf 15369412773) (lf 1080958476085461020) (lf 15369412773) (lf 15369412773)) (node (lf 58829979607107) (lf 1080983764853276730) (lf 58829979607107) (lf 58829979607107)) (node (lf 1071983720075411622) (lf 138002669437008) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1695919) (lf 810731499300257803) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 1080987063388209180) (lf 4228259887) (lf 4228259887)) (node (lf 14027432081) (lf 8855419057754612645974) (lf 14027432081) (lf 14027432081)) (node (lf 974931) (lf 74773770780680) (lf 974931) (lf 974931))) (node (node (lf 100615985504407) (lf 119855827861562) (lf 100615985504407) (lf 100615985504407)) (node (lf 9076653869361651925158) (lf 9150548925446248644652) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1777753) (lf 1130491476527284232) (lf 1777753) (lf 1777753)) (node (lf 2007277) (lf 7969741119849947774998) (lf 2007277) (lf 2007277))) (node (node (lf 1302559) (lf 963853888912834584) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 8855419039062914973748) (lf 13624729795) (lf 13624729795)) (node (lf 53332690018337) (lf 1130514567479771162) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162395) (lf 891817192172601406) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1122313) (lf 3514795) (lf 1122313) (lf 1122313)) (node (lf 12282355879) (lf 100059450884124) (lf 12282355879) (lf 12282355879)) (node (lf 44535388921869) (lf 139646433312826) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175177901) (lf 138001863475268) (lf 16175177901) (lf 16175177901))) (node (node (lf 10805715081) (lf 3892543495) (lf 10805715081) (lf 10805715081)) (node (lf 62125695672337) (lf 1144046255204073500) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430150867) (lf 9371981935014948159574) (lf 14430150867) (lf 14430150867)) (node (lf 2056371) (lf 666609717644263436) (lf 2056371) (lf 2056371))) (node (node (lf 48930482233365) (lf 1117015860944044043) (lf 48930482233365) (lf 48930482233365)) (node (lf 16711622837) (lf 1080958476085968940) (lf 16711622837) (lf 16711622837)) (node (lf 14564384981) (lf 1130485979237498892) (lf 14564384981) (lf 14564384981)) (node (lf 2105599) (lf 828753601236353050) (lf 2105599) (lf 2105599))) (node (node (lf 12819095703) (lf 8265096191712208519192) (lf 12819095703) (lf 12819095703)) (node (lf 14295802051) (lf 981884780365168694) (lf 14295802051) (lf 14295802051)) (node (lf 1153045214430625952) (lf 1130534359092019232) (lf 1153045214430625952) (lf 1153045214430625952)) (node (lf 3195179) (lf 118759604600920) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 548883) (lf 3195205) (lf 1071967769371410506) (lf 548883)) (node (lf 2886000675) (lf 8486511163792654336024) (lf 2886000675) (lf 2886000675)) (node (lf 13893165251) (lf 9371927874227233570870) (lf 13893165251) (lf 13893165251)) (node (lf 1603336999258325028) (lf 1130522264866586662) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112711552835717) (lf 3408241) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884478223274941366282) (lf 1035940071326973980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 963886875604074580) (lf 7449747535) (lf 7449747535)) (node (lf 132507192058031) (lf 138004682096734) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 46731190542357) (lf 981879282806915079) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517816152213) (lf 918828887084318764) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237781) (lf 9372063002007264231514) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712130791) (lf 7969669061156398088212) (lf 16712130791) (lf 16712130791))) (node (node (lf 6789122479188201341064) (lf 1080947480969052184) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823216705567) (lf 1035926877187293236) (lf 69823216705567) (lf 69823216705567)) (node (lf 1126020867820241098) (lf 1130514567077117972) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3178761) (lf 909828290939273254) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 1409359877) (lf 1409359877)) (node (lf 55528894341157) (lf 9150666008041444212760) (lf 55528894341157) (lf 55528894341157)) (node (lf 14027366537) (lf 1026937269984591930) (lf 14027366537) (lf 14027366537)) (node (lf 61029808136231) (lf 138001460478000) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647199) (lf 3416479) (lf 647199) (lf 647199)) (node (lf 3020201997) (lf 117654858416156) (lf 3020201997) (lf 3020201997)) (node (lf 62127843418129) (lf 1035944469642133588) (lf 62127843418129) (lf 62127843418129)) (node (lf 1657386792662138960) (lf 828750301493461000) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 954862087049461892) (lf 1116991672695062580) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 101717107957911) (lf 8486421102795223040044) (lf 101717107957911) (lf 101717107957911)) (node (lf 103367511432038939215151174) (lf 1080990361923174502) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315284664) (lf 891794096388620308) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10604470418) (lf 8043591147639215128600) (lf 10604470418) (lf 10604470418)) (node (lf 17181425848) (lf 8855392017465150701620) (lf 17181425848) (lf 17181425848)) (node (lf 69825498701903) (lf 137998776385558) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293455) (lf 101166479114282) (lf 3293455) (lf 3293455)))) (node (node (node (lf 13221666949) (lf 3277145) (lf 13221666949) (lf 13221666949)) (node (lf 8412526040113556504708) (lf 98959939239964) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291233317385788735498) (lf 1144037459110920250) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454243941) (lf 1130511271360757822) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 2214731789) (lf 954846692946640920) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 125351439925276) (lf 7449468971) (lf 7449468971)) (node (lf 15101206673) (lf 8486511197877514797142) (lf 15101206673) (lf 15101206673)) (node (lf 679987) (lf 6051198665889813790732) (lf 679987) (lf 679987))) (node (node (lf 7895918115861830975622) (lf 139647037456442) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653868811560468630) (lf 981879283881033772) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769431) (lf 137997836484616) (lf 66526963769431) (lf 66526963769431)) (node (lf 69826438225983) (lf 101165136855062) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 6375612447) (lf 83569997725720) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 8855446060660679245876) (lf 15235375299) (lf 15235375299)) (node (lf 1585320401457315872) (lf 137999044902938) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326235) (lf 909834889216999492) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1188963496369373188) (lf 3457381) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12416508069) (lf 1080963973643681820) (lf 12416508069) (lf 12416508069)) (node (lf 114912724082885) (lf 8265105227498765598796) (lf 114912724082885) (lf 114912724082885)) (node (lf 1080994217999302828) (lf 138001997611078) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1204243) (lf 112155286536203) (lf 1204243) (lf 1204243)) (node (lf 11216124826914795126800) (lf 7822230229749414133804) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14698602707) (lf 9372062999808240975958) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056518695862450) (lf 7453178237092054122508) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10330573015638421454856) (lf 1080990363466727526) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 4228341811) (lf 9372026947921477763116) (lf 4228341811) (lf 4228341811)) (node (lf 16711885015) (lf 1130494775330652172) (lf 16711885015) (lf 16711885015)) (node (lf 17248952545) (lf 972862188216320026) (lf 17248952545) (lf 17248952545))) (node (node (lf 53328528777241) (lf 8855392002071987912728) (lf 53328528777241) (lf 53328528777241)) (node (lf 125908377182403) (lf 1080963973643714614) (lf 125908377182403) (lf 125908377182403)) (node (lf 6913040483) (lf 138001058660388) (lf 6913040483) (lf 6913040483)) (node (lf 3178801) (lf 130854232637534) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 1071975465952723032) (lf 1204357)) (node (lf 11208532131) (lf 9371954879332323426328) (lf 11208532131) (lf 11208532131)) (node (lf 15503843527) (lf 1035927976967716918) (lf 15503843527) (lf 15503843527)) (node (lf 1099008066820260004) (lf 138000118186026) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 112161729937549) (lf 3359091) (lf 112161729937549) (lf 112161729937549)) (node (lf 95669055742114) (lf 1144026463994478620) (lf 95669055742114) (lf 95669055742114)) (node (lf 6375989319) (lf 8265123246295321624660) (lf 6375989319) (lf 6375989319)) (node (lf 140203773452463) (lf 5903588682303826657288) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 83418980732527781374738436) (lf 918833285130780679) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9002839869819446395028) (lf 1008900880973905964) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003002018649834406036) (lf 9371981940512506298464) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783959) (lf 828750302298767380) (lf 17114783959) (lf 17114783959))) (node (node (lf 7969822190145161560200) (lf 774702702684110872) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 11732696719070832476190) (lf 1144013269854797876) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 1126020317460381850) (lf 1130534358286712852) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293449) (lf 101166210678822) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483134469) (lf 3293521) (lf 2483134469) (lf 2483134469)) (node (lf 15369281699) (lf 94561892663324) (lf 15369281699) (lf 15369281699)) (node (lf 972891882010476680) (lf 1144030862041055290) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 131407143526567) (lf 138002668585008) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1302673) (lf 3441023) (lf 1302673) (lf 1302673)) (node (lf 130303739076749) (lf 1008926169741606940) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716473473078771728) (lf 1080980466318524500) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 141303419363537) (lf 891813890416492552) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 30238650343447) (lf 1026920779659116598) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802102669479) (lf 9371864818334892130348) (lf 135802102669479) (lf 135802102669479)) (node (lf 118211661586583) (lf 9372026979807314968678) (lf 118211661586583) (lf 118211661586583)) (node (lf 2089211) (lf 972858890352525332) (lf 2089211) (lf 2089211))) (node (node (lf 119857371898002) (lf 8855247886883911794712) (lf 119857371898002) (lf 119857371898002)) (node (lf 1597507) (lf 8265105214304626065460) (lf 1597507) (lf 1597507)) (node (lf 69825364451359) (lf 1130493676758532122) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162391) (lf 1071950177185284138) (lf 3162391) (lf 3162391)))) (node (node (node (lf 73735) (lf 3473755) (lf 73735) (lf 73735)) (node (lf 10846928735012479320070) (lf 981883680853491740) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410416439491) (lf 1117018059967332410) (lf 120410416439491) (lf 120410416439491)) (node (lf 1621357445551800420) (lf 1130522266477199422) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 3288473609) (lf 1116976279532273688) (lf 3288473609) (lf 3288473609)) (node (lf 11745452199) (lf 126450951569436) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 8486529212276024311894) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 828743704692031500) (lf 2007251) (lf 2007251))) (node (node (lf 1253401) (lf 1144030862645379156) (lf 1253401) (lf 1253401)) (node (lf 136901614297269) (lf 9371954890327439704108) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332287332377) (lf 1130514566271811592) (lf 53332287332377) (lf 53332287332377)) (node (lf 140204310388927) (lf 891795195900248086) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 4228112407) (lf 7896125281440327368728) (lf 4228112407) (lf 4228112407)) (node (lf 55531042086981) (lf 9371972909123995729972) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890961569) (lf 1130496975696117792) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195173) (lf 108864000032838) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1187977) (lf 3457383) (lf 1187977) (lf 1187977)) (node (lf 101166211170440) (lf 117653516009500) (lf 101166211170440) (lf 101166211170440)) (node (lf 121510062301325) (lf 8486529206778466173004) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129856929871) (lf 1130522267282505802) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10134659219) (lf 123151744991243) (lf 10134659219) (lf 10134659219)) (node (lf 3691421747) (lf 8486313016404165951532) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 9150593986731289870426) (lf 14698569875) (lf 14698569875)) (node (lf 2007221) (lf 765688909446594572) (lf 2007221) (lf 2007221))) (node (node (lf 119307280507029) (lf 1144050653854679160) (lf 119307280507029) (lf 119307280507029)) (node (lf 34638576115755) (lf 7822239241346715402292) (lf 34638576115755) (lf 34638576115755)) (node (lf 16711885013) (lf 1130507969470382092) (lf 16711885013) (lf 16711885013)) (node (lf 3187075) (lf 101165807943712) (lf 3187075) (lf 3187075))) (node (node (lf 87046200935750735069642768) (lf 8265105198911463276568) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14295801989) (lf 8855392018564662329398) (lf 14295801989) (lf 14295801989)) (node (lf 7181459523) (lf 1130522264732368932) (lf 7181459523) (lf 7181459523)) (node (lf 3326257) (lf 1071964470836527172) (lf 3326257) (lf 3326257)))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 936857581124190278) (lf 286725)) (node (lf 10805780625) (lf 9150548914451132366872) (lf 10805780625) (lf 10805780625)) (node (lf 8412670172895966150788) (lf 9150548930943806783542) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007331) (lf 137999849750566) (lf 15504007331) (lf 15504007331))) (node (node (lf 614411) (lf 3441003) (lf 614411) (lf 614411)) (node (lf 12349374600) (lf 7114014748) (lf 12349374600) (lf 12349374600)) (node (lf 8707854109071898132620) (lf 9150621000632472748108) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 69826438324327) (lf 138002668699728) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 12013723795) (lf 7113768967) (lf 12013723795) (lf 12013723795)) (node (lf 12148170899) (lf 7527091331768779194412) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522515988) (lf 8855473103149164445786) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 8121147447) (lf 101164465848332) (lf 8121147447) (lf 8121147447))) (node (node (lf 119307280507017) (lf 954846689523630104) (lf 119307280507017) (lf 119307280507017)) (node (lf 483357) (lf 9371765743541136310324) (lf 483357) (lf 483357)) (node (lf 9150593986187843240088) (lf 1130534357749841932) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3260675) (lf 101166076461092) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1597575) (lf 3342663) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 1035911484293300248) (lf 12013854883) (lf 12013854883)) (node (lf 14027382981) (lf 981896874993221690) (lf 14027382981) (lf 14027382981)) (node (lf 61029942616135) (lf 1130514568553513002) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 385041) (lf 3424633) (lf 385041) (lf 385041)) (node (lf 26941055131685) (lf 1035944469373550620) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 8486511196778003169364) (lf 16040730831) (lf 16040730831)) (node (lf 9372026984762097385646) (lf 7969660047360073564168) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 117108257235077) (lf 1008905281637974068) (lf 117108257235077) (lf 117108257235077)) (node (lf 30239992635415) (lf 1116987273641410604) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232775721031) (lf 9150621013826612281444) (lf 52232775721031) (lf 52232775721031)) (node (lf 9372063017957162926262) (lf 81370840170516) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 50031738740763) (lf 8264916047727113371672) (lf 50031738740763) (lf 50031738740763)) (node (lf 17114325175) (lf 8486421107193269551156) (lf 17114325175) (lf 17114325175)) (node (lf 15101305037) (lf 1130496975025029142) (lf 15101305037) (lf 15101305037)) (node (lf 3260685) (lf 909818391173873702) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10000343173) (lf 3490133) (lf 10000343173) (lf 10000343173)) (node (lf 11611185285) (lf 1026915279751708700) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 1008926169741606970) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 138001461477438) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695879) (lf 83571943637016) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 1026943867054456860) (lf 1433647) (lf 1433647)) (node (lf 132506252353743) (lf 8412697199984778100822) (lf 132506252353743) (lf 132506252353743)) (node (lf 140753663541456) (lf 909801898499457032) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 84023517546408279781031942) (lf 1080963973643681803) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802505322663) (lf 9371900847131911159852) (lf 135802505322663) (lf 135802505322663)) (node (lf 9076770979996205891734) (lf 1130480481410842632) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2105589) (lf 720658410730946582) (lf 2105589) (lf 2105589))) (node (node (lf 18143888187405) (lf 9150404799263056248856) (lf 18143888187405) (lf 18143888187405)) (node (lf 13624713411) (lf 8265123228703135580212) (lf 13624713411) (lf 13624713411)) (node (lf 105785658223678075989245982) (lf 1130507970409906202) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3326231) (lf 118754235842608) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1237127) (lf 3408225) (lf 1237127) (lf 1237127)) (node (lf 11745419427) (lf 1080962874132037660) (lf 11745419427) (lf 11745419427)) (node (lf 119860593516738) (lf 1144040757645852730) (lf 119860593516738) (lf 119860593516738)) (node (lf 1630361895557480490) (lf 1130517868833275972) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 9731940489) (lf 98959536390151) (lf 9731940489) (lf 9731940489)) (node (lf 16040583343) (lf 136347495776284) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 1035945569153761366) (lf 6107619411) (lf 6107619411)) (node (lf 2023603) (lf 7674512144379207122956) (lf 2023603) (lf 2023603))) (node (node (lf 48930482233367) (lf 119853881704455) (lf 48930482233367) (lf 48930482233367)) (node (lf 1515701) (lf 8855473077860397006892) (lf 1515701) (lf 1515701)) (node (lf 12691900407449987498008) (lf 1130534357481406472) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 17249067257) (lf 82470352175126) (lf 17249067257) (lf 17249067257))) (node (node (lf 12819112095) (lf 9150503878454858579992) (lf 12819112095) (lf 12819112095)) (node (lf 11953940565910645915652) (lf 9150666023434607001652) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1153045214430691536) (lf 1130517866417356832) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3309863) (lf 114361558089808) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286731) (lf 3350935) (lf 936859779476357194) (lf 286731)) (node (lf 1335331) (lf 9150566928849641881624) (lf 1335331) (lf 1335331)) (node (lf 12027736550504384708614) (lf 8486484158687564480566) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 57731139018789) (lf 1130512369261789222) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000833945388945089052676) (lf 3285391) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32438747488291) (lf 954875276826345500) (lf 32438747488291) (lf 32438747488291)) (node (lf 5436465227) (lf 8265105231896812109908) (lf 5436465227) (lf 5436465227)) (node (lf 110621361578709332299202606) (lf 138003205652568) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7748434236364146507923) (lf 819749699241558060) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557187621) (lf 8486322023603420708908) (lf 3557187621) (lf 3557187621)) (node (lf 119311307530437) (lf 1144034160576118874) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798647) (lf 76972794036236) (lf 7986798647) (lf 7986798647))) (node (node (lf 119309428007061) (lf 1026904284635299864) (lf 119309428007061) (lf 119309428007061)) (node (lf 1564735) (lf 981883680853540916) (lf 1564735) (lf 1564735)) (node (lf 1558297154224275530) (lf 1130496974890811412) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3514795) (lf 855785095410728998) (lf 3514795) (lf 3514795)))) (node (node (node (lf 873787397950718084) (lf 3293515) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 8338730055520019054755) (lf 1080947480969691160) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027382921) (lf 1144026463994478650) (lf 14027382921) (lf 14027382921)) (node (lf 61029808365607) (lf 138000118644778) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 253959) (lf 3539321) (lf 253959) (lf 253959)) (node (lf 24741897609229) (lf 1144030862041055260) (lf 24741897609229) (lf 24741897609229)) (node (lf 1071971074416656582) (lf 8486529211176512684116) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856913457) (lf 675614717204676616) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 954846693886673028) (lf 1035926879402246196) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437512780695877238806) (lf 8043699245025388494892) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 47834326425623) (lf 9150666049822886068324) (lf 47834326425623) (lf 47834326425623)) (node (lf 206716307161176) (lf 101165002637332) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85232590957989897477251082) (lf 7527082313574408159256) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819308705) (lf 8043735278220454035508) (lf 12819308705) (lf 12819308705)) (node (lf 69825498701915) (lf 1130512368188047382) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211535) (lf 91266445197350) (lf 3211535) (lf 3211535)))) (node (node (node (lf 11074117765) (lf 3490135) (lf 11074117765) (lf 11074117765)) (node (lf 15369281669) (lf 1116987273641295900) (lf 15369281669) (lf 15369281669)) (node (lf 99739700883462732043010058) (lf 1144034160575987770) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1108012517094375590) (lf 138003206307928) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 927837191354318982) (lf 819738704125280280) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 7449485359) (lf 1117015860944044060) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353741) (lf 9150566962934502342742) (lf 132506252353741) (lf 132506252353741)) (node (lf 974899) (lf 5534689831825006821388) (lf 974899) (lf 974899))) (node (node (lf 118209782161559) (lf 126450682773515) (lf 118209782161559) (lf 118209782161559)) (node (lf 9076653869361651925142) (lf 9371909854331165917228) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348821) (lf 1130493675550572552) (lf 53332287348821) (lf 53332287348821)) (node (lf 1941725) (lf 747680007824130070) (lf 1941725) (lf 1941725))) (node (node (lf 2214846491) (lf 981868287690752024) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 9371927873127721943092) (lf 14161600707) (lf 14161600707)) (node (lf 53332689952801) (lf 1130517866014703642) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195163) (lf 936853188446388286) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9739988966106397196292) (lf 3375461) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503581351) (lf 963870381587218460) (lf 15503581351) (lf 15503581351)) (node (lf 42336231399437) (lf 1117024657037197370) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 1130534361507938372) (lf 15906676941) (lf 15906676941))) (node (node (lf 14026940553) (lf 9060171804) (lf 14026940553) (lf 14026940553)) (node (lf 1369121227842879504) (lf 6715425585324827770924) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698586323) (lf 1144031961552863318) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 8781316788803793485836) (lf 1859795) (lf 1859795))) (node (node (lf 48929945329673) (lf 1144037459715145824) (lf 48929945329673) (lf 48929945329673)) (node (lf 1515673) (lf 1116987273641803820) (lf 1515673) (lf 1515673)) (node (lf 136903762043093) (lf 1130488178260787212) (lf 136903762043093) (lf 136903762043093)) (node (lf 17249018097) (lf 972878684917268506) (lf 17249018097) (lf 17249018097))) (node (node (lf 855771900802187414) (lf 8412670144302153367576) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 15369543875) (lf 1008906378532044854) (lf 15369543875) (lf 15369543875)) (node (lf 1153045214162190496) (lf 1130494776941264932) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3244331) (lf 118759604682840) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 548899) (lf 3227973) (lf 972891875701358672) (lf 548899)) (node (lf 3422871587) (lf 1008889886529028120) (lf 3422871587) (lf 3422871587)) (node (lf 14430036163) (lf 1008906379203444790) (lf 14430036163) (lf 14430036163)) (node (lf 1603338648727093284) (lf 137999850127398) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 94567664820356) (lf 3441009) (lf 94567664820356) (lf 94567664820356)) (node (lf 90068884532267570048622602) (lf 112157300195356) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5302214727) (lf 8855401042256591503444) (lf 5302214727) (lf 5302214727)) (node (lf 140203907735759) (lf 138004682096744) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46732801155093) (lf 1144008871808172039) (lf 46732801155093) (lf 46732801155093)) (node (lf 101716973625493) (lf 954857684640153644) (lf 101716973625493) (lf 101716973625493)) (node (lf 119311307415701) (lf 9150612004428334268512) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130775) (lf 675621314274443284) (lf 16712130775) (lf 16712130775))) (node (node (lf 7969714099905612644488) (lf 1116976278524887064) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 69823216672815) (lf 98963160514612) (lf 69823216672815) (lf 69823216672815)) (node (lf 1126020867820241050) (lf 1130517865612050452) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3211529) (lf 936849888703545382) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923200854310916) (lf 9372062965723380514840) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14564237449) (lf 1035944469373550650) (lf 14564237449) (lf 14564237449)) (node (lf 108203214782563847118798918) (lf 138001863180336) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 647215) (lf 3359103) (lf 647215) (lf 647215)) (node (lf 95119232770189) (lf 1080981565829988380) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502292496) (lf 8855473099850629562452) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1657386792662138928) (lf 7969714090555602108424) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 954862087250813060) (lf 1144013270459334708) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 105015777091751) (lf 918828889097732140) (lf 105015777091751) (lf 105015777091751)) (node (lf 103367511432038939215151126) (lf 1117019159479009382) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9445854497302812229816) (lf 7674755343157132083220) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 119857371898002) (lf 8264952076524132401176) (lf 119857371898002) (lf 119857371898002)) (node (lf 140750240546976) (lf 9150539922645040398388) (lf 140750240546976) (lf 140750240546976)) (node (lf 52232909938767) (lf 137998776467478) (lf 52232909938767) (lf 52232909938767)) (node (lf 3326223) (lf 1071957877793341482) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221798021) (lf 3342681) (lf 13221798021) (lf 13221798021)) (node (lf 1368103) (lf 918833285130780700) (lf 1368103) (lf 1368103)) (node (lf 113813212455107) (lf 1035953265466703930) (lf 113813212455107) (lf 113813212455107)) (node (lf 66527500755045) (lf 1130512370872401982) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288473613) (lf 963853892201398296) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 1080989262411497500) (lf 4228243495) (lf 4228243495)) (node (lf 16174948497) (lf 1008923971389489238) (lf 16174948497) (lf 16174948497)) (node (lf 1666396739890462770) (lf 6124985642184786214924) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7896026202252887867526) (lf 1026932874287022156) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12416639157) (lf 9150566939844758159404) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348761) (lf 138001058430984) (lf 53332287348761) (lf 53332287348761)) (node (lf 1720444884563640414) (lf 101165136936982) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 2080595991) (lf 1080947480969297944) (lf 2080595991) (lf 2080595991)) (node (lf 8338874188302428700867) (lf 9371954894725486215220) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1585320401457250336) (lf 1130534358689366042) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178785) (lf 936856486981271620) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1188963496839159814) (lf 3506533) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 11208532105) (lf 1144014369366392860) (lf 11208532105) (lf 11208532105)) (node (lf 114912724082829) (lf 9371927886321861476428) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 138001997692998) (lf 1957999) (lf 1957999))) (node (node (lf 1543675923) (lf 116557292929052) (lf 1543675923) (lf 1543675923)) (node (lf 1369155862660497424) (lf 7896017206044386557996) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14430134467) (lf 8412724223781565628506) (lf 14430134467) (lf 14430134467)) (node (lf 2040053) (lf 7969687071156861091852) (lf 2040053) (lf 2040053))) (node (node (lf 10330573015638421438472) (lf 1080990361923141643) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 4228341803) (lf 9372062976718496792620) (lf 4228341803) (lf 4228341803)) (node (lf 14564384921) (lf 1130496974353940492) (lf 14564384921) (lf 14564384921)) (node (lf 2105585) (lf 972862188887408666) (lf 2105585) (lf 2105585))) (node (node (lf 53328528777233) (lf 9150539907251877609496) (lf 53328528777233) (lf 53328528777233)) (node (lf 14295867589) (lf 1144014369366425654) (lf 14295867589) (lf 14295867589)) (node (lf 7181475939) (lf 1130507971080994852) (lf 7181475939) (lf 7181475939)) (node (lf 3211569) (lf 130854232637544) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1335429) (lf 3211591) (lf 1071975465952804952) (lf 1335429)) (node (lf 11476967587) (lf 8486529178191163850776) (lf 11476967587) (lf 11476967587)) (node (lf 15503909063) (lf 8855473083357955145782) (lf 15503909063) (lf 15503909063)) (node (lf 1099004218327990436) (lf 138001058709546) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112161729912964) (lf 3391859) (lf 112161729912964) (lf 112161729912964)) (node (lf 11678351531) (lf 963886874261880860) (lf 11678351531) (lf 11678351531)) (node (lf 7449731143) (lf 8855419056655101018196) (lf 7449731143) (lf 7449731143)) (node (lf 1144046262788341966) (lf 630578721601978376) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 99516071190675) (lf 918833285130780683) (lf 99516071190675) (lf 99516071190675)) (node (lf 1098977826827436180) (lf 1026915279751823404) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9002984002601856041108) (lf 9372026976508780085344) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783927) (lf 7969714097152671875092) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269787) (lf 7527046284777389129752) (lf 1269787) (lf 1269787)) (node (lf 11732696719070564040734) (lf 7822338320538517733428) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101305051) (lf 1130488178931875862) (lf 15101305051) (lf 15101305051)) (node (lf 3326217) (lf 1071957877524906022) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4630618117) (lf 3342673) (lf 4630618117) (lf 4630618117)) (node (lf 99517413499043) (lf 918828887084204060) (lf 99517413499043) (lf 99517413499043)) (node (lf 114362498449544) (lf 981902372551442490) (lf 114362498449544) (lf 114362498449544)) (node (lf 127008828350631) (lf 138003205521456) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1433745) (lf 3473791) (lf 1433745) (lf 1433745)) (node (lf 95119165653132) (lf 1026940568519524380) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027448525) (lf 1117009263874359380) (lf 14027448525) (lf 14027448525)) (node (lf 1153054011731837136) (lf 972878683709308936) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 47832447000599) (lf 1035927978913873974) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669463) (lf 7896161321232462676012) (lf 135802102669463) (lf 135802102669463)) (node (lf 135804116066455) (lf 9372063008604333998182) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056411) (lf 828747003898052630) (lf 2056411) (lf 2056411))) (node (node (lf 18143888236565) (lf 9150395792063801491480) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 8412679166894570913844) (lf 4765294659) (lf 4765294659)) (node (lf 69825364418639) (lf 1130494776270176282) (lf 69825364418639) (lf 69825364418639)) (node (lf 3211543) (lf 118759604551728) (lf 3211543) (lf 3211543)))) (node (node (node (lf 188423) (lf 3490139) (lf 188423) (lf 188423)) (node (lf 10847144907794593103878) (lf 1008905279020367900) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 981897982156300482) (lf 1144039658134208570) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 61030076604459) (lf 138001460740158) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5435957257) (lf 1143997877296545816) (lf 5435957257) (lf 5435957257)) (node (lf 12819226795) (lf 1080990361923141660) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 1026938369899003990) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 7010429357724455305228) (lf 2007219) (lf 2007219))) (node (node (lf 18143619768341) (lf 981902375571374166) (lf 18143619768341) (lf 18143619768341)) (node (lf 1515703) (lf 8486529189186280128556) (lf 1515703) (lf 1515703)) (node (lf 66526426865689) (lf 1130517864806744072) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153061709118619886) (lf 909809595080851478) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 6375596055) (lf 8265060162915189489688) (lf 6375596055) (lf 6375596055)) (node (lf 55531042021381) (lf 8855473082258443518004) (lf 55531042021381) (lf 55531042021381)) (node (lf 123709890896033) (lf 137999447097376) (lf 123709890896033) (lf 123709890896033)) (node (lf 3162407) (lf 1071965575314260038) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253513) (lf 3309929) (lf 1253513) (lf 1253513)) (node (lf 12349391012) (lf 119852807700508) (lf 12349391012) (lf 12349391012)) (node (lf 121509793800333) (lf 8855464088253328293964) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129856929839) (lf 138002266046538) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10403094675) (lf 125351036682247) (lf 10403094675) (lf 10403094675)) (node (lf 3557187619) (lf 8855247897879028072492) (lf 3557187619) (lf 3557187619)) (node (lf 1744981) (lf 8486529214475047567450) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 882806691430170636) (lf 2023543) (lf 2023543))) (node (node (lf 88520954929289) (lf 774702701744455704) (lf 88520954929289) (lf 88520954929289)) (node (lf 34638576050203) (lf 7896026217641687826484) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564368537) (lf 1130512367516958732) (lf 14564368537) (lf 14564368537)) (node (lf 3195139) (lf 101165808025632) (lf 3195139) (lf 3195139))) (node (node (lf 10625756950164884652048) (lf 8412679151501408124952) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15369543813) (lf 9150539923744552026166) (lf 15369543813) (lf 15369543813)) (node (lf 15504023779) (lf 137999715909668) (lf 15504023779) (lf 15504023779)) (node (lf 3391797) (lf 7674755370644922777670) (lf 3391797) (lf 3391797)))))) (node (node (node (node (node (lf 548869) (lf 3211583) (lf 972886377472131142) (lf 548869)) (node (lf 15100813465) (lf 9371909843336049639448) (lf 15100813465) (lf 15100813465)) (node (lf 1630279) (lf 9371909859828724056118) (lf 1630279) (lf 1630279)) (node (lf 1035953273856082082) (lf 134702523793446) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1155085) (lf 3457387) (lf 1155085) (lf 1155085)) (node (lf 1400875) (lf 131948912001052) (lf 1400875) (lf 1400875)) (node (lf 8707854107422429315212) (lf 1117004865827848268) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438324303) (lf 138002668781648) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 14161207443) (lf 131950455947292) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 7896026213243641315372) (lf 12282388643) (lf 12282388643)) (node (lf 12544182333624451366932) (lf 9150621008329054142554) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 8523800679) (lf 1071957875780075532) (lf 8523800679) (lf 8523800679))) (node (node (lf 119309428007063) (lf 963853888912588824) (lf 119309428007063) (lf 119309428007063)) (node (lf 434221) (lf 918833285130829876) (lf 434221) (lf 434221)) (node (lf 1794139) (lf 1130488178797658132) (lf 1794139) (lf 1794139)) (node (lf 3318163) (lf 972867686445547556) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3162443) (lf 1335443) (lf 1335443)) (node (lf 15235080355) (lf 8855473066865280729112) (lf 15235080355) (lf 15235080355)) (node (lf 14564253893) (lf 1026932871938015290) (lf 14564253893) (lf 14564253893)) (node (lf 61029942616103) (lf 1130517867088445482) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 647185) (lf 3449251) (lf 647185) (lf 647185)) (node (lf 3288703019) (lf 116555346771996) (lf 3288703019) (lf 3288703019)) (node (lf 13893198023) (lf 8855446078252865290324) (lf 13893198023) (lf 13893198023)) (node (lf 1144045712428351662) (lf 666607518621007880) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 117110136316053) (lf 1026919677798285319) (lf 117110136316053) (lf 117110136316053)) (node (lf 34638307581975) (lf 1144008871808286764) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775720983) (lf 9371981942711529554020) (lf 52232775720983) (lf 52232775720983)) (node (lf 2039929) (lf 855785094202769428) (lf 2039929) (lf 2039929))) (node (node (lf 50031738707987) (lf 9150359763266782461976) (lf 50031738707987) (lf 50031738707987)) (node (lf 17114325167) (lf 8855355988668131672116) (lf 17114325167) (lf 17114325167)) (node (lf 14832804045) (lf 137998776008726) (lf 14832804045) (lf 14832804045)) (node (lf 3293453) (lf 8781559997477323096102) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11074084997) (lf 3539285) (lf 11074084997) (lf 11074084997)) (node (lf 15369347237) (lf 1035922479140667420) (lf 15369347237) (lf 15369347237)) (node (lf 58829979623499) (lf 1035947767908483130) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108016365720846534) (lf 138001998348358) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433759) (lf 810731499300257799) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 1035951066443415580) (lf 3288719403) (lf 3288719403)) (node (lf 15101206733) (lf 8486484176279750525014) (lf 15101206733) (lf 15101206733)) (node (lf 140753663525072) (lf 936823496263729160) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 100615582834835) (lf 1144014369970962486) (lf 100615582834835) (lf 100615582834835)) (node (lf 135802505322647) (lf 8265105209906579554348) (lf 135802505322647) (lf 135802505322647)) (node (lf 1108004270018969750) (lf 1130485978969063432) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2105581) (lf 828753600967917590) (lf 2105581) (lf 2105581))) (node (node (lf 2214830101) (lf 918817891968040984) (lf 2214830101) (lf 2214830101)) (node (lf 14161584323) (lf 8412697181293080428596) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 1130511268944838682) (lf 1843297) (lf 1843297)) (node (lf 3490073) (lf 1071975465952673840) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1368199) (lf 3440993) (lf 1368199) (lf 1368199)) (node (lf 12282290339) (lf 1116991671687872540) (lf 12282290339) (lf 12282290339)) (node (lf 1679437) (lf 131948912394298) (lf 1679437) (lf 1679437)) (node (lf 16175177957) (lf 1130522266879852612) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715085) (lf 98965106622492) (lf 10805715085) (lf 10805715085)) (node (lf 1071961176664260774) (lf 139646433312796) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839151171) (lf 8855473100950141190230) (lf 5839151171) (lf 5839151171)) (node (lf 2056419) (lf 7969660049559096819724) (lf 2056419) (lf 2056419))) (node (node (lf 48929945346057) (lf 1117012563415990362) (lf 48929945346057) (lf 48929945346057)) (node (lf 12416622745) (lf 9150620983040286703660) (lf 12416622745) (lf 12416622745)) (node (lf 12691900407449987481624) (lf 1103463281961631756) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 17249067249) (lf 1071939182069088278) (lf 17249067249) (lf 17249067249))) (node (node (lf 10671579287) (lf 7896161310237346398232) (lf 10671579287) (lf 10671579287)) (node (lf 11953940565911115702276) (lf 9372026952319524274228) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1013430876934635680) (lf 137999447474208) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3326247) (lf 114361558171728) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 936859780147445834) (lf 548875)) (node (lf 2617548835) (lf 9371927857734559154200) (lf 2617548835) (lf 2617548835)) (node (lf 12027736550504854511622) (lf 981884781439172662) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1603338648727339076) (lf 1130514568285077542) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 81000834017446539126980612) (lf 3309935) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831894059) (lf 1008918473160097820) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 8412679184486756958292) (lf 5436465223) (lf 5436465223)) (node (lf 140203907735783) (lf 1130534362850115672) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1220629) (lf 94561892663303) (lf 1220629) (lf 1220629)) (node (lf 3557072917) (lf 819749697295401004) (lf 3557072917) (lf 3557072917)) (node (lf 119311307530389) (lf 9150666044325327929434) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986667575) (lf 1071933684510867468) (lf 7986667575) (lf 7986667575))) (node (node (lf 101715631349897) (lf 1035911484024258584) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823216705591) (lf 1008905279020417076) (lf 69823216705591) (lf 69823216705591)) (node (lf 1558297154224275482) (lf 137998641790996) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3547567) (lf 882806693175001126) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3342667) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 1116976278525526040) (lf 1351717) (lf 1351717)) (node (lf 14564253833) (lf 963886874261880890) (lf 14564253833) (lf 14564253833)) (node (lf 56631493189671) (lf 1130534359763107882) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 647175) (lf 3187075) (lf 647175) (lf 647175)) (node (lf 3288703013) (lf 1008923970718318620) (lf 3288703013) (lf 3288703013)) (node (lf 1712209) (lf 8855464092651374805076) (lf 1712209) (lf 1712209)) (node (lf 62129856716849) (lf 5903651732698609958920) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 954862087250813074) (lf 98965107064884) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11437512784544503480342) (lf 8265060173910305767468) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 65427317907527) (lf 9372026978707803340900) (lf 65427317907527) (lf 65427317907527)) (node (lf 206716307046488) (lf 101165002719252) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 85232590957989897410068490) (lf 7822230218754297856024) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 17248542881) (lf 8412670159695316156468) (lf 17248542881) (lf 17248542881)) (node (lf 69825498701911) (lf 1130514567211335702) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244303) (lf 972878685991010346) (lf 3244303) (lf 3244303)))) (node (node (node (lf 13221601413) (lf 3178841) (lf 13221601413) (lf 13221601413)) (node (lf 99517413499013) (lf 1144008871808172060) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291179273090748661770) (lf 1026943867054456890) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1108016365720617126) (lf 16845832286) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1187857) (lf 83571943882776) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 1144037459110920220) (lf 3154468903) (lf 3154468903)) (node (lf 132505178579089) (lf 9371927891819419615318) (lf 132505178579089) (lf 132505178579089)) (node (lf 811091) (lf 5682263784414951669772) (lf 811091) (lf 811091))) (node (node (lf 118209782145171) (lf 9060565050) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076626847213796245654) (lf 8412697176895033917484) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426882133) (lf 1130494775062216712) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058959936815324) (lf 972859988790083606) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 2214846487) (lf 1026904284635545624) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 8412724202890844700724) (lf 15235342531) (lf 15235342531)) (node (lf 53332287299617) (lf 1130522264061280282) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277083) (lf 972881985465417790) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9739988966106397196292) (lf 3391845) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15503646887) (lf 1008906378532012060) (lf 15503646887) (lf 15503646887)) (node (lf 44535388872717) (lf 1144046255204073530) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 1130514570432561222) (lf 15906676909) (lf 15906676909))) (node (node (lf 14027071633) (lf 3892543499) (lf 14027071633) (lf 14027071633)) (node (lf 1369155862660497452) (lf 810742494819418156) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 14295916739) (lf 9150666042126304673878) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 828744804203675660) (lf 1859763) (lf 1859763))) (node (node (lf 48930482233353) (lf 1035953267681312868) (lf 48930482233353) (lf 48930482233353)) (node (lf 2039993) (lf 1144008871808679980) (lf 2039993) (lf 2039993)) (node (lf 119311441764505) (lf 1130491476795719692) (lf 119311441764505) (lf 119311441764505)) (node (lf 17249018081) (lf 101165405290522) (lf 17249018081) (lf 17249018081))) (node (node (lf 1318945) (lf 8486457120597125791768) (lf 1318945) (lf 1318945)) (node (lf 117111747289283) (lf 1026920777309962294) (lf 117111747289283) (lf 117111747289283)) (node (lf 9445746396616225063072) (lf 1130496975964553252) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3260715) (lf 1071975470918910040) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260741) (lf 8781623070961850581072) (lf 77978150488493595035746308)) (node (lf 6644097059) (lf 8855446045267516456984) (lf 6644097059) (lf 6644097059)) (node (lf 15503777987) (lf 8486529194683838267446) (lf 15503777987) (lf 15503777987)) (node (lf 130307497435301) (lf 137999850209318) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 112159850864772) (lf 3457393) (lf 112159850864772) (lf 112159850864772)) (node (lf 90068884532267569981440010) (lf 1080976068271767580) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 9150548947436481200212) (lf 6375989323) (lf 6375989323)) (node (lf 140203907735727) (lf 5460866824533992112136) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 46732801187861) (lf 819754097288069172) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098979476296319140) (lf 963864884029112364) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 121510330671253) (lf 9371972933313251541088) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130743) (lf 7969687075554907602964) (lf 16712130743) (lf 16712130743))) (node (node (lf 7969822186296669536392) (lf 1143997876691763224) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 69823216672799) (lf 1080962874132086836) (lf 69823216672799) (lf 69823216672799)) (node (lf 1126020867820175514) (lf 137998642167828) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3227913) (lf 972878685722574886) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 4630585349) (lf 4630585349)) (node (lf 11611185315) (lf 810742494416699420) (lf 11611185315) (lf 11611185315)) (node (lf 14564335753) (lf 1080980466318344250) (lf 14564335753) (lf 14564335753)) (node (lf 108203214782563847118798886) (lf 138001997414448) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 81605370723245044590002182) (lf 3383707) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130303739125925) (lf 1117010363385823260) (lf 130303739125925) (lf 130303739125925)) (node (lf 12396716465226540220432) (lf 9150621005030519259220) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1657386792259289136) (lf 828753600028393480) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1237015) (lf 954863185621057590) (lf 1237015) (lf 1237015)) (node (lf 105015777091735) (lf 8855355984270085161004) (lf 105015777091735) (lf 105015777091735)) (node (lf 103367511405016791359471638) (lf 1144040757645885542) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1121531563521802424) (lf 8781587009179482718228) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14631026843) (lf 8412526029114077249560) (lf 14631026843) (lf 14631026843)) (node (lf 17181425824) (lf 9371900851529957670964) (lf 17181425824) (lf 17181425824)) (node (lf 69825364451415) (lf 1130534358420930582) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195157) (lf 882798992432857130) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7231862348606289805445) (lf 3391835) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 56628540137507) (lf 954862082686615580) (lf 56628540137507) (lf 56628540137507)) (node (lf 120410416455883) (lf 125351439925306) (lf 120410416455883) (lf 120410416455883)) (node (lf 66528037642343) (lf 1130514569895690302) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5435957261) (lf 1035911486239457304) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 1117018059967332380) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353681) (lf 8855446079352376918102) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023669) (lf 6272559594774731063308) (lf 2023669) (lf 2023669))) (node (node (lf 7896026205551489900678) (lf 963886877550231636) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12416639157) (lf 8486511174787770613804) (lf 12416639157) (lf 12416639157)) (node (lf 66526426882073) (lf 1130507969201946632) (lf 66526426882073) (lf 66526426882073)) (node (lf 1720444884563640382) (lf 855766399552307222) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 4228112411) (lf 1116976278525132824) (lf 4228112411) (lf 4228112411)) (node (lf 1613893) (lf 8486529193584326639668) (lf 1613893) (lf 1613893)) (node (lf 12986944728738332016672) (lf 1130493677161185312) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3244321) (lf 107764488405060) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1122437) (lf 3408231) (lf 1122437) (lf 1122437)) (node (lf 12416508041) (lf 112155286781980) (lf 12416508041) (lf 12416508041)) (node (lf 112713566560397) (lf 8412724216084984234060) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856929895) (lf 1130534361642156102) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1812111379) (lf 123151744991239) (lf 1812111379) (lf 1812111379)) (node (lf 1369155862660481040) (lf 8264952087519248678956) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14430134419) (lf 8486511200076538052698) (lf 14430134419) (lf 14430134419)) (node (lf 2007269) (lf 7969714092754625363980) (lf 2007269) (lf 2007269))) (node (node (lf 88520954929301) (lf 131948912394247) (lf 88520954929301) (lf 88520954929301)) (node (lf 4228341787) (lf 819754092120686644) (lf 4228341787) (lf 4228341787)) (node (lf 15101272277) (lf 137998104920076) (lf 15101272277) (lf 15101272277)) (node (lf 2105569) (lf 84669375430682) (lf 2105569) (lf 2105569))) (node (node (lf 53328528744465) (lf 9371900836136794882072) (lf 53328528744465) (lf 53328528744465)) (node (lf 15369609413) (lf 8043699250522946633782) (lf 15369609413) (lf 15369609413)) (node (lf 6778806307) (lf 1130514568150859812) (lf 6778806307) (lf 6778806307)) (node (lf 3244337) (lf 972881980096708670) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1597573) (lf 3227975) (lf 130849266532446) (lf 1597573)) (node (lf 12013838499) (lf 1026904285038542872) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 9371981917422762115126) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074083391570215076) (lf 1130507971483648042) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 139275) (lf 3252619) (lf 139275) (lf 139275)) (node (lf 11544125602) (lf 981901273039798300) (lf 11544125602) (lf 11544125602)) (node (lf 7449862223) (lf 9150566961834990714964) (lf 7449862223) (lf 7449862223)) (node (lf 1144046262788341934) (lf 5682263782215928414216) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 117108257235091) (lf 954862086109429812) (lf 117108257235091) (lf 117108257235091)) (node (lf 1098979476296204436) (lf 1035922479140782124) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 9003002017000365523092) (lf 9372063005305799114848) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781975) (lf 828753600833699860) (lf 16577781975) (lf 16577781975))) (node (node (lf 32437539397651) (lf 7822194189957278826520) (lf 32437539397651) (lf 32437539397651)) (node (lf 96114251522628260181950494) (lf 7896125296833490157620) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832853205) (lf 1130491477466808342) (lf 14832853205) (lf 14832853205)) (node (lf 3178765) (lf 7453376409769309945894) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 4630683653) (lf 4630683653)) (node (lf 125905692565667) (lf 954857684640038940) (lf 125905692565667) (lf 125905692565667)) (node (lf 118760544960648) (lf 117654858416186) (lf 118760544960648) (lf 118760544960648)) (node (lf 135805726941383) (lf 16845094960) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1695889) (lf 3506559) (lf 1695889) (lf 1695889)) (node (lf 129753983303844) (lf 1035947767908483100) (lf 129753983303844) (lf 129753983303844)) (node (lf 132505178595533) (lf 1144030862041235540) (lf 132505178595533) (lf 132505178595533)) (node (lf 140753663541484) (lf 101164197330952) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 84022336846697872777953286) (lf 100064618692662) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105015642841255) (lf 8265096202707324796972) (lf 105015642841255) (lf 105015642841255)) (node (lf 1108004270019068102) (lf 1117024657037197418) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2105595) (lf 8781343815899115896854) (lf 2105595) (lf 2105595))) (node (node (lf 18143888236557) (lf 9371756720948718764056) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 8486466143189543338036) (lf 5033730115) (lf 5033730115)) (node (lf 105784551419033653416149022) (lf 1130496975293464602) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3227927) (lf 12348882992) (lf 3227927) (lf 3227927)))) (node (node (node (lf 319495) (lf 3277151) (lf 319495) (lf 319495)) (node (lf 10847144912192639614982) (lf 1026919677798285340) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113263389532354) (lf 126450951569466) (lf 113263389532354) (lf 113263389532354)) (node (lf 58830516477995) (lf 138001460822078) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288604689) (lf 94560953008135) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 1117019159478976540) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 8855464093750886432854) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 7231790286609372577804) (lf 2056439) (lf 2056439))) (node (node (lf 13745439023113) (lf 1117010364392734806) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416639129) (lf 9150611975841031946284) (lf 12416639129) (lf 12416639129)) (node (lf 66526963769369) (lf 1130522262853320712) (lf 66526963769369) (lf 66526963769369)) (node (lf 9445881521099734106302) (lf 936831192845123606) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6375858207) (lf 8486421091800106762264) (lf 6375858207) (lf 6375858207)) (node (lf 11953940565911115702338) (lf 9150620987438333214772) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 123709622460577) (lf 1130507970812559392) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211559) (lf 936859785516154954) (lf 3211559) (lf 3211559)))) (node (node (node (lf 106507) (lf 3342697) (lf 106507) (lf 106507)) (node (lf 11141415048) (lf 123151745237020) (lf 11141415048) (lf 11141415048)) (node (lf 8707854109071898132676) (lf 9150611993433217990732) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826572574823) (lf 138002266128458) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013707411) (lf 125353386082332) (lf 12013707411) (lf 12013707411)) (node (lf 3959873587) (lf 9150395803058917769260) (lf 3959873587) (lf 3959873587)) (node (lf 46734814781461) (lf 9150612001129799385178) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523817079) (lf 909828289194442764) (lf 8523817079) (lf 8523817079))) (node (node (lf 101715631349911) (lf 810731499300290584) (lf 101715631349911) (lf 101715631349911)) (node (lf 32439015923739) (lf 8412535051706494795828) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711950553) (lf 1130514566540247052) (lf 16711950553) (lf 16711950553)) (node (lf 3219847) (lf 909815092638990368) (lf 3219847) (lf 3219847))) (node (node (lf 10625756950164884619280) (lf 8486466127796380549144) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125908377247941) (lf 8412679167994082541622) (lf 125908377247941) (lf 125908377247941)) (node (lf 15369789635) (lf 137999715991588) (lf 15369789635) (lf 15369789635)) (node (lf 3473717) (lf 909835982688829510) (lf 3473717) (lf 3473717)))))))
set_option maxRecDepth 524288 in
private def p37892 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x37dc6f18e7d054a037c24f90ca833f1d04489819f217e0b8415f910d84460a82883c623082142fe0cf8e011c32083c02f891305461d0439d90bf014602c40e58e43057e0b741d590f386424452869d06905d942fe721819f1c32244c1518741057e0b74150802721f2375404090bf219e037c86950cf8592017c865419f833e072c8868913056a38bc0418e43058e3a4c85c81eb1b6e01740f28deb01be02dc3d5877b21e542ae15182ec833f44344898e43056a38bc163808305461cec8718dd5033e0b841d583431b6e09d402e81d51aca036c860419f9ca2067c1d68dea833f44344898e43222e359406d82b51c5e3864109805f2156438c6ea804d220e025c16380830546433c17690c50fe63a243bd847908ea1de43f48e6d1d020a4401b83bf033e005a861d0c30fb944460ea813ea1e70a8c877c7f305d942ae86990ab222e3592855d11105c238640618e4321e644344898e43056a38bc10982c7064243bc855511784f2394288ac2ed20d2096a889c8af0fb944460f7873f0e760eac1ae83b8a21f22c43e6510d9226442e3a082c105860b74884510792261d0405e910705820b0c884c21d0541441e4898e43216602fc151873f0e7a024407480e701ca11847448deb0772359474090cf066a016c0428e1905924312882c4670e7a41b423b84751cee39b474483bd22023a4a881c8af10354406247806103b202dc3d587af0ef61e0c419881f096a16ac20450ff816e1f3487ec8b10f59244e4898e50a1db037c0fc80b7218e1f5285ac6eb0dbe0194033834f2169244e1d68e4321ae38bc48982a51c020aa46c2804d058e1cf46f590cf04f2359404a80bb216606dc1908337066a37546db8e1901f2084c87650fb81f202dc3d587ad0f5e1dec3bf87830faa1f343df81fb035616ac0a050f983d242b287bc04d012943ce879815b02d2058c6cd8db721eb03ec0a850f381be433c02f81f90fae43c63c1879700e943be02f825b0fba1dec3c980db219e43b40b1800300d943b602f8163027e096c875c7c1111a1f8a874c13f00da43563dd90c3915e1e4a85ec8b10f6d24560ab842d0a7d244e86b8e2f0e7a245458c8b53051e244c86a80832185245686a90d71c5e020c39d90bd122a2c9c5b7828f2187390c86190d2a1cb22dc44d50df81be432a85ece930106437c85e90d50e7642e487283ab06420d0c70c805f04260b3c12d87e10f061ebc05b80cf00ca390c86280d501b63a246c28d650086033425e8098a1cb42e439e80cb058a0b8486c8e191c86375402f90cb0b12431406a90e51d01439e23a8460a1cb118474484751b09437e74990bd21be16246ea90e38e7a06da870c7870fc9437e2db90bd0e7a1ba436f8e8120da435c2a48e2f162e0de40db8dd4a17b1cf437486df017607ac0f481e51d2637546f585b70b1242f4740906d0a92290286ec8b9110722cc44150db8fca02dc3c387b2a1b31cf486650d785ba0a7286ad0cf21a737ac1d68e50a19f072c39e81cd039e433a056c0b1015a4346109825aa15742ac6db50cf9b6e3754866c1030375432e17680b721931fcc863c8af0f55431639e80e305da1fcc3bd87ab016e123424790b6a187037c860c2ed0fe61dec3d580b7217f42e474950bd837a06fc6cd8d852177012c04a50b98e7a126c24b90b79cee41b474050b58e76030406183aaa1671cec05d8897817a0eaa3c5c78b112d42c637f8757205b40b439450af84963212856c73d037540c637f9030a1570cdc72850a98e821cfc39d83a10d7e1b1c25286a6900b1be41fa85a70a311e3e3c78804a14f089411386f2a14b1414851c8450e5a1e363c688aa8f231e4445a50a180fa0a0a84fc1f30ba501e603c8205033142760a6834ea1371bfc3ac509991461ff645987fca12f1bec84b47918f222284396509786020c6284ac7170dea1dc41b08734a1271bfc3965091843e00b2420c8410a09200645b8800a11f01f4220508d827a0caa420c8a71081422e08581090de5422607783b88f8f1e343e350878dea1cc2424c8b71091421601380290c0d420e11582df053542063878555027a14d283fc2db053541f62e8907b914a229c43350798dee18643a68518a0ef1374281507585ba0a6a838c7490b4641c2839c7490b4a41c610581e5076541be18980ff0255151e1e58546a0db129c1e58464990b1bec1b28316990705dc63ec0fb025530a66148c7b98f6194c32c8c8498f7322432a8c82985331fc63e865718f5309e6138c2b0cb230a239cc76f0e7141ae17890698fba22bc3f950678e761dac3a75065817e03241054f3990423cce44687c084430314016421f843e08843794f159e723c542948f32a0c71dc439c50618e261cda82fc0eb03c605f4105505d82ee416e07d812ca0b31694244457f8afe1ce282bc6710e9d415637a8738a0a71bd43888734a0a31cec635504f896a413640d904b915e20ca2a3c4a708b915062a386e30a8141262f185dd0e9d411e6ad85891ac1411637d824b0c41410e1e284732083128422e503f84a20904016503d85be0a7281dc223053140e63958611206f228c437c8b310dd40d637486db0ce216943a74591888e1642819c6432045134e26084d3019940c6395902f8eae40b6450902b916e22d2814c7030aae1cb2813c7050e59409627784f10059408e11182db04e140862d584e50b19) (ReplayFast.packedGroup 6 0x1ab45139157196a34e43f9855d0ef6384c3ee8e829cd7455473a8e6b1c2e12741de915f9d06102c8aec7e510c2208a179c08322aa1b7c3738651059a1d0439f86c305e63a0c3ee87e10ef61e0c3f987af22ae1abc7388dcd1d0a12740ec80b6a2af34cc630828b05e10bce04182cd1c2236f470a84930d5e07646998c61016e0a2c179515580be01847064b73834a36f2050c0af033e027c07180df01420b3488e915516e6455c7138e1105ba456e12e9159841a0a828abc07d008607ac03287410dd61ba437386df0db210cc21b86190a7e055c0a98321066e009c07d826104fa0c6470182b504a545567158de705ba0a741d682b504f9447606f911d228b379c1d68e4ea23b037c05082cd16e63a0c6ec83ad1c113a0e109825c96e7038c06f80a701421f943c3882316e637841d68e4696e7102c20783bd0a4a2dcc21984371ccd2dce73284351d05027e057819f1c0a017c16b9141223a2dcc04f81eb21b245546e08e1b0426451471f914904ba1f943c3882322ae38dc205840f077a149471a84351c79455e70291490e7a1b9c36f906d1c72192432e85891a0545461e0840aa28b354c06c8ddd075a0a0a873c4670131348639e90e6813f2dcc04f8d5301b2451204fc0af033e447404f915516e6033c71880431c0a386c109914105ae017c3a0873f0dce1b7c36c82790d7e19247208df10c360afc313809904ba1f843c1888b1a4238ec3558b650d12452e1458c609a4311e423a8e351c72183432e8d20813f369c5b980cf013e44740cf9141015e381416b80c7019207a40f28e3f1b82377407c80e101b238ec6a9914d04f23904313914aa29b1cfc1dc514b8086017c3a08df1041e09743ef87e50efe1e1c3be8823229600ac1dd82a1002e0afc020809908f238d28a5c73d08ca10b471c8e37078214c42084b73833e45040578e0505ae017c5b980c7039607a46e08081016e1ebc3c187e11c82189c12e820d042644961508e1a96e744740578e05033e45448aa8e1b16e644948a64b7384260b5c02f914b21b237048a082d700be1f843c187af16e602da8aac73b05ba0a7415a83ab06ba09f28a9c6330815454604080831b82386c85682dd229f009c150514da2820b5c02f873b016e1ebc3c187e1228e0c841d582dd1c36084c8a5514780be096c868820d1c36450e16e82a0a24b438c892511d833e45040578e0505ae017c8858d7721ae01fc70d9147229a450c05b911d1b4e077471f514d84260b5c02f87af0f061f848a5c25d2293189c72051479aee034c8a2cddd075a38c28a1c07f0396079405b80d31bb9450639e8499093a448e71c906d1c6d447686c8dc116e7076471f4b6b86ba0d3a057c73b05c202bc0e583ab0686072c8719128821b1cec5b28b7316d502be0cf911d021a442c86b82e100ce1cec05781e5075a0eac1a18e311af2244c2458493093e03340778e8496e71a145b940af8e7e0ee416980832216435c170873b04e60cd413b83ab03d602bc8a089131ade35ac6b891231a8945066ee8df11aa6448c6d3491381060aa406a8008815f1cf40578499093e1274489913fa0da39ca88ec10d2216435c170819f0e76387419a911d075544f607980f921f236fa89dcdc920da372a89cc06d000604fa89bc2f3016d44d645887f496a71284066410d96a609cc39f810d226707941dc4d639ac602da898c89f0f7d44be3df912d913e1eba6b1c7b11e6604fa086c2e1222e2d4c8868067033e1cec1d580cd0686438c08682a31ac50bce3d982f322571e1c3fc4d639ac644a68938dd103ba3672893c1d503b236ca6b1cd631c614466003840a9ac7375c24580091ac6128c13a83f09ac7036c3a0873f0e7a09d41378d491ab20fc435f8d630942411c35686251a090026166873d05da432c3f9800900ba01843bd8da51b5a1fa483682930cba36ba6ebc081010636fa1f8c0e301b63572086c21b009a1d0437586e90dce1b6404c90bb06320434129822107e218625a9c2e1221a019c0cf87410e761bac37482bf22322d4c1d583350686445c06690e3217604346eb8e1d1b5238c46e182d303aa020424586e90dce017486580e301b6392c6aa80430942128c04c822108f20f52892cdc103aa369a87dcdbf03aa36926ebce311be60a9470e4da19052113a6c5c8af0f752d4e3a082e1221a0afc0cf80bb039607ac0f481e5223a020c1698b531be236846dd8dd71bfa037c24f8d8b21f6058c6f982771a99362e0de80950096362a5a9c19f05c2443488e82d3010607940f581cb16a637746d38e3f093e448c8928d52a1f7017487d512584ee38c2891c05d006a03640b1911f80da431e05b90c70f252d4e0cf82e1221a446488e821105a6020c0f281e903d6072c0648741057e019c39e86e70dbe0a945a9911f066a09c417686470fe641b43bd87e9052619746d7805d1225447e88f8b538e7a028406f80e316a637948738de2a24314c40a2511f85a6020c88f87f30ef61eac6d48e4f00ba127c05b511f85a61cf417886af1b52392c02e8b5321ce392288ec1e503d207ac0e58e1b1b7e36947158ddb059a020402e849f01be02dc3d5877b0fe60b3417a86ad1c59446e44687ce96a70b4c041873d093219745a982930fd61dfc3d680b701be36e42c48de6a23300743a082e1221a0afc13390b30129445e39f80e70771244e16980831c72)) (q (ReplayFast.packedGroup 6 0x37ca2c5c19f015e02848a6888b05ba387432e917d0932021404f82cd0e821cfc3618e4b01c61abc2c54d71854a35c28bec0af22fa38228c0c1dd1c2945f6057917d075a37628bec19f015e027c0508da300ba126404282cd01be073c05b87ab0ef61fcc70b91778d5a0bd2445c73b0dd61b7c0f283ad069e0eaa050c0af11160282177ce0f0c6639ba050c0a1015e0bbc8bb917d1c1d45fe45887a0a2fb02bc0cf873d20da38348bdc6251c2d45e607180d51c2234846b95177833e0284177873d0c4e45dc8368e7ea2ef067c8b6c6330c4e39d22c5c21300be1cf4685858b0ef645ae3f982f49b430c8486846318e7a36f46e5863320da3722177c1eb21b20284057819f05de36f43138dd285df067c6d080a1015e0bbc32e8e150e821cfc39e873b0b12343433f86bf1a150bbe0cf8da103d643646eb80a1013e0a9c177458b8f561fa405b81a5052d0dfe815886c85df189c31686310426197416687410e7a1cec14987e90ef61fcc177867f16de343482882bf048e162c1bf822f1a5643963088e678daa43944364da183d643646eb80a1033e027c16680af0e7a1cec7018dbf00be18cc711906d1b423894715849903b2162405b87ab0ef61fcc17a86898cfe19dc68640a183d643640cf809f059a02bc39e80a120da1a244458e031c5636fc712849f0eff02146d0805f1c5607648658e2b0b120764042805f0efe02dc6d0c0e301b6389c2168d508eff0a8c042805f0f5a1ebc3bf87830f9a20a43f0826104ba0c840088015216606ac22684670112026c6ba488b83d61cec16e829d05420eac11b8e668d1307ac05090d9033e027c16680af0d12222c32e912d1b7a368470a512d8106017c1098e8305261f7c873c8b10fd536860cf80af013e02840f586891116197439e86e70dbe16243248d029117020c0f5873d20da43646e58e0f1cfa076424f90cf01c6036c73c842d1ab51a26041873d20da436416682a3054a0aa434486af0d5a0bac4458dcb1c1e39f40ec805f1d06127c86d4965a25a1f82445c73d093219744458da100be45b44b24da189321974445808322d636843c187e11d06385a6d0c7af016e07646dd8dcd12ef013469b488b8106360c6fe8e151d0a013402f80e901323a0c23384790fbe39a43bf83bf1b411a2686c82cd21ce126432e868911161e0c3f089771c2a45d602f8e8292ef1d0439f86bf0e7a25dc6858e8322db16246de50e785520a9415180830e7a41b486c82cd1afe372c7078df71cfa017c741804d093e07643f087830f5e02dc0718e791a6f03a404a444f854a0a8c0419155059a1cf439d86af0e620bac1458d371a0645b434180e91a42113c05b85bb834a16ec6e8444f810645543d687af0efe1e0c41487e11d0638347078ded0782113c02690e6a2db020c8aa8e111ce23734741849d22da1f828a5d14b1a6545ce33c8d08a2e31cec5b18b690cf204328b5c0831ae635b46c1916b1d0545960e681bf016e023488ec7ab115e1e7a88cc04f0131384e02180948f0f291c530823315a11cc639d8c650cf2317a179c73d1c25028605791550dbe1b9c32881eb21b2067c04f82cd0e821cfc39e80a12216435c1798d751c0636fc71180d5093a1e1c6a8807d0e621b0c71386af1c27341463081a115b91cc63a187410e7e1ba436f86d9086610dc35f8e2d0e6238a428c86ad196a289c2ae8d388f0f00c45b9807104ba1e4c00a877b1036102a179c1eb21b2028488590d71bae02bc36f86e70ca2067c04f82cd0e7a1cec17991191c261e1c2508461099244741548b6316d219e45b2511da2aa35cc6be8d451d0612745b94e1380fa384a88cc0db01aa44746a242f385e6038c06a8d80814302bc36f86e70ca207ac86c809f033e028488c8dd722ca45c41f882f2a2e31e1c690c4a11a411e1e166873d22de1e1c06d8d491ab6411c32e8d02a2df126424e8e6e8f0f455439e87871c1a37247378e830cba1f8462f8d0322db1e0c0d291668f0f45b474187e516e61e1c6ad882322a145b639e8dbd1c1e19741e08c5f1a06102c0d28789904a02dc3c487b496e71f743f2877b0f0e1e4c4118b72a2cb02bc88c91550dbe1b9c32881eb21b2067c04f82cd1c06388c6a8849d01b645948b680cb1a4238941e0840b1036208c3bd87870f261f94038800504b945b60f590d91b7e375c39d83ab06420984715916b8fc207648b4c78322cf1ebc05b51658e821cfc3618e8ca23307ac39d82dd053a0eac15a833704f53a361f882cd0e7a375c6df8e231c4e354424e86af1a0a31840d28dfb816e1eac3d7877b0f061e4c40f8b73a23201c2050c0af22aa1b7c373865103d643640cf809f059a1d0439f873d0e7601f40508e131bf61b0c73589751a6634146308d3b0d0e3a3421a8b7305ba36fc7118e21034a0ef405b840b0f5e458e44f881ea2c30b7470e4b7383d6436439d83ab06420bd43f9877b0f561f7405b826116e53a36746827d1c3a455e16e82b505393a360f580650dd21b7c19b853f02ad39ae35786ad1d0d37ee03e81eb013e02bc0cf87410e7e1cec21984370d7e37ec3568e2d05ba0a741d582b51ccf0cdc13e4dfb8dbe1cfc36c87310e861ba428c87410dce18645138d23196a34e42ae8e291d1a399c16e829d0c1a0ad46fd4e13a2aa1b7c3738651059a1d0c3a0873f0dd21b641798433086e1afc28c87311cd6) (q (ReplayFast.packedGroup 6 0x332890c09f05ca1cec39f83b903ca0eac13790a90d3d43e602e8e2b1c4644f40ee91209be70f0400b4de5a1ae1cec39f87411bca027c17283ad1c2e39ac06481cb03d21a9c3518dd70d521b1c25790f904ee190c85982f70fee227c3cb91291b4a351c6cf8db3058e016c6f99136a25342cc02e91291bb6379c6f082c7093644da894c05d22960b1c89b8df3225235828a5c05d1aa244a60b180749be7126c24b8d591be639ba87cc73d0dce1b7c6d18e031bb23854326805d058e037c8369137092e383a227c49b092e113a70bc73b03d60cdc1d54dff81ca384a6c4c0bb217535be6b78d891ad206f46b64d89838a06fc6c34d6f9b1236e40e18d6e9bcb43e46ff809f05ca0eb412a90d70dce1b7c39d8e6b1c2e032407180df0d4e379487dc42d0c9943e66ff809f075a435c8598e1785ca0b2412a805f0dce1b7c39d8e6b01921a9c35186a903d219346eb84071c2e44dc867cde91ceb125c7154e6b8e7643ea6b8c06503d635c2725c73b0d3e1a9c354848b226d385e17282c900be1cec867848b0d4e1a8c31186a920d63a0a6ffc09f05ca1cec0e590fa9ae30cdc0a84c1b983635c46ba4df38e7a41b46be8dad0062058c0364de98e7a38948368e229b530b7414e82a3219d35e605b8d3392ca4342691c89f0fc1306e15882a91bdd25d63eb8783913e1e5a3bdc65d1c1d162e0b181f8889f383c8368e0c821b017405b912f0289028607980f91835027e08680af0b16383c0cf809f01421dec6d48e0301061cf48368e0d093a1b7c373865122f2368c22787410e7e0eb46ec81cf00121afc70b828b0d5a1894630477b8e7a41b4706849d1b4601748bc82cd229a222c16e91811c06244c0418d73016e34843d58e110ef61abc8b5410d8142067c04f82cd015e1cf402f810d229a222c06582dd12ea41b42328029077643e43c18dad1b4a1274319915e8f07375c39e906d00be0b3470e8e471b86084c24e863303aa097448987e11af21e0c69087af1c96038c05b4975821a162c724410d889e162c050819f013e02bc3a0873f0dce1b7c1b6810d04f21afc32489751b5e356c73f86ad0c4e37cc513497584f21cf4836916d12ea45c488582431a4239ac630838117b925d639e906d22da36a469982cd12ea1ab4398828b1c5925d639d8d3b12ea452c3438d511b4a462c8c2410d889e162c050809f015e067c3a0873f0dce1b7c35f8649021a37dc6ff8da90d5a189c15f8def229645c2086c6e70db21d0430d827f1cea37a46d482bf021a1ab433b8e2d054a45c2086c10d054a0ac47118d751c5a18cc07280431a46026430684771c4136a639e873b05ba0a840158da8a1f70d741d54de9841e017c166874105de39fc6f4825d22e21ab43ee82bf0ef60b743f9888b05e2037c6f14e758e7a41b473f86ad0c4e348c30684291cc537ce0b183ad1bc537a615182a521ae3892699c0db01aa0fc46908d44983743e46de444f8b160284057873d0e76113c60d8daf1bd2369260dc44f0b16028404f80af033e1cf439d86e70dbe34cc83686511836380c6f4c2dd0542222c015914d1b5311941ae8ce581920eaa60dc6eb0dbe306c1a7916119c9306e39e906d00ba0b341b6835d075a339406582dd08ca388c6ed80290776127431980df039e43e460d8a25027a104440f8dd722d1339639e906d0e761ba436f83ab019211942a4802b0542388c71586330a623392699ce251c1e0b7414e82a111160a8c0138de321f2037c0e78dcb0102433c24f8e7c889f162c6d48e49015e02846d4914d1116032c0cf809f0e7a119401490f91c121b7c373873d20da194414387410e7e113c36184af1a4244a46998d7d1ce6127c4894d33850e12744898d78889f0b346f48dad0c6634cc896844f055235aa6f4c287059a391c6e1849d0c6607544898d33225a113c6bc4da98106162c050809f015e067c3a0873f0e7a1b9c36f83ad0d7e192487d8df31b5237a40e78e7f01be461c836849d1ce935f639e906d08c235f423a8e70a1f71cf47078e1720da1ab470686251a6542ce06f80db1a95162e04f80af033e45f42c590fb0cba42cc06f918ea167067c87d865d2166162c8be8499010a027c0579187039e463e1d68de8a31b084c8c4c29321df1fa43bd90ee9bd31d0439f86e70dbe1afc3248da91bd1461e15390cea1f742cc2c5917d00be067c24c8085013e0b3487d90d7230e46246ed81cf016e1ebc3c187e12316354413c8e2d1bde189c107825ca317017c0e780b70f5e1e0c3f087ab0ef61e4c0b1806d000a38b4313825ca3130eb42c55187a1ae037c8c2c3ad1bb543ee2c5917d00be067c24c80850142027c16687410546461415f82791c5a354435680db226e072c87190faa30b0a8c859917d033e126404280a1013e02bc3a0873f0dce1b7c16e82a11116009c87c9185219e037c6dc86bf0c9237a4356862705e546160e781d51b7142ce8be819f09320214050809f015e42cc6d282dd053a0a8444582a3004e367c87c80df1b3a073486750b38cba37ca726c7eb226a0bc26f9c7410e7e1b9c36f86bf0c9236d46d4c6ad0c4e34ca2c5c0a11b52162c0ee8e4e8b1702bc050914d11160b7436f86eb069e0794859917d033e1264042809f0e7a1ba470e865d122635e48718dc30b16393c2c48df301b6355421b8e4d0a86460e2938cc89be7433c15182a521ee) (ReplayFast.packedGroup 6 0x2846ec8e15089e031c09b888b1c1646a46de80810396032402d873b031a386435186a90d02380c14e82a31c0a036c16591368d03031c09b80a11bb2222c70582d101921cec0c68e190d461aa470a844f1c0a46a46de8081039602ec02d80db226e0a8c15482a51ae643dc6f6418d8142376470a80c7026e222c70586eb0dbe0d4c8d48dbd0e7a1cec3748753031a380c1be8bf5189a08042c489d91c1e04f48368549188506360508dd91c2a031c09b888b1c160b6422791a91b7a02040e5805b053a0a8c70280db219502868ea818d1c2a02840b180d903de072c02d914d00ea0c563c98797115e227c3dd87d7028247640ff418da39e058c06c81cb00b607fc0c687bb0f8222bc44687930fe61ec43f1806d005e00040028031006e1a0471f85cd06291a060e580c90176031c39d82c905da0bd405b825d05461aa434080950d46361218ac0bb1aee38d48e88e3a831b072c06c816303f207fc8ee873f03de0ee48d4805b031a476c87887f6831b36ec6e885cb23b2373c0a080f301ea361c0288315031a04aa8eec73f03de0ee40b180d92352072c063805b23961e4c3cb88af113e1eec3eb87f703fe07e48ed8dc105920bb415182a5053a36fa8edc1cb01f206f40df814123b238fc6c18d9705920bb41518d88a3b31cf439d85ab0b5e0db450751cb80b6472a8ebc37d073147560f78137235207b28e9c7830fed2506063820d042625028e8c479012d473e3eb889f0f2e058c06c91cd80b601d28e5c03500d947260b180d9059243a28e3c6230d4d47163538e42a38746cc73751c18596386a859c06b216546fe02d911ea37b0b441638e32a377190c35351b980b600dc037444f8e7a113a8dbc2d91c5d46d606d82f4a36713242304def98d238741398deea20f032406380c10e7a395c83684651caa00ac1dd8531220e09c2728ce0104e639428acc5cd097542ce06c90b31bb944e68ac8ddaa1d3016c89c88610fca096c008800521d144e602d879b0f8644e28d8c49f217125964b28260a35f02dc1ce91ad8f6246ae446880aa35307840f491a78e7e0eda8d2c73d092e126c6d7906d1b59468e71983271b4d43f600b80b721fa1df28d0c7b305221fc643087f0a21337c48848e1aa33f37541be8e2ea33b119471c4815913e20528cdc7b5081e20964068824a33321843e8511da23a02da8cbc7ad016d412e05b84bb20961eaa8c6ce1b06fa38ca8aac97503f144b660e838f1a75448602d80d1011601bc886c7830f4543be07c813ea14b0df4148458f89ca16ac2c7509b81060a4283dc5150879414602d80d9039e07e409f8db9a2621f5a695c83d101a1ea23d3c7f110c21e9a634c22305b60a8262bcdb30ea636da610c41d0a91305626f855d21491e363c68844981f41ec2e94be38dfe1caa42bc8b310ad229645388a496df1ecc05b484d909a21ac45f483f916620fa2ddcdb9127e16ea4a7c73b0e7e1d0406686a301d21b1a4a0c2a11c3d24fe39e873f232e0eda2ddd1551b72371460789411b820b2c39f8741076616ec6df8dd7129e0afc6de82790426352414980db21dd16ee39f8db91b8a0ecc1b285bb0e760b7c6ea893f16de0e045f14c0f8b7636e437586df04d62c3e1ae834a927f37545b790508b7736e46e291550e7e2c3c6de85bb07660edc1ae893e961f1cfc886894f12f30d741d9494f9b8a1d044a082bf04e6370a4a0c73b161e2c822ddcdb90e7e0ecc1ae836f06da16ea49fc73d0e76078c1018d9d1ba20c9c6108c0f0b5a30522ddc05f1b8236e46e282cb22aa1cf439d894f12f224fc6108941181e39ac3ee88af0fe60bb406780cd0b7637545b7c7531ba125e64a78dc11b72371416591550e761d041c7832716de25e46a08d9d02a2009c1508dbf057e44b41238dd30caa34aa4a7cdc11b72371416591550e822c844a78bf118d20c9c6ce8151004e0a846df82bf225a091c6e9865518ad39ae02f90d104b645646df4db9a2aa426c6e091211b7a0b2402f83f12216027c899873b0e7e36e485a9117077207941d580cd064212a42528dcb1b9a0214071918d05da36fc3fb82a1113e08343f0825a9b7336f4164805f22661cf473583ad0192072c6dc917d1ba2037c8368dcb010a125c865512187e244cc3a0910d224209cc15f4b0f96de0e3c587519783c206da8aac38322aa46541b283871729465639f83b2a3270a5c3f687eb113e22c43f087f523233a0c8c7c62323170bd4354869ca30f1aa434f51558546435c899909b1b7e370c1b683ad1c2e45544e98db91b3a058c6a451858e1216bc3ac5181806e01c28b8c655207145ae82383b8a2ab09e46e082a51b7543660f390d8a2670b9404f509b83d2438a823c0e7217522d645b88b521351ede3db88b10f2937966df865d1b9520b68238d488b77122c25484a50b76432c0718e851cf216246e643f19bca1cec39f809f05ca0fc489983aa87e3435c6f29121013e0b9485a86eb0dbe1cec39f874106420d3c0f583f109561a8c141842d0d8d0fc686c8dd722da45548b580cf014e0354071917122fa12a425283f11c2236046e68e851cf239c4868804301320f042c487e508ce2184416844ca2fb1b9c36f873b22f319343535171a252389a8b6c2c70592380a8b5d15505da1fdc44f87e122d64344704516ba2aa380c71182610c5238b28b0c00500e1457e0779129894a)))) (q (q (ReplayFast.packedGroup 6 0x37be3c991811cd1379e2328e249bc3173482543158f0620da004c0a12352072c06480c700b61cec0048dc1062a38cc0f281eb015e37746d38e3f0d4e367c0b180f90c4638dc24d853102823ce420743158142002406480c70e7a1cec39f8741062a450472186a31b3e1b1c71b8495236638e218ac0a118d2002470d82d1235237041be8dd703960324063805b0e7a02dc3d688b10f9a1fac18a8e3720da38e46cf8e430cba0a5c14a8011071606a26cfc73b2375112e168837d002600540d7844b052d0c568d480a118d2375c0048e1b05a2072c02d80b70f5e227c40f80c90e7a390418a840b07760f048ce43158192031c39d86230c4a4712004d1a9014231a46eb81cb0192031c39d873f0e82002435386a30c46190c35486c7095e367c165831503c637846ef91a9014231a46eb82cb0396016c05b87ad11621f340648dc91ce6388c6d6837d01f206bc89b8589055235f47374de18e7e1d0436380c90e7a378473984972385378639f87410d8e032439e849b092a46cc73e43159b3e0b2c39f80c90e76031c00486a30e82028436386a70c86188c18a91a918d2375c0e5873d1bc2377c24a91b31bc5377e02d8dfa9b3f002405080c9018e1cec35386430c460c548d48c691bae072c02d8def1bb6377c6f08de7058e07ac24d8d9f016e14c48cd4def8012028406480c70e761a9c3218623235231a46eb81cb00b6078c0f28dab21ee395472e8531093637663c4840e80130c548d480a118d2375c0e5805b015e43dc0048ddf1b8a398470f8e5d03c637646d580b701f21eb488388b10b121f341bc81ae8013028463480af21ee1cfc7288dd900120eda6ecc4991bb1002605080af18d243dc72891a91bae072c02d80b70f5622bc3f980090ea638ac7278273229637f2004d1a9014231a46eb80af21ee072c02d80b70f62223440581e3073600246d2837d1b3900268d480a118d2375c05790f70396016c05b87b1111a202c1cd87ab115e1fcc3c981e31ca21d040048e1d1bde09cc01a82bf05da01b460d815f208e3632004d1a9014231a46eb81cb06fa16ec14580089ca346a40508c691bae072c02d8e2f1d2642e405b87ab115e1fcc728914b854a0bb26ecc73d093e3762883c1cb218202dc3d7889f103e1cf472b910720da0c8472a913b8a62043218ac73f03de0284064873b018e0c54351913aa0a3058c828431583de028439f8315227702bc1db5139a2de39dc24a8e80862b0c5489c913b054a452a8a6c7ab016d452e0508dfd04e6393a89fc797113e1fdc17a513d9a42395a89dc0a1062a31a4715513981420c546348e2b0e7e1d0405086c718d244e41608d21062a1aa416380a10192031c39d86a70c8646a46348dd70396016c7398e7d092a44da89cc1ef0e7e0fc41db431581420324063873d0e761cfc3a08315093e125c24d90b90d4e190c8e186c6862b1aa48d480a118d2375c0e5805b062a432487bd1bd0596387a18ac0a1235231a46eb81cb00b643dc18a82c721910c5605081eb18d2072c02d806b1b4a44f40b18315229543de0f7914ca1e3084c3dd50db8e7a125c24d913aa19302dc86482f4a1831cf424b849b1cae41b472a4e6b9cd60b5c16c8e0a9cd7386416a8e609bb312746dad13f1cf9028605081e303d6469a6d1c5891c71302640f840a97e302dc5f6c7ab115e1e4c038494186ee31323e0c73d0e76387c71287530b123422340c6331d05063632e8c48814302848d481cb00b636746d18db3010206348d287c11b6e0b5c34086271b691f0605091a91b3a36cc06480c71b4646940c680810396016c39d86a70c4607b43dd82c91b4d1eee86d825c8d0309743f288610f6602dc0f6c0db1b4d0636063820d04260a846d240a18dd61b7c09b818d01420e3419383530f821eec1c68137235207b471f80f9064e0b54063805b0d020df41ce825b041e44221cec1cb0e7a1f943f08861113e1f0c4048145073a16bc2db820318111eee0c680a1064e04dc37586df071a0d4c3e082d500b6036c4a08bed1d26020416a873d0e763764715837d17d62fd43dd8bf09bb3072c06480c70e7a0a8414e802b0546119486584991cf92fb602d82d5064e036c4a087c1010246a40e580c70d022fb43a9849f235d361e8d680b697db43048cf89d985460a724a0c0c9018e1cec35386a30c461aa4489cd8704c11f0616a91a903960324063873b1ba239ac3ee87e1115e227c3f98809073a1d4c6ea86a30d5246d46e046818e7a1a045f540a1a3522fb46e280a11bbe063409b86eb0dbe0d4c06387c113b246a46e280811282072c05d80c700b6468c06d82c91bb2398424f90cb05460a7470f89131bd70a946bd90f71be9376616480c9018e1cec35386a30c461aa412e8d87a0d20bd25f6c0c7026e02840c6888b17da0b246ee4bed8192031c02d873b1bba036c5f68deb0d4e1a8c31186a905ea1fdc44f87e104ba3a0c89c4bed8cea027a5f4c00700e12276459889d0da927664a080f90102072c02d873d0e76276412d87e510c21ecc3e190ef028a059c2988e5b1caa41b472b84970b1202dc60980dd0b5e39642ef8c0893b30b2471947c19cba222c6f347bb83960324063873d0f7609843f288610f6602dc22486871cfa3a4c836917c8f770324063873b0c461a143538e928d0304dc36f873b0dd22fd42d685b717da2fa42b88542831b) (ReplayFast.packedGroup 6 0x39e424889d2834b06940d081a7051a222c6bc80c305ca1e0472e4d799b66002439d8d791cba0eac19090512289376e35482f49af30df43c08e2b00460a82445c1a1034a020402d8d791bb612bc44582c505ca0b7c89e8e1f218238cc068803105524474045488b9bb61294004873d0e761a8c445846108ca133c6f1c0250199222e6ed84a50e761a9c3118d790b120a340d381a1034a020400491c51cae38e41d580db064241446f1888b18d2367c7128e6f058e379e24d8dde9bb735e404087430e7a1d046ed84a908c2119423383bb078a12240438de7058a0b9489e8df72369379e3a08ddb0e7a12a4230874308ca0f1424480250012253a6edcd790b120a340d381a100121cec8e28e5705ca0eac19090511bc60eb47244d798b121cf41be8ddb0046009406180c50542379a146c1a7034a019414687811cba0b94489ce171c9d1e867428081091a1e8471582cf1af11e86742848d010236a471f4781810200243a0837d1c5631a416f829d224a0a8470a8e7d041a087416a8dfd006a1e0474284a523051e0602d873b01ba12343dd80b70c461eb435388b109561df46f98e72851b0194004805b0e7a1cec2c48ddb051a46d417283ab06420d0c3c084a5239e1a8c353906d0d52188c7078e3901b60b24489478180ca376c14691b505ca002470b85890e861cf43a091010952118423280cd078a445c244428d80ca376c2c481a703420694040800900b61cf4203849b2352470c25784a5239e44f472b80d1006211842328467077602343d187a1113e22c43c087ad002e0a3405b51cf894a1b9c36f873b05ca0eac35383430c99470e2c480651bb61d0c39e8741220212a4230846508ce0eec1e28489010e470c16282e51cb644f28e1c7410b124404254873b0e7e470636386a2a203395c1729100a3530194004873d0e7646a42528e8f1c4a387c23082e50d4646be26780cca353019400487430e7a1d048d484a908c244942328e1f078a0b9470b8489222e03328d4ce251cae0b74880ce171c91376e2c481a5010200243a0837d1bb646cc63482df053a0a84106821d224a39bc88084a3230703348b2c0e90585449616f82a100561cf42548464a203016c39d8e6f1cf2383c25580dd09220b5435390b38c461eea6edc37d0b1206840d280810012016c39e840709362fb46d184af01de12947478e2523b211840688031019a119c04682c52239368e24d8589010200243a1873d0e82274c254846108ca119c01583bb078a12246d180e71cb6033416f8e2693a7016c7128e7918d20b7c06e89d297db126c20385890102016c39e8bed095e12947478e251bb6476423080d90062119c8e091649d1f129437386df0e7631a416f917897db126c2c480810e861cf43a08bed09521184232846700560eec1e28489010e368c72d91d91cf70b7c1504e5b810237de06e91009b470b14165912497db016c6f18e2501b231a416f89d38542383c10e82d503db37dc050c0b7006a2fb2004d1a90012036c6e0800901ba034406d80a10192031c39e90b303ca07b46be89d31ad639ec6d18e5d1cfa3a4c1be818c9b4739ec4e9800901a2037406481ed1afa42cc0f2873d0e76396c6248c4d1b461d4c8d74da38e76274c39e8e5b189a031c06480a10012036c06e81ed1ad642cc0f18db71d12368c61e85270b5e3a3c2ef8c449b47028485981e3018e032400480db01ba07b46b58e891b4639da72dce7b018e0324050800901b603740f68d6b13a603446be90b303ca078c39e86df0dd20df46d58e611cae19748e185432306396a8e1d0b303ca002406e81ed1cf60df472c842b1ca939ee06380c90142002406d80dd03da35ac4e990b303ca078c634873d0e76387c7118da51c5638bc71387531cf6333c29391ce9cf7028400480dd03da31a485981e31c4e388c6d1c6df0dd210ac2a14d6b9b3e38da4e9c00901a2037406481ed1afa42cc0f281e301b6028463480c70dbe1cec37491b5236635ac1be8da32386274c73e875323ca150c73d8527188547960f680c90012034406e8d7d13a639e42158e6e93a707b485980c70192028400480db01a203746d191c318d246cc0f291b506fa078c6b585890cba39cc8f28e8b02ce08044e951e5801203742158e849b47367c6d18e70a3c73a4c2988db6a3c31ba436f84070a921cf439d8e1f1b4a38ac71785310ea6333a8efc5891c7d47766c18d211d09476e6c28d211d1144f672e8e591af6162489e4d6ba38a35ac6908db0a3b338ac6ba8e270b12348471241ed8dd242cc36f81e3080e15240f2800901b60284634873d03da47648c68e3f0a6230f28ecc00901b603448ec8da39aee38fc6908da2a3b30024064840701ba0344035873d1d0a36042c48e7908c211dc21e50b3a16600228eacdb71cc203e41be81ae8897112c88351d180b6001c03751cf885638a23dac7b5016d47166d985891b5d470e7498589216d46b672891aca377016c5f851b78ea60e6a85bc73d216d46d639e8e551cba41b42c48e56a36737a42c48e2aa35f197472b51ad9c3e0b4c7304c579bae1cf439d91ad189a06bc07c8c56a35b467c1be8da51c561d4c29885c4a33b119c230519b809e02528b7c4670969452e02d8163028145062988dae9bcb16ec6f28dd4a20f197422950b981764742728c2d1236d390605b8dfb8f5622bc3c9805b2301)) (q (ReplayFast.packedGroup 6 0x23a882c6df0dce194439d873f0e821b0c880caeb15ce19dc5704e698ea6068c36f873d034a41b437386510e7646cc701863306ee31920f6c0810e7a38bc14e82a1054600ac10e84631c02119c8828035011e36120d2c589034a39a42c481ed1c4a069416281a31d0246c40ec808100b60df43a98e3901b641a605b87b107372234405839aa09b148c0ab41ed834a0b140d185891d0246c40ec808100b60b7472b8e390ea6036c05b87b1111a202c1cd81a50b120b741bb8e56834b068c2c48e8103da389416991b103b2020402d81a5209a02da0d2c1a30b123a040f68e2505a6002439d87af113e1f840d28e5707560c840d380af1c1d06963d8888d101606920f6c1a30b123a048d881d9010207b4826c0db1c7139a68998e569bdf1abc63741ed80b631a41508e0f043a0b5c0f641a780b643420d2ce8106fa076416991b683470204004805b0e7a06940d381a320da12a4230912508ca39cc2338e2b07760f1473480371bde3a146908d8301a237f416282e31c7e38541548213052201c43c187ec9bfb12a439e8465004a1cec6fbcdf70d4537be040805b01ba123c6f782c505ca39740eb8bf09bdf123c06e873b0d461a9c3548623096e413414a41a3834e0694040805b0e7639f40d184a51bfa0b1417182e505be38fc70a8e5d1c56036c10981d720d239cc6f78449232537be02d80b70f5622bc2128deea0d312543dd8e6f8c523a426fec1a3094a069c73e81a501020024035873b1c7e1e047158dfd03ae449c72e8e1707560d0c1414dfd858e036c39d86a70c46016c3fc8e731b3e38541098e830f761f84224889f0fda0a5a3fcc0db092a377a0d1c1a71cfa020402d873b1d0a037424681a301960b1417182e505be38fc70a8e5d1c56084c0eb87f8851b1a7435482a7226d068e0d1828c9af30bd483490d09227123402d9150852b016c205428d8e7635e20d1c1a71cfa3a1405f84ab1ce60f041468e5d034638ac14a8913224d368e86887dd16e6302645786230fe61e866ed869e852b1cec0d38e7d0782123406e81a50102016c604840b0c461a7c35487a1091a02dc3d587ad115e22c441987eb0529302673e848d01ba020402d881f113e1ebc05b87a1858e38fa0d1c0090e760eac1908e8501ba020402d8c6905423854106821d1bfa00d40388793115e1de400b81a30f410a360d384ab1ce60f0405f848d01ba0694040805b0e76075c1468e2b05a202dc3d587ad0f5e22bc458889f10661fac40f840b0c461a7c3548295896e119c223846908d60a547348d830fd30a8c88c428d80b631a41508e15043a0b540508dfc834f02040ec828d058a0b8c17281a7236a38cc7058df31cbd069e0d384af051a0b7c17182c5019616240ec81a501021cf43f4906d08c2348423283bb1cc63994264805b0e761a743118c091b463832604c05b093645a46044e6581b603446bb4c0980b63022731c58903b2020402d91d91bd20344018849b17e11fa616f82e3058a016c7128e391c1e036c1098e7f1be639bc2128e63006e01c43c988af0fd2390615382909be7036c24d86291bbd368e109873b0d3a188c12e87bb0fc216e444f88090735069e14682e5058a032c2c4873d034e46d472b8e5908c2119423383bb1cb5069e14682e3058a032c2c481d90102016c39e873b034e368c836846108ca119c1dd83c51be6188c34e86a9220238ec7388e6501b6126c720510183b2020402d80dd092243c605b87ab115e414641984b69be707640408df31c7639c406d8de69be70764040805b01ba124472d90f11c19368e02d873b1cf238e470780dd0922084c3fcc0b70f761eac31188af0d3a1fcc35482a705e10a362c481d90102002402d873b051a129435186a70d52188c3c0894f1c4a38e406d82c705ea1fdc3fc889f10c21f843d98e83016e383c24d8d9f1cdd253e39e894e851b1cec1468d798d461cfc3a086c6851b0a346bc858903b20204004873b091612ac2548e6f1cae440473c83ab238a037419080f90a6204341638e389af316240ec873b0e7e1d048e08081091612a472b8e791c4a03746348e0f1b5238e2146c88b0519253e23280251bed222e00484a520a20334033806922f91e0615080231be50a3600487430e7a1d0414684a908c21194012894e851b069c1688d790b1207640d2808100b61cec8e28e7901f2037424880b70f561eb43d788af1162227c3c988330f9a1fac40f87e103520a3435186a70d52188c6d18e6f1b3e383c193821304c50a3673c80dd017e222c3c08290834f16240ec80810e7a069c14684a9004a11926bcc00900ca35e425280cd20a30e3439f8e4981de0eda6fbc73d235e11826f9c741053a0a84066821d22c935e603281a500121d0c39e8741051a0b446bc84a908c211944a7c3c5129e12226bcc58903b2020402d873b1cf2037424880b70f561ebc457889f1066207c3f08d790d461a9c35486231b4639bc6cf8e831c1d368e24880dd00b612ec2d5840e9af302042c48e7901ba076402d8491016e1ebc44f881f0f5a22c43f587cd0f5622bc419879300ca002405f84ab1cde222c1488781035203cc0098003185b10240378bed8a46056c0a9488b80b645823c0c7430e820a8c3c080950136013c23f47819cf212443a1873b0e8212146bf8089185a16b425a428d8b12076404081a7224a37a46d18bec834f) (q (ReplayFast.packedGroup 6 0x16c39d8e1b1c3e380c16580b7220a1eac31188af0d3e1e4c3f986a900e20bc40188033054635d485d8d8c9cef46a48d78e77236a46de8d9818ca36b39642518e54a3671cf439d837d0ea6313273bd1a91d12128c73b51af9c4e128c71151a9894a12ac7385193816e44f43d65183894a3a120c6c73d1ce638ac749906d06fa063473e4c53834602047498e2b18a645ec73e4e478956391a8bdc3c1220d45e62048013078205146d7516f8e7a1cec6268c450b5e30f24a0c73d0e7625028b4c1af000601c28b2c1d703b23972859c1a30e7a1cec859837d0b5e31320f6c7af113e207c3d688b10f9a244c14a81ed1cad44be247912e92cb259405b515b859e43428a9ce85092e39e28a8c75322f634228a2c2131bc7378c0d6513d916220a2177c05b05dd31be637844ca25f1cf4248848d1b69446604082d5220b016c05b87ab115e1e4c03880050f7525063a98940a203013c04b50b58ea61712177c4070812103c1dd83c11cc60bbc74050b380b61eb43d788b1113e1f3440f840903db075c0d1808100260f040d7837d03d942ae05b912f028141a639d90438e7e1d04746c2e5238139b637386df0e760b148bc4be9816e1eac3d788af113e1e4c40f8be9081139a61a183aa9cc71cf42324e61a16a0332398c73118c1396e02d806b1c36380c3198e8c9ca30b8c8e04e2185c6367a6fdc05b216506960eb80810349378e1c5829098df016c5f44c67a1560a7a62fc05b18cd274e19390e8929f0b2c16a8e0487371cec39f874105be1a8c3c086c685a7016c7068e2305be456a0f6c4071c4a3a3c4e941a581f20c9c08641a38e7a068c0d281ed20da39cc1cd8c5f18a6397416981cd22890b4e749894f05a61274040805b0426319e31987ba98a7317c04081d706fa314a62fc0d101ba4772629ce9305a61cf48368e73093a016c05b87ab115e1e7c71f8ddf18a63a1469084a10d16360a629c73b0e7e1d0425786af0d8631bc3428c668737068c0d28e930e7a07b48368e73093a02047158c691c2a0b5c3198c53073639740eb8c5e98a706946294c5f8e7a41b46ef8e7283db06940f68c5381b638fa405ce151d261b9c36f8e730ca218cc62f41ed834a39f40f6880b1cb9253e0578e149017068c04f439b8012016c39d8c6905ba435c70a82a107560a8c16b820d0642096c3ee88af0fe60bb471f41ed834a068c74984990102075c02d8e3f03da1ab474841ed85b243220d2c1a3034a07b44a7839b1016034406e80af2279202e0f681a3034a253c1cd819f05a646c40ec808100b61cf405b87ab0f5e1ecc457889f10c21e7c419881f111e02bc71991b505e639646f1913c8d170aa462942f385e61abc345805b0e7a37ec33b880a9bf7016c39e8e20901712ec25b85ab08ce10241dd846287370764040837d10160b448d8805b016e37ec3d887530735132e26580cc9c430a5420783bb0b5645bc2314dfba3620b4402d80b70f5e227c40f87ab115e20cc3cf873d20da1cec39f87411cee390c6fd84af05e61b0c63786b11d2937ee39e91db1d12378e15484a118a7467488b494f834a202c0d181a503da253c629873d019611941dd82c523620764040805b016e1ebc44f881f013e068c0cf805b236a454c7054c53850e0e34173494f834a202c0f681a3129e1cf40d2906d18a646c404081d9033e0b4c02d80b70f5e227c3f08681013e382a629c09f1ca9253e0d186df0e7a069483686e70ca207b40ec808100121cec1be82d11bc61d4c6328c6b0cee31bc4a78dfb01ba314a6fdc7532362016c834494f8942253a6f1cde301a203748ed4de39c32084c168873d2362016c05b87ab0f5a22bc45887930fd60a447218def05520f146c2847708c50dde6f1846485e7016c39e85b70b5a102425a83bb08ce118a0f6c1a303da0bcc63480af1c3d0bce0d181ed033e46c40ec808106ee0bcc16282dd236a382c71986331adf036c6ef42f386ee068c0f6819f034a39a41798bf1859a0b5c70242f38e7a0a84015846308ce119425086df20da1b9c32891b103b2020402d873f0e8202dc3d588af10661b0c6fd85ad17e20bcc25c8c539c2218cc7384bf18cf219fc39881a115b5067e0cf8e6086ef07b439e81a520da068c8d881d90102016c7178e031c3e0b5c5f88e6922d20dda5f8c1a31c5e380c16b91b3034a1cf4065846108ca119c1dd8e5b1cc50dde3df80090e760eac19090f91b4a385c70e41ed834a068c8d881d90102016c39e81ed01960b1423283c506ee31a47108e1b006e036c5f84377834a07b406582c501860ddc405c0db01ba39946908e3a86ef068c36f873d034a41b4373865108ca0f14014846123620764040819d0012016c39d86e9016e1eac3d888af111a1e4c4058def0ea637ec690837718d60e7c63283210cee31bc2668c530b56310c2a4853f02a206040bd8d6f151537ee39d873f0e821b0c6fd81a118d6319433b8c6e9bf71cec8804def80b6460473641ed834a068c8d881d90102016c39e8e6903da31a472880b71bde410c6fd8e209bdf31a47138e2f0ea61cec39f874106ee1b0c6f78e1a9cd3002406780db01a203748ec82a1004603342508e3a83db068c1c68e6b0dbe1cf40d2906d0dce19448d881d90102016c39d873f0e8202dc3d588af0f3e07b43a98e69054200ac23284a1220a06846358c650cee1b0c63751178062) (ReplayFast.packedGroup 6 0x16c8654c09a33e30f2169c73d0e761abc3a98d10834f12bc39f8741015e1b0c05081a30e7a1cec7198e371c8641b471c8e3f0ea6069c0eb808100b60b6405b87b310c2223c3d8888d10be1eb445888290f5622bc3c981a30ea6170434684b118dd069e68686771a2102be05084af00121cec05782e50756069c5f683351c8d069e0d3906900121cec17283ab0642020402d84ab1c1a39cc16481d91b5202dc6998e22834f38dc2559068815f028425781a30102016c05781a718d22fb487b84ab22ca395471180b706fa1eb445887cd0fd606bc0088e40834f459405084af015e069c040800900b61cec1698e0b07360b2470f82131bf61a9c34e80bd0d5244dc15182a91bd50b4e257873f0e821b1c16947bf913a21da3d0c7e900120e6a169c08100b612bc05080af059602dc3d688b10f9a1eac457879319921cec05084af015e069c35182df0fd1069e040805b0e76032c25591651c1a395416a80b70f561ebc457889f0fe61f840d386230f41069e706805b1d060b4a057c08100121cec39f87411c6638dc0eb84ab0736388470d8e05129e084c6fd86c70d39028625781a30e7a1b9c36f873b0e7e1d0420381a70d86028405790bf0ca2342c5f88e050c660bbe8b98d02814345940d382ef18d246b40d184af0e7e1d043618c090142020402d873d016e1eac3d688af116220cc41487bf033e387c357917b096e467472b47bf834e0bbc63491ad0102016c05b87ad11621f343d588af0f26068c257873f0e821b0c60487bf19930df461e47bf8e7a1cec3df42ef895e1cfc3a081a70d86028420381a30102016c37386df1cd6194417780b703ae067c6858e3285df101c36f86e70ca239ac257873f0e821b0c3d587af115e227c3c9881f0fc20bbc62f8d0b23c601946644d0b8d5e2fc2664c5230012016c70c91e300e201d4002815b04b60c840ab4c5f880e1b7c37386510e7a1cec7198e051c8638fc3a986331a11069e05084af0e761cfc3a08e8d095e02845f69165034d2fb639d873f0e8239420d3c0a10102002402d873b034e46f405b87ab0f5a1ebc45788b1113e1e4c3e6881f0fc230f41be8e0b220a434403880750c460c84003815b0d4e10240618523027a055c6d541ed8102016c8de80b70f5e227c40f87ad11621f343d588af0f260a1c0d180090e7a46344a581af01e6004c00180f9081201bc5f68da6834f069c0f6894f0592382a0f6c1a70142020402d873b016e1fa489282df238e07b23f4c08100b602dc3d588af0fe61cec701918f2209069e7198e1b224a0b7c8da40a18142069c05791650fd1312e72b865d1a151fa60d180a118d2069c05791ad0102016c05b87ab0f5a22bc45887930f9a1fa41bc8c3d8346020402d916898131cf439d918d1c863124626881b8cf2312a3f4c4af0e7e1d04361873d0e76387c70d87bf9c5e1abc68887531c55069e05080cb00121cec0d391651cd2449a0d3c4a9014231a406584070346002402d873d0dbe1cec37481a707560c8419a83430a9212b43df82c70fd233241478c3c8f7f020402d80b70f5e227c40f87bf22f21fa4727881b22811fa671f85311b4d12b62038e2b1c4a36941e090f90a621f144128408834f12a406584af0102016c39d873f0e82069c8de91ae834f12a40508c69019612bc040805b0e761cfc3a08e1f1c360b2c8d740a1880e12bc0d186e70dbe1cfc3a080a10d86194425681a703ae067c5f886af0fd238ca5f8c73d0e76344468586851a091fa602d8e05181218cc5b941a78142027c05084ad034e0a1c5f887e91c292fc614384ad03461fa470591b31c311fa6040805b016e1eb445887cd0f5622bc3c981a3033a441403886330006067c8cf81ae8f2f38cc8d98e42895b39ac5f890be834f1d04065819d095e02843cb829d05420874161802b080e020402d80b70f5622bc3c98833034e12b439e846308ce11dc25b86af1bdd1e5e20386df0dce194439f87410d86396c71741a79c0a4424721820f18bd0286065800900b61cec05080b103b2459470a8e3f07560c840d38da31c55069e06582a1053a083415191148143032c040800900b61cec05083ab0642069c70a8e3f059202dc6998d8c834f1e5c14381a722da0b3c70241a78f2e002439d80cb01420eac19084a90102016c05b87af113e207c3f087e91036069c707481b8102016c05b87af113e207c3d688b110521eac457883303461cec1e0891308a6102431185230d3e392c354828b0976171c8b747e98196016c71c83c1081238c42988e171b4d1e5e065873b014212a4040805b0fd20a8414e8027041a08741518d8d1cde0b247078ded006a01c43c98797115e227c40d87f712260bdc31191869cdf032c06280810012016c71c9109078200d40388793115e206c3bc8409002e148c298852501ee369c71e8d8f02f6054a6c6c0cb0fd20a74151805b016e1ebc44f87e121963026004873b01960eac19091471c091fa602d873b1c36380c16480b7220a30243d540a18102028470a8e5d05aa39bc88240a18952032c040805b0fd23634150821d236a382c7198df5059202828dac4af0102016c39d873f0e82253c8d7c0b703da188c859c6c70d3d1fa625480bf0196020402d873b237a02dc3d581ed115e188c419869f0d5212ec25b90b308ce395c719846b08d244dc6bd87e91ca5363605f80cb0102))))) (q (q (q (ReplayFast.packedGroup 6 0xc840408e1106862fb46d891a9230603e40ea913a88a307b422582c700121cec0c682e507560c84050808100b643443f287dd10c222bc3d987f3016e0bd40ec86a923061a8a225c0090e76063417283ab064207b4050805b05de12946fe89410896367c1a184ad1c45112e0f680090142063417282ef094a250439d86a70c4637f471286e70dbe380c326916d0efd0bbe004873b07560c8402d8e2718d2435c1508e11054608341649114831b07b405081a30102016c39e916505de31a487b80b70f5a22c43e687eb1052112c0c6868b0d0239640cf8e5520da395c32e910708a20054233829305460aa46bd877b81d2026a340d0f722ca02041be81af0d02004407b829105460aa415291b70ef51a2e0c6844b01424594040805b03da0bbc63490f7016e1eb445888290f5622bc3cf81a30e7a1e8472c819f22f6395c69084a10d1635ea3d0c18d089602848b2808100b607b41778c6921ee02dc3d688b110521fac3e681a306fa06bc00880f705220a8c15482a50d021dec8d98c528ef7366c6c28e0100a234da340c73b0e7a3134624873f0e821b0c40d8e88831b112c0f682ef18d2068c39e873b0e7e1d047178e1f1c3a1a040c687530d7e38b43568d108d030bbc6348e1f089638bc8b2808100b607b487b80b70f62223442f87ad116220a43e6806703460674004873f0d020edc62b8c5302fe413485a468198d20ce48f0444b81424594040805b03da0bbc63490f7016e1eb445887eb0f9a1cec171844b0d02396425286a71c42188c6ef8e548d030b8c05081a301020df40d7801101ee0a4415182a9054a222c6ca8d811bf22fb402880bf0129112e1718c690e76389c25286a71c42188c6ef8e2285df02848b281ed0346020402d873d089639ac05b87ab0f5a1ebc45788b1113e1e4c3f987cd0fd620a43f082ef0d021dec72c8e55033e41b472b9107077e1094729477b834602841438e771cd64594040873d06fa31240d7801105220aa46be87a10ef638623d0d1650102068c1be81af000603cc39e894b0e763134004805b21a23a0c036832118de056c0a891d48d030bbc05091650102016c2258e6b016e1eac45787930d0225dc72c46898dce1b7c32446818896068c39f87410d02386462f8e148d030bbc05091650102016c2258e6b016e1eac45787f303da068c39e873b0e7e1d0434487a10d0230246378d0d0cee1afc6884c6f8cfe0bd2604c1ed0102016c05b87ab115e1e4c60447a185de112c05081a300121cfc1738e231cee01a472480cc8d131cf439d873f0e82389c3618e890d02188c3448bf08d0302dc3d588af0fe61eec1068c6685df02848b2808100b6112c73580b70f5e227c3f087ad11621fac3e687ab115e1e4c0f681a3080e1e841778c6f06fa382c340819e98df1b7c37386510346020439e873b189231340d78c47002203dc34282911b3637bc15182a900a634dc6c242ef8dbe112c37384070ca239ac8b281ed0346020402d873d0e760bbc7058e1f033e18cc68187bb1a12083433c87e9853e0a8c89b42ef8346112c36f86e7080e194439e873b05de38648a88e1485df112c8b2808100b639ac05b87ab115e1fcc0f68ddb0dbe1b9c203865103461cf439d87e90c660bbc5f847e9810207b47498df31d291e8636f86e7080e194439e873b0e7e1d0470886c31d1218cc1778d0488974594040805b08961e848de80b70f5622bc3c98c6f0fd225de72a84252302394a3f4c08100b602dc3d688b10fd61f3405091a903da068c1be81af00220a4415182a9054a25dc02d80b70f5622bc3f9873b0fd131be05091650102016c3d091bd016e1eac45787f3089646a40f6873b1c22084c3f4cdfb23151e860509165089646a400487a10736387a3d0c0a122ca112c8d481ed05961e82225c44b0fd246f40f681a30102016c05b87ad11621f343f58c6f1c160df40d7801105220a8c15482a512ef35cc4bb8dec98df1ebc44f87e10f5622bc3f984a500b61cec8c847e9a37a0284040805b1c22396410981d70f7618a4743444b880e07b422584a51d1e39b470f81d70fd1112e0f680a11c22389c72c82d505be0a740eb8c6e83db07b4225809e92830b743c0444b83da028471d80810012016c39d84a505ca1e041d586a71c360c84311844b1ad638141678e3f03b22592225c00905ca129439d86a707561b9c36f84070c9a0cd471841ed8346020402d8e3303ae250472182d9016e1eb445887cd0fd620a40f680af199231a42258e1a999338cc72181a30e7e1d0471f8c5f8ea61afc39e873b1a1a1b9c36f8d110cee30f63248d0883db38cc0eb89410346317c63481ec928338cc0eb80a11c7612944a08c6905c607b46b54941814238ec2528e3303ae068c040800900b6253c70280b70f5a22c43e687eb0736386c8c6914483db07b470d40a1a25e02820d3c37d064e2faa057c73d22450286057809f095e1cfc3a080af0d8602840d181a7128245940578e6b0102016c05b87ab115e1fcc0d38c3d18971abc17a4c3d815e39ac040805b016e1eac45787930142069c604d0b700e2020402d80b70f5a22c441481a3005e001c018844d187a361423382a30139250663491ad1812075c4a04c098e7a067c72a8e1f0d5e41b462549418102016c05b87ad11621f343d588af0f2631a405780a1034606740c68941181131be1518c3d8102) (ReplayFast.packedGroup 6 0x387c39e873b0ea6162405785c10b8a283c2aa842f1c5102be71786e70dbe388c32886870f8102b614880a18022084c0d78e0f0b123852004c689015e0a3434481ed0d12063405180b1015e0284004805b0e7636f46e080ad21ae0b7415082a30756083487940ad8142372c0c680a3016202bc004873b0efe36fc17283ab06421a2c05686a90fca1a8c34f8861094a12ac31188231b9a244c6e4418d8012438c00480af03461a240c681ed815e02846de8dc1059207b404f418d8012438c057818d051b00240d1c73b05c20eac19a80a11b8506360c6868901b602846e0418d8012063487180a11b7a0b246e0418d8d1202846e08dcb1b7a063424b8dd0831b02846e58085015e002402d873b016e36a43d7877f1b7e227c17287e11b420eaa057c0af01421a246e240af814200240c6828d00ce31a40d1839b05de1cf483684450142002402d86df0e761cfc3a086e905e642dc0578dc91bd2036c86c81bb010600a423284630916128423380b71ce21b0c34085490f561abc1698753115e33c441985ab09710bce004845121c6028402d8dc11b3a375c6ea80db093a02dc3d587af0f6622bc44f88611066207c44782f31cc60eec20485311ba11146050800900b643646e08dd71baa036c24e80b70f561ebc3d988af113e21843c98833103e223c1798e6300520eec1e28dc7006e30b2179c0a11baa12746e080db0e7e1d042508dcd0d86374417982d28737019c39d84a905c637dc5f6428d81420bbc4a7873d031a41b422280a100120a340578dc91c1a036c86c81bb01fa0e6a146c18d0d12253c0f684450142016c6ea8dc11b7a18c424e80db220a2dcc006825c83db1cf483680a10012016c25491251cc600a41e290ad1b8e37046e48dbd1b7e00dc06d80710f2622bc3ee8e830c52374a0c6c18d051a063473581ed0d1202846ea877f1b82372c6e48dbd010a126417780db014216ec02d80b70f561ebc457889f0f261fcc3f084511b3a0c9c4b2825b0cee08343f4445181b611440138c6688a301a4050805b08a2472c0368dbb005e00dc10e802d0786371a228c00900d2016c0ad81510642458412d41ed831a07b4146cc690d121dfa0f6c18d1cd61a242039139014237546e58dbd05de18cc04280a11ade37020c6c0a1001206340f68451031a1a24146439b9b5a1e046c8428d929e02846e58dbd014200241cd8dbf042602146e080db00b61cec1778dd121b637ec14641ed8012438c0f64781864e057c87441ed831a028439d8dc11b960b2c04281ed05c61a9c31182ef0ff107b60508dc1014236f40f682df1b7e084c24a80850596036c02d873b05de02dc3dd87ab0c4622bc34e87f31bb507b6203917c834746f487b8e1a831b002487180a105de12940c684ab091602fc065805b1b82372c6e68dc9059602140f681a308ce11a423586231b8e35b402780990546392a3bfc0a11bc91a2600490e28d0f38bc3198e0288a338848718dc8889f440c3c942ef83b6077c6d990d91ba107b6042805b0e76068c05b86230f561a7c45786a920a1068e02d80850f12244a050c0090142033c06c80db01ba068c6ee8e3b013e0b9425283ad1cc1068e05080db034607b417787971c7d112e705819f0e7a1b9c36f86511caa18cc68142ef8346028406d81ed0e7a1cec7198e431c3638fc63487531c0a0bbc8a48d0885df028406d81ed1c3631a434441ed8142037406d80cf0346002439e873f05de12940f68e3306fa252c06682e31c0a113c71b844b17d60ecc8d1836d02ae27340a8853901f638f40b68d8e889f0bbc25280a101b600240678e650e7a068c06e81ed1c660df44a580cd05c638146908e39014e028c040805b0e7e0f042258beb0766468c1b6815702a2148c0798409035e443c40e444b80120bbc25280a101ba036c0f68e3306fa068c39e80cf12960334171882885df02840c6c0dd01b638ea050c451013e11440c6848b0142002439d82e507561a9c35183210d520bbc2258dfd04de02d4343868b089e3852345c05b1af11a1e3bf8e3888970634228873b0916410a177c2e5091600240f6844b05de37f473a8e2488a306340d1873d0e76114434591b10f020df46248c4d0d0e3a4a3c0c18d0d1646c472e468b831a122c00487810d1638841718dfd1116395424a8e568d17063434590c11cb91a2e345873d034611441be894b1036002439f8e151ce620a45f58327076636cc1b68157139a054429c80fb1d1605b46cb468b834602840c6848b08a21a2c3c0881b06fa2504143873d0e8235f469082a905822c624a0c45106fa068c39e873b189a06342d98c45092e113c4a580090e7e20a45f5832707660edc1038365234a29f44e68b8d02a2044407d8d9290531bac36f8b0e90371e043458451031a126c72e818d093612540d1837d050e1cf43a08e7d1a420b046c187a185522c623c0c18d01421cf43c08e7120da454a3c0c18d0142126c742468b831a1a2c057877f892e38fa345c18d093638fa228c18d08a246c4749849d09321a0639e8db4895b0d8c1a54451831a002422590cf093638aa225c48b073507b671d8e1b05be1e020c6c18d03da027a177ce2705ba0bba0f6c18d03da0284004873b05ca0eac22582c708a212b425286a704de1cec0c682e5014200241d581ed08960b1c22884ad094a1a8c354808100b638540ec90c8895b)) (q (ReplayFast.packedGroup 6 0x2de20e8544814302846e58085016e36f46e880091a921b6437386df0e7e1d0437483b304f210cc6dd8dc70c3e10dc6e78dd3085a18346e4853f0c9a18a42928cda816f37146de894f1b9a37141778dc100be374422887ab115e1fcc07182f50d62374a050c0a11cae067c705808122ca397424b85891c8a00246ab86d90dce1d0413c81a30866394c30f80b71bea38cc39e87411c3e0afc1528b4f0c1a397a0d1ce330012355c13c8df5041e0b2402f873b0e7e1d0472c80e30f76188c0d182df2165068e71980e31bea387c15291370d62397a0cfce5d0b12067c71986e70dbe1cfc3a086bf0c92397c3568bf0831b0b7c35340b7885a3a3a057c6b10975028605086e70dbe1cec39f8741015e383c71c8e811cfa1d4c35f86491cfe1ab43138d3a815f1cfc1d991a701421b9c36f8741015e063405b8e150d7e19240d140b7831a02dc37386df0e761cfc3a0835d0d7e19240d18e910d5a189c896873083471cf439d85890ea62fc468686771a11063605b894f03ae020400486d90e7a1b9c36f873f0e82359470c8e93031e09e402f858906ba1afc324861b1d2a068c1938db703c606320d1cc0d1822194c605418d8012359403186df0dd205440ab8027053e0a8c8628e89085a10dc29f40b79c8638fc2c487531c86381439e86e70dbe1cec8a48c3c815f1cfc1d991a7014200240d1825d016e02bc6a78e031c2a1a24224839b236502de39f83b3234e028437586df0e8202ec0f1835305220bcc13c82bf1c2502be05091a70346097424c82e70dd61b7c05b80e7031a0d4c17980630b8a033425784a3051a02ba0c6d1a7093202dc07380a105ce1cf403280cd015e07b41be865d0b8a0e6c62440af8012354405784a30b8902de02f91a7034602844a781d701020a442248d7501aa063405b425d80121cf43a08d651c5e467c74982790b120afc70081a7854a2c620d1c0091aa6381470d87810b8902b602f825c8143068c3a080a105be0a848d3820d129e1bac37386df0e761cfc06481e30d4e1a8c1a98623015a078c0048d4f1ac2351c02f825d01f20c9c1ce41a38e82028416f829d0542087416191a701ce008c06684ab094a1b9c36f873b0e7e1d0436381a281431cec05080c9018e1a8c35386eb0dce1b7c39f8741234e078c1a985b9015a069a2dcc1e30c46253c7018e2b1b4a017c07c8327073a0982148c2910892069c3c085ba85231d0416086eb0dbe0d4c004873d1aa2386c7018e2b1b4a16241939195161209e460d40ada1f61b1a050c94f03ae02040508e0f1c4a017c109837d234e0a441be8e0f00be38e44a781d7010239f405688b10f5a201c2288e790012356c21b806303ae1b7c39f86e90766475c0c78321064e24546d7445181c6124405b40ad8012356c07580ac8523389471c873d0e761d041608d7f0552035458c8291164e1fac45887ad016e16e473e40a18dce1b7c39d874108a212948d380ef0d161e0422480a100861dfc8ca439b86fa03bc4a781d7015a22c4403843700c6253c0eb86df0e7e1ba41d991d7031e0c8448a839a815b02043e687eb0d0202b2050c0ef129e075c04080091a9e069c4168d6104264654050817f1162201c032837d03ae020400486d90dce1d048eb832102a2009c00d80f3035e1f3c44687ef05220a8c15280991a9a11e41b2861904a511261be894f03ae020439e874105821e2431882a901aa2c644878b210b12112470a80b7042646823c4c0090e7a20b43d08d448f030df4077873d00121d043748d531c7e16248ca8279057e37c458c82ad1aee010c04c9047086610dc4028d8f1c6a38f42808c308d1703bc39d84a5129e075c00486e70dbe1d046a88e1b1c0638ac02f84970b12465434580430eff09e421682bf0c9a0264264869c8d1700246a8818f1c5603bc0408d7501aa02dc3d8888d10be082c2e385df0b7e38a4292842d1c451a1e3d880b688a3114434391a70d13380c1be86891c291a1e22891a70b8b017c4a781d70b7617141be82130d123a1424686868d1316ec02180eb0e861b7c39f87410dd216248ca8279057e026423f8435085214fc2f2916e8d0f03ac0408e3f01c602dc3d688b10fd60a44340c2a31c25171602180eb129e075c04087411c3638ac71380e3092e02dc8ca87ab04f222bc15f8833013238b423386b1096d16ee3a1873d0e820b0424285bb06fa18c42e28e3b1d0a0aa42c48b188c631d04160873d1aee360c2c48b19183609e48ca45c58e7a11ac5898c250552477a2ddc74105821cf437586df0e76386c6ba8e2b1c4e16242358b2d184a31d460d838f04f20d2c5fb4451929e075c04080091a9e35746a88d5300be038c246837d042602dc3d688b10fd60a4415182a9054a35146a6804d08a212e6073809488a30df422842f380121cf439d8d4f1a8e35944168d61064e0bca228c73f0e8617ac004873d105a35846ae8d4b0b9a3112057c0af1c55112e25180cc873716248e283271c290bce3a98c12834f1bac36f835300121cf46a78d471aae20b40d342d389560332146c28d1cba3a4c1be865d10150a3636f86e70ca2162473b828d089619740cf428d8e7a0df48d98c471c3218a474a41ed80121cf46ab8d5b1aca0df432e882d1891068e326869e81431fac3e685890012355c1be80a11bc506363d8888d10be38ac0048d5102fa389471784991b7e) (q (ReplayFast.packedGroup 6 0x21942e84da587f241e26d1c7750d79368603e84429083210442c4d9f8eea0ee26cec7cf1069366e451872c9b2f2194433883f114a1414365872c9b2b18042ff802c9b2713b42c94d9184960c5a6c7c5770bc9363621285189b0f19d43ae4d85843a0a6a238c08500fe11c26c0c085010636024a6c8a5110911c62588470920725341c289029b0722943964d818bea19926bfc7770e9d35f602f882322c643848b3800d015935ee0428499105935e607380cc8f7f1efc31b439f86fa0e7a6bbd17f103935d61e08d738816113c0384d6f806e35b606d80709ad700dc2058d65889e01ba6b0c043012d171608185c49abf13cc2c94d5d83ce040c0d945ed8b02179e2f687490bcd356e08481b29ab30d8c0ac4d5783b60c9c09f4d5589e616742c94d5381fa35460f081b29a9f035c01e846f011d35360d981b70216164a4a7c2a50422253a6a5c527028935266a4849109363ff26a4d00d091e3ffa6a3c02901fe04041cd8d458c7218fc3794d338c0e1bca1e7c3cf079a1bca690c8250811343686180ac9a170c9c21190eb04b5340e34a875c99b716ac0fd4cc9a186096a60dcc1b04bd31d6180831698df12444164c6780ca07ac0664c5f8e36315e3b4876098a700c4237806f189b44340464c498f3a1fa425d41a380ca068a623c0d1006201ba622c5a70e9d30f6096813501fe0c5a618c56b09d62012616c3bd0811309607d81588d1707ac032868a868f0d1c1a086f2983745742074c13a39a0c5425a406d806206fc0e6806c982311bc0464c0d82320e1c0454c0ba1d6098a00bcf33002d0aee15d874e88f703a423d8096981344fc0384bf78b96149c0fd8db902812fc616486270d5a41ac0564bed8a6205125f5c2e50d492e363a383b896e7140408d4b4f87860e6a2dac2c7010616d2596c62307352c66870879b23992c4e3148b0f877a102a584c1eb139b03ec0a8497789a21b1a169c2e505a5259626486c6929f0b1c726829292970a8c6ff4941804e041418c8252927f362c3e549158f26473245bc783239922ce0e681bd02d200cc036487d81060a94108887c916303bc10548afa1aa01ba1e3c3c9078e1bca453c1d91059227e03790d50f95226e3b2905291331c6c3ae488f8eda4152446c8290ba1222e176888990fe1fda3f6c7ed1a461f32443c1630f950d460ad91cc86930d243728350910309848ae840a87331fbc8d5839890ff1e0c038407580b601d20d3c05f034d21f616391888f77017c3dd487b80be25923fcc0850ff121e61648df290e701845b942e780be0b9a438c083214921ae06e84b490d312448ac486185960bd242fc08522f5217624f90b4834b0b540d2485580fe4482429c1cf229521460e791c8852b123c14a46f580fe445a2bfc6f50afd01c602d807080e7016c039406f80b601ba0d4c0810351096e02f825a811f01fc047429381060a4a0d5c081035506be04081ae881b0184206440b80c2102a045c07f01151026030840888230184208440f80c2103a0d6c0810359097e02f825e84c7017c131426180be09820a2c05d0289050602e8140828701740a1413f80ba04fa226c0850899023603f808c852f020c14b4453810a114a146c17f0519212e4538878908b229c425483d914e21c2418c8b3106120be44f88508f73227c3dc482d915e45323bcc8af0ef1209e4578888901f22bc41347c9901e1f22414c86b10d1207e435885c903721ac42248199132221a409c89910f5203644c88728dab22dc36a480b916e2202404c80d10fd1fae40688548fd3203441e47e5901a20623f0c86110f91f76446885e8fb7223442947d9911a1f623bec8b10ef91f3e45888128f0b22c43ed46d591361b5200bc785002d1df63be80168ef31de400b406d81b2016c03647cd80be456a3e5c0f900ba44423e0c04f21711ce637a87388f671bd483047b180a241ba3d7c6f520c5186e37b861a86371bec18d431d8df60c723d6c067206509c603382708ec71cec3b1475f8e761d7a3aec73b0eb91d8639d87608a371be428d45958e7a16522cbc73d0b2d166639e85988b271cf42c9415180ca05420abc06502ad0566032815882ab01940aa415380ca054a30cc6f70c31188637b86208c3b1bdc30e461f8dee187a290c6f90a41147637c851c8a331be428c451f8df2147a18cc6fb06310c7e37d831e862f1bec18b47338dea1cca39bc6f50e6d1cd637a87348b371cf42cd47ab80ce408a004c0091ac11e860048d5e8f2f00246ac47898012354a3c0c0091aa11dfe0048d468e6300246a246d98ed21d3a345c2e522511a260b781fa8d0301940f1817f02a101b68aa806c8c63078c032817721e9171603281e302fa05422ddc671057d16e616580df05d916d6154918888a344d43f544498ce211fa211c1d700be0c9c877407581b601d21cec5b70b6a361c1cf439b80d2108a14ec2d500be075c8eb829d21a10bce8cc87e485df1d241d942e785aa075c1be90d1073e0a763f0889f10110a46406882e83db22bc3e541a7a1a20a2c86940a1927e02820cfc0290809028600480a1033e352413b8dc2833f0284004819f01421cfc0d382770765069e0f6837d014231a4004825d034e09cc6aa41a78012354c39e87411a9a0afc0d3428d80ce078c19c815084bb002441641ed814231a40048d5104ee38720d1c1e30199067e6ab82771c89) (ReplayFast.packedGroup 6 0x1814016502d8dfe40b43aa5123877e11a4226507f844641fa890c2290541384e0198e12a0d3007c8349117860204aa34fc21b04e11a7634e80cb0d3d412e16580e30d62412a6cec46f007a035c24783bd1b3a30b440e91630f9e20dc1f0855b09693676237803d01ae15442aa83e11b3a12d2654c5510aaa155c65451159afe082a819c7010be640cc39551118b4e147a36cc73b0db1442626f85028f231e443aa41c7838e07ea727d09b0fe2393a77ac1c5037a3bd27f0c1ef0bb13ec67f98fe10cba3ec2883c1dd21fb14c40a050ad838a034c0464e638072070c08d477f8c520b2406f8d7d0822003c00a90a48dd3169c275851e84bb0314060806900ca018c01280210dd21b7c39e877f1cc642b42a4853104ba257287dc71f0a9143e63c9806ea1ef0ac404750f591521cba879c20f04b543be37886e50a912526381872c91f323e4490492584261eea3fac2cf22e91e163c287f491c30e2447048f98702252210bc8f90712249210ac217042a1b52874c7290daa2282872c5fd0c35438e37686e10a89437616a89d2a1b724cc327c3891211192e32786e10c954366018911ea1a7003c2084eaf8dfe1d52750c20f21493a7e062802521a5392e0ea8e4a9d37167c3a74e999d323a8474b81bf1d3d3a6674c8e9b03863aba74cc1c5037a3a62869c66908bd35ce00a80051ae504ee2f9860e827304ec09c90fca1a335dc04643618e2e0d8473850cf8cde1d3a864c1150a15431625790c380d2018c2204d6b877a35aa764c71121853b0e034806500c63b2475685291d85430e3b290869e8305747544f1b9e36058c0b48f109e373c6c0af8f40a183098c8758144a17f058c7bd501f86de402e03380630505402680f90090c4e402a80fc6290c66407a85cc0691fb122363ac888d117d233e4648381119d4136821904ca16f01a403390b58bfa1932859c1151bd942ae3cc882123a21022852c2c90f7521ce43980aca133079c29c818502a5423610782d7015921fe25a887f106d340e3b38d029cd30b847345079878a117270fc71d0ebd1f461be82a90fa206a400180111c3d1f463e8911b0fe21e944388005011541be2c481ae9c3f0b1c70f506b83aa03e40a2506989ea418e1e986f28d8b05dc0a946c18d821d1c3624c5f83b60512601c70518061ffc5f94c039806317c3828385074a29ca82bc6fb20ad41862b885e51c4e134a829c4a907a6117a6c6c7690ad217942758d8d0a7d300e38187051805216e40c885a98071ffc6015051a0a2414c4c681151545414e088811713d941464db8a5f02262eba826c8c511a6045c4645043a086239c08a88f4a087044c088891ea067228c437860ea0471a3c806c7190eb93ffe38087289ffb13ac77bc7230de53a562fa860e8fff1c741d28e548d9b1964366880d0c221b24368872b21320c42366c7ff11520c44366872a9d17079470a481f8b5a207c36786cb0cc243743aa481f8b5a207c7454e938dfe1ca2748c36f1ce13a3e2fe86189d1b1c8c29f4dcb8bea372c3304e8b8b5a1632744c6770bf21982743c3ed07fa00b20cfc01b033d3a16027809c9d071c4c7384e8184860af273fc243063d343668680709cfb01f41424e799f663c141548fbe9cef212429a4e7582263962739c7710e221cca738c7710e6539be10383b89cdb206c2814e6b8aee146205bc71f016d39961c790309cc317d43084e5f8dde0c7272ec4df0a09396e387908c9cb313742a885049caf17d414584470cc939563b587609aeb12546ba48ad8e0a22b23c7c78f065522b6195872d0f1f1e3c4564e5383863bda728d0d5027d08a6114822b0de5393e04182c716dd393624c83c10c661042725c0f91c05392622f84650b423752723c085092e20b2722c2d503be459a091c36702460c7a2e1c5c90b85390e0f481b29c831c1c3ab4e3f83ca033245ac8b5114138f632c86151c7740dc3954e39882a00b2713c0651c4d184e2fa86129c6f1eac13f4e3588d611a476f4e338d6a38c63c588a89c5f409c716c8a3107e1412715c3c1092a35966b284089c533b9c0b38ecc9c4f01a42a0432f81de039c772432986521b341974e258cba253a711c633081d38862c4844c9c3f0aa404587a72135387632182709c37446c3d2808c9c330c5425b4e178b8e12d25b9c03f16e5385616e80cc9c27036c0374e118f3201ba707c5010ac11ede28087b700dd383607a80f91d9d1ede3db811a9c1731240374e058efa1e52701c05d215538061548213213537f602a802c9bf71da43ae4df98c061c843794451858e0bb4228909a85270b1c10882a5052537de24e8625081537d60f3810302b1207e40f88bf10b6206433c86610d921d526f9cb9b070e2c9a6f8c2070b4617a2421c843101a37be2f986109bdb13742a685049bd717cc8724de9905222fa6f2c7710771378e1b787ae9bbb090c18b4ddb824e0d9c18c4dd78b4614623b6c76d0e6537562798594826b03f40d9412f826a006c0974dd38cf21d5a6e8c5190dda18626e7c4ed1009373627685189b97183c41ec83d1109372633386c69b8f167c276851a9b8b20fc437860f0d9e140a6e1c4dd107e140a6e0c4ed0a3d36fe39185489b7b1dd435f4dbb87f236e6275851c9b6f0db40cd4db584960c7a6d9c7770bc936c6275851a9b5f0ffc30f4dad8e4605341a64dab8eee36a637d874e9b4f)))) (q (q (ReplayFast.packedGroup 6 0x4ac626a86c0a55f1ca481b8e60a55b15742a789faa54f21bc41f8e61254e1412309d1d70c254aae34387dd0b7d4aa61bf8e60a54f043c117831ca54b043c0b845738ae61cda41ec5f50d6a0a9c157883d253d4a8e2d685af19954a862d685af13f13cc6798929f8bea198a94ec36b1ce5211609e870f09ca16ac2c788450a69132e25e84caa5370f3c1cd529987b644248eb8614a52f199c93984310d8d40be817872ca52b0dac6c8529384961872948c4a108c14a3e33c9266a51b0dbc6cf528b8b5e46d2944c4471d1138c69328e3123a11af634a84c30d794a1e134864ca5031c8494052858cce4392941c6670c414a0620e864ca0fb41f4396527f896219e4359527d849a188260fc6ff0e0a1c0460f471189521c4293dc5f90cee198a5bec7050e062df25e6c64d0c8e09b43514bb997722f342d58bc2977316bc2d68bb8936b49ec4da8557177549ee2af8553136149e64d38555169549de500844713b547be8f78486a4eb093430e52738cce1862938c3c508bd49be33c8eaea4db111c40f4da78b56369c810514d89d64532935c72104de17f4324526989b61462933ce3317c5499633f86570d65472633691c890b316bc84f4845908a2162388c7650e21498e16690caa4c305442a451ed8b5a47b292fc7210c0a1bca92ec5b70b5a3362919c8a523fd2bee9198afaa4b737fc24452598b6e3342607cc0f0e59495e81b8728a4ab180411d861aa4a722144258636a4a3014428f4e3b9c763a52736ce6d10e9493e26f84dd199948761c4921ca49b0e24523524b822a1412924c6850e0e1d52923c3871485366e17d889d1b3549161ed8dc4a4871dd44b252418a96110291fc113137d1b0e3618460a47b14c4774523b89a21b0291ccaf30716295a3f0c7e11045483e9078874a46f0e2451e523587162942919c38b14c148c61c58a5ea2e317cc3809170a45f101c31a4b818e022e02916c721069d48ae2798e8ca42717f43909212a4531c8c0a68542a44f1c7c20e853ea44b15744db47118e221d728ffc70123fd48862579220809b013404e506387a2418a911c5f90d0a1982910c6750d79487e1c38a3ea43b0e1c522521b8dc6165290cc04d012d485e32a8ffea42b12842f2521384de1932908c0e9012d483e40d850aa41b358416146c389421b0a905ce870c3148261c48ad2a40f0e2454852058cea1afa901c4a108bd480637f91ff8caa1caa8fec3db20ed47ee38f8646a3f30f2c253845ea3ef091c15f51f58a9e2aba477c389070223ba361c4a90d85454e8a98540a3e71cec38d86f2a3e301f409551ef88ca128424451ed8b5e33128f5c35d069147a607e812a9b4f215c6d351e785f60c428f2c6ff23c1478e27a802ca3c3045460a51df829a452a8eec26f0c95476e3bb85e5095e1aca8ecc76b0eb9475e40d8874845708ac10e861aa2931c048a48e88a3ab195c8da9195a32a22ea8e8c6571ffd473e37686e10a7d47261fb8e8ea38f19fc32b90b0a19b079c86651c58da614128e1c6590d694706451872ea37b0e2456751b79106224c35951b58e0e19fc3aa51b38322082a659ccbb0cfe32ca8d8c6790d0a32d28d7c5ad0b5e322a8d6c117022a265a8d5c6790d0a2f728d4c4f70de5334e2db8cd29b7f13dc0a78dbea34f371445151a581c643c28d1c7730bd5428e851850aa34315642854c25984a06628cfc6771971467645a872c94c7458453151998cf242c2798c819117a1d5a793cf271e621d4c7965195914a2f8a720c67f1c8146460f080cca05b18a4816518f86be0d228c6c2470c4120f641e8610a3171bfc81c518991461ca28c3c2470585460e16f86c0a30310ac3254b97972e0e14532517d817a02ec1508027036545ee07e8132a2f3154c4f351758702260247ac38911e92e3e5c7917387120e0453f4b8f971e0e1452e516f87020e2453c4b8994ae0e145c4516d83de45a61c683b6a2cb23d41c4891ea2c30e241c08a84972b1bfc3828b8494c72e541c28a6290ff037443f47d185961f425fbc1d317ed250607d8940a2bb12a472450338caa40ca855c0dd2155312e0718c4a9c8b017c722468981b21a222e1c4910b850e7e168839e9a170b546854d478956351a731c0f71cc543de01d90f6903f19e440f506f83b241ba7fec6f91ff9352e0ee8d4a9c4712747114c1181ae30424bbc77312ed2596334896498a7035c629487185a221c2434c0e110d1218606f886090bf125442f485d83be2172891c5a31cd542b62469122a13300e485646c583c61b126c6c71b1b1939a60f58e689c3b040c84c4db58ca637ba3cbc2e31c391bd61b28db48aff034437a425d8ede15fa004c06300d21e5c12e80089c3f1dac70f50238ece408a23dc04b08f5456e0c09064a2b318cc4395155896217423c6ce590f1a40a272cc1151cb1454e7468630a2a3131c2f2514d8ad61462748c7131d21387e1d28e1ea29715d42a05149929a1cb28a3c6b71c621cba8a2c6f1069d45061de840c984b055c612819aa27f0a942dc4d7389520b7c35048739ae621ca7f1c0510265310e55c83851885315632c865718a93da67f18ff50cba3eca77ac3db0c25394e77a8e531ed144ee2d1851aa2731c2c38187091a79278e51089e307b627ca42ac03110a944d62e784ba9ac303946b0512f808a03ec0bc812ca25b28f452283db147d449e2768594a24b) (q (ReplayFast.packedGroup 6 0x1c7448b89210aa61bf439688a1100225a4369852d065925a637e9337042e04e449085530eb21c7448b872d115620a44508849114620fc03280632102232485c891f1bda174c08781ef12d142e609c89210dfa4cdc10b85530eb21c7448b872d1142212484088c91f5a019c2be8faa9f5b1c7448b8719125a24842a986fd00ca3eb4319862f0c521ca445188a1064614b419286d49f5b1c747d689169f9701a409e832711920db47e54fad80d201947ad90b9027a0db44644759a66e085c09c89210aa601a403289350b5e1d647ad8fad119204f485c835d122d3eb603380691f4601947ad919d1fb20c9c1af89168eb3085c09c8921126a16bc99b855300ce01949a68fab1e9a3eb4490852d126a16bc2a987270eb2232409e89170f221c84312892c8eb3248449a85af0afa1d6448f534d80d2019c816892d0c9619d43c8502d8c6640b273bd19d064e39dc4a4534980ca0c9c7a95337a31e407c499518fa03e193a75cd1b91d7125a61b68192917f0f5c257843a8eb301a40318759117222fc41f88290a064cdc2e847598dfa01a403380650eb21d541c686750c96463c392495d842e25a42d785ad12b9468646e85af11a9427e031806704fe00640118dbd2676199c1294f1987f249ca607c0090e9d138649c85af128d04e609c856b1c4d04e609c8e2684af1564607417586da066209cc71521b6152c38d871f0e461bf49a48917126a24b439688a3115615d441f87c71052008400c81311192085c48f88c1018202e4033820b209a239c28291a1213e07cc27085b30bb205c40ba8f19006e037412c825702714d26391934926970e2447453498dfa152c39688a30ffa0bec03380630aea41341889347845e09fa9a2c35d05054d0e03480671f224d062988f989ecf1bbc370834e9ecb0c04642421780ce018c1418365042d3d5e06e80e102e50c8e7b3875b1eae3d94191852b11394cfe17c86d49c0b38140384e2d9c5a1ca26b2c5311ac94cf694f822f050e0afa99dc66b1b794ce604b82c29b87370c451533787ae12bc21e50f787f23a3a855c48f2155312e1668c4a873f075c1cf4daf8cda36ba6f8c0d521ed37362ce8dd4847f19bc11f4d8d8b3e3732362c0fb0d89358e2d18d8c8273017409c448380ba358a147c7771be1069e14781a68903120c3a684809acb058c8558f3310a6004c0018d649c9702047255335883a15d422053338ed216742f5469b8e321a6c3af53318ed20ee2997c61924aa3a1a996c30506314cae1178614a653082493a445788ae164a93ac3a9074e033285bc309060e1c8485b85fd25823a1c93a902ea64f3cac75e815f1ea122d645a8e92a5ff031c06486a2a5df1a4c360527981ca02621f9c5ff07e618623e8c0d50fa149768878794a2731bfc97746418c821bca11fc601047e186a115c22b05413d0634982a099f7014c0984ccda4ba333467d4f1ba2724bfa759cf851e0a0ab47d94789a4f22d62398cf1b1d663d0475143f18f120fc439851a98e3e46a27d7c6670c353c0e7d78fbd05523c0a992d1af0d813bde39e902f09e63bda991c38d20611e060f3815287e3435c1f882a90f01304601e8c10853f087414f532183ce040c0a841bb83d206ea789c3c500593ad623185ff078a187a580c38307022c02752ceb51e3a3a940b18f12a63f0504005882ca63b03d40a04f4385ca0eaa75aceb51d5605a47a14eb582ba057c75a4d49892e352298dc3d108b94c661a7834b03d6054a977d13925dd4c5e17286a6a62b14c4725531386023bda3c7c6ff0f1e424a988c721205e1bca987c34f1fcb041c379496d92da3f92986c303060a00b2817c307205d46be05e80bf0d4d40be184802c9fd31bfc81747918dfe1e427e6c6cb0a0533362d78ccc993746bc64d496d9fd21d4c7e6496992da25a42d58960a6171c8c27b83090de54276391909ca61305341a453079d1a1c8c982c6f106954a864d985b71361326e64685b7193528269508a090b6e27ea981ca0f0b56281a07fc0ff02021bca980c549020a1bca97fc70119d5322e645854f0aba27e297ec019004a018c0348405087d4bee2db9194a5f30e346e94c939926153c2ae8a00a5ef155c4f94c8b93d2155c6454cc1998228cc2a88cee967b2cf42a7855d13412cf659e8557133d324e649855713e14bd65a18b4b0aa2269a884d10910d9366e2728d9a98471bfc3828c22a5e7195432c8bdca5e31b8c28c52ef8e0e33a2976c5f50cc10dde2548376a5d7134422052e9983e1ca2665c4df09ba332a973c3651b3d4b9609e8f50a5c74b0c18b52e18cf238cc749510989ca1b52309c61322114b7e03e858108852136384884d0ea94b7689e8834a5b7341c668c6530cee20f242dca110aae33422c8c85b0b214b662a9855f13f94b5e38f86f3224b180c89252878c0a4a1a96ac41d0c061932934c3d724d14b4e1f7851e909b213429a51958cb2465493752b78cf24ada8cec6ff233943d687a8610a5a315ac2a152cf8596038c86552cd86ba4b2e3ba83b2a593154c2ac8b3c9cef39dc45052c78d0a4a7a962c56b1b614b0e11c824900594b06390826f0c06105c32652bf845e321295ec36d1b3d3bd61ed920f1de94aee69584b4a573038c22852b78cb220f295ac80f0f3d43d640690f4a56738b4397483d907a224c43788831cc20aac94f4e4f858e393a6cdc7051b35) (ReplayFast.packedGroup 6 0x2b1c56587750d8e1afc4b284d5012e3d04160464f842e3a441b78771158e0ecc1dc838d03ca0dfc56586c70d7e0b948af437f9c820dfc6da462d857e18b43158acc8c5b0afc161818d158a085c5f1909323fe19642a58ac7159636f43ba86c70d22259416f84d5019a35843e0827f0c8610fa0c6c751048e0afc3158acd17c6186c2fe8ac70cae2b2c6de87750d8e130c0c6462b9d220dbc1b087ab04f90e661aa909684330dec10c83992135175e0718491219517562fa880d10324cf430845d38cf24c8c1db458fa36e198229bc54f1b86424a29ac5891ed5142631986271fb50c3e437883f0c2a0c3c284453381c60bc425b87e90ff514b601980f7037a03640d5925d00dd13860ee85272639120e24d8c2c884712541e0840886e3078c0bf820a865700cc3db432983aa0502192c1dd17d9095e1de82158a020f820d4c59f224d016647c801703523b2410b825700b2085409e88ce84af154c2aa88da842b005c02c806503521dac0338f4b00c63aac0348f59042a0bec09c82171ec61d847b0838d0b623d3c45688c310f108560d480590e1e005c09c88c9027a3b2412b41a980b21c3c00b8139042e06a4467813d064a15ec48f8215100620fc8218dec864b233c09e876502721d841c682170e1e0bec1958803107e42cc2bd88f48353233c02c870f002e04e409e81a904af24cc81488a1100208563b58761071a246417f832a8353193c02c82fb002e1dac09e854b027222b41c6876080b3005c3ff934b122d005e09c821700d2019c03280170a964cdc47c8949114240ac0d489350b5e46143c8838d0cea016448b83530dde19444969249125d01660d48217002e4cdc47c893500b223242d7854b1292228442483250da6420202cc54b1292228481591850b5e1e4416c88c1115620a442488a3107e1c0c033806300b2056c2be891f09ba37b483b82570ba214d429988e1039e0384247916709061e0c73b8eb88353005c99b88f9027206a410a83290a96085c4a488a12056108c2d791b506e21e444a18675213d108e1ae89468653152c10b835d09c2251c49e87910cea0ca21b8c54b12922284815870300d2019c03285af230a1e441c6867506a60be48048370842b005c99b88f903520bec10a836d06490dc6034806700ca3e8c7a6862b0a5a1b52192c0170a964cdc10b88f90b5e1e4433a8949114240ac034806500c60c9419488d7236a427c46c432980d2019c3254325929222848159185072a16bc3c888ab10521f1c4008703027a0cb47568f5b205a12744398f5703ee175a10ac017266e23e40d4821506da237210ac329042d06a62a582171292228481588a3107e08540d483250afa2374194c13d065108562a582170a6e2524450902b00d2019c03285af230a1e447ec8f99071a19d481683490c9624f20d4c0670b5e18b48c240178272085c03280630352005c0cb821506e2108c80f88da8847155499343718e6e257a10ac06500c6065c10a88d50abe4c9a10ac06500c6065c2a9932723423faa00bc1a9042e01a4033806506e2005c37f84232126228481588f90b5e461476190071f563d8478a875905aa14b481680f503b6057c09f82151815108e00b82170aa623e200bc21706e206a40328063002e108c2d785550a9a407c46d8959032a371c0f78967218a175443288570b1e24240d08950802f0dc40d480170847407c4af4017842e01a4033806500c601642d78709203e3b0c8038fab1ec23c5446180330a5a057c07a88db032a07bc45f89591b8e259c2e9886510c6215c81582152042163c8c283c1002e108a45fc52d0e1216bc2e9886510c620fc815821520ee46141de80171aad0dc60d4806500c624d4485819503de22fc1b8897a917f258410b806900c6154c4a488a3115620fc41485d312ba371c45f895a9217258410b806500c623742aa8ea503de0dbc4bd8949114622ac41f88292166256c6e3895d0ba506a60d48537126906a60108019026606a447c462da6923e620d4c62d12ba242c8c7890b07121c2410b855300ce3eac0328f6100d2401c2968e77121603040108019025606d40ad8f7303aa03e43e587bd221e0e040d4490ba03e085c499855311ce248c0608021036a3dcc0d089188c5b13b431648bfa0ee22fc2ec48ed80d2019449c914b1199238607a84e90a691d6e7a990bf1d7d1d6603380651f560c9c7b046d1870e2382317c387121904e609c8381071223b2061c0c5018619ac350462d818200842cf81b30b290ca62a9894911561f1c1948111121514de1c08952865305c40f9890a864b085c4ad8ded022e242a191c36d201504e610b933702721b5c37189210aa61d6438c876b125a25a42d589230646137448f859f0b26303c2228e9f1262452449743238272248410b89690eb24cdc3b585530dfa019c032872d114622a4450881310020c941918f4b0e3a245c38c892d0dfa1b8419683290da20e343b186750c6e195432b8929252e24c2191c8490dfa154c29b871d122e1c6449680650c6618bc3148322855f0abc86543258dfa154c38c892d0e3a245c39688a100d214c409e88c91e920c941b68fcb0eb61b543168fdc9e9304f4464836d268525a63ac871d122e4cdc10b81391242154c37e806900ce01947d689691f423d2409e88c9129215f4450891f109213742994969842e04e499b87591f5a))) (q (ReplayFast.packedGroup 6 0x215e10882a508a1213676c8ed310fa3b5a425c083058e0a948654849858e0bd240cc7e50f511e0608187809013011463e4803894e0f2c1cd47c18c4e42343f388090cb51ede6be840b0edb003c00a87ba8ba3127c24985d08eb3199c6de47558cd60afa341c59d0b2916ce34185b30ea91cce07d81548e3b07ac0ab4713a42a164a328c2072661193e0a681988ae70e245784395891a12da18dc31b246e2bc21b5c4eb0ad614fa1adc05504a50d5e38a857286370c6c59c877106362ce41b58e7316760d5c582873320aa1c4c38a854b16662cac12e85830af62cbc4ce8b290b5e04f426e884d0d0a2cd218dc357160a24441ad8b330caa195c5988b370496199c822861b07ae0fe43778b29063615744ce836907290c6e81388a3107e28f4285810f0226194418d435b86b62cc432c864f166d1c26986802d023a0c62327c91125ce0d9496581e50e121a3c348869316760334104864e8e134ac436084c3019a0b8435ac64b085a0a0a328c369133918b62d184d10ee6363a283c07d26690d6e1ab8b050df6244412585fd0c3a186c1eb874107fa0fb41fc930d16520c5c18e8369021e26742ae9027114620fc28384db09ba1bcc38f8b2a86af0d5c59c835b0e2e31d484b80510ca22cdc1808911252a2cc43298b33258209bc9618941069d0d5e18083570d6a18b459946b586ae0c04488872104de0d3c6c892c1062e09244a092c28ca30d6c3b6462d8caa364459845f786b21c741808f6507321dac1d28ddb00a20d3482e83b48793049c2be851c872b199c1259255208a186c18d83c900a604740164233846626942ac899e854f2d0c5ac855b134d08ce2af855d167d063659e92f4829305240c68651054e2b341ca823315950e561b7928d25961ebc14281e501d646ca119cac70e8e0dbc1d9838d1c8222f41198ac51ce21ebc14286e1086a1872153c651158e05243a687470c5a2b2c33f83950cde19b45218ac9151e17e43db85f707660e3472088b911060a9c33145f78bf2195c33f87070d6a4b8444988951122220c425902b1d1218d48da8445088e149455d8d5f155d0e5e3ac9030872b194456381490c5a2b2c32b867f11f623dc56285f706ba40c43db91ff14de0e5c1ca87088bef2b1431685f7159518b6335866714862b1456486850c5a228c900465182920634328866b14861edc6cf92cb050a0794387c0eb00fa082a328c149031a1942316c8830c5a4a7a328cacb1d222b3437f865106ca29743878ac50cb22f8c1c388a31152290c441878b0ce22b2454786791c764bb43c8c4690d651c3e7488acd0e961d04387465195963a44566874b0e821944562870f8bfa085c30e83d707f22a8429b8aaf0e3e10749438e8709ee4c02328cacd0bef1bfc3a3865917c6228481583b325f22b220c6c22f031a2b142fb8ac71d222b3437f86511596196481c85f5159119462fb8ac71d222b343a382170cd6290c3db83b30c9f0e346cf81e50c9e1b0497786750d223fa4066854b01d6110432182828bef1d1c3a88791159619ac52187b70bee2b3438786508f6f0d9432847918be61c1c1bf8653071a40e4566836f07650636337818c8e1f3a4497392cb03ca39c43d786e50632062c832820b262e03bc360464f83ca130c07780cd04160b8485045f78caa37bc40688a9240116f62de868686e312440ef92ce85d30e8c1d842338cfe194c2f98707102618dc12a827c82930524450902b04663a441b78771158e0ba41b88acb0eb239021b8c7710f221b1a174c2e9158a08bc32742e986de39c437286e1215e0ba430d4233846629fa174ca5d048e491a119c2e9158a08cc566875106e240c42fb86d30f8117de125870e86e30ba4562838f14de0bac8b98a5c85d7092c7b242e984662b3437f8149114240ac454878b114621bc47d88f706e22b2c3db8a43070e29741b288030d663abc3ab91c30922077c1c682e905d60ec48cb917f14fe39945378f65073208bc82386111bde38f42fb8ac70f7630441378ef890070dc43e0cacb0cf22b223dbc371159608cc0a488a90c562b22384c8a1205622a43c586b31d5e175c8e1462b8cf217521b8c77504662b3437f8149114240ac35f86750eae0e343ba83b306ba29bc7328a7e84672b3437f8149114240ac1198ac50cb22b2c3ba86bf0cea1d5c1c68a7f071e25e45374233959a1d441b88acb04661b4a1b8c657158e17f430d8233848e06361258651148505260c68a4302920dc45658233159a2f8c3848659158e439456242339d220dbc7388ac70dca1b84642861b14ba2b1411986531f090dc63a881490da62b143ba818d14861b1c35f86750c561e445668655158e0dc4564479186de1ebc21b82848c57290c5f18acd06de18ac1428dff1d651b4e3ba92850d8e1afc31084a50d4e0b8c219827e829306345218149158e1e4456691ff0da51e461178a430c9e1b4a3b2c37f0eb30e341d9470f87022972384c65717c5052610b8e91159a2f8c849854b0e122b2c32c8ac51d1e0fe41f6823b049a2a84016855d0a9e262c5578149083a1c7c27b85448e13063452187750d8e1afc33a8ac906e21b4e562824b0ca30e1c52e43719d222b34849854b0dfe13541b8838d1e6218b61458a7e86e31dd47488acd07660edc1b8836d131640a4557841d0a8106360c68ac50c5a08bc11b82450c9e2b345f191ff0cb2) (q (ReplayFast.packedGroup 6 0x40a691e8ecc9fcb04147f2502182b6058c0a88ecc9f4b0b1c152893c8b8b148c2988fa4852b07740ec81d31d9a3b3c76885c5052a3a5a809d1031ec21eb43d58ee12013188c2074de189223782803c0cf1dca0cbc076842b1da23a5c773816f2399400e2498ee49fb33b6c1398ed29f973d5c7694fad906e20cc898931e832b3ba40ca852516323b9a0cacee92206051c0ad80cf0812003c0038edb00de0ce419b87831daa391476e4147832a2c640a38f1582fe3b6a58cc1871db523de1648ed8832b3a44772842d1f463b820a3c19b06723b5474b814d02b60c84053848b1ad2359c0cd833d06660cdc76e81471dca123c77091cd25361e4c31188f6828f05340a3814b163203b40ca4b19829a052c032815b0642029c2458d691ace3c5474b819b06720cf41998ed516323b8494d8623084a3b7c8dc879311ef444c47b4b19814e02d4245849d1dda033416f8ed704262c6412d4e9189223ba26fec3c71bf937d60338d691ace472c0378ed3005e086c01b802d078e3b7a604cedb06723b32537c20f0592123c07184a91dd23b8c0428a6f1da2074c46e90a494df0214247806114de208c8b190e122ce096c0ee81d906423b342e28ece94df0f0420588dd8c523baa14ac0611db2038c01a80710f26440c88982951daa0b2410788dd04b63bb419084a91dd23b8c723842303ba07642918ecd1bea3b3a14aced901c600d4038879d0fd21e4c881848b052a188c6048eed09523ba477180850846148c29885251d9a3b9c0c08a6f0f020d0c7678edd03ae3a4214ac48b01c6244c77184a91dda1abc14a84ba9f5703ac1978e971f4f00d47d04fa582b23b327d1c49b1dd13e8606e80709f3f0b2c76e418f831e3b6a413c0eb00c6123c0308fa1001e0f047718fa3104e12a47cf86291daa0b8c06681cb03ca3ba476e85c920963b627cfc48f1f3e103a7d1ceed0d1a3b627d0c48f104e10247cfc5251dd1209e8b18837091e3ba42e48ed9015f038c05747e18d1a3baa178c2a505e116c619c8eda852b127414a840f104e16c4774465b8c4a36f46fb87e10cb53e1694d8ee09ee707847684f61866a3b6a492c08312493d6e130887b2226000487c48dd81c60b5c46e48919dbe11ce23988909eb3127c77449d98d5a189c3dd8083001a3b5c5f882dd13b11eee164805f0f7644dc1068213054641d476b4e898c4e34347444f5784f23b6a7a5cf531e963b727a9c1df1dd13d2e7a58f4f9d9e3d360ec8ee89e973ba40ee8ecd1e93040c7214d0d800200346864f41a39a3a5a4e9cecd1c52274a413c3bd1dbe001c00782cd01c6123c03087b50fd23ba407186af09760b342e48ee7086a46ec74b468d9896189416686af01c6123c3fb87f30ff6458c41387e9081e1a3425d85af1dd1302676c82cd01c6237476a8c091e6b09cc76d4c099db20b3435780e31da600d46044f1d9e3a3b4434081031d9e075c798c3ad1db93c760e68ecf1e2f0db49904f1583063b6a778c6ad1db13b2636380ed05093b0e4c2898b0ab2265275cc317212e3abe028812c98bb2b641c28c5c994715742af8ca29d5b1a7c142458b96ea2d6c2ac8b44854f03642c5423384660a9a755c84113ed2bce3918542933f267c5798a3f022a28da579c11102262bca4cfc99f12fa045c4cc4e9f8ece254a74dce9b1e6a11b47724e9b88de11a47714e91859646ea747c48f226904ce0258132872b11a41ca4e8985ae441266dc1d51e66446c3ec814119b606aa705c0dd1c1534ae69584b69ab3004c2044a61931e2a9408a8a60908346b491f8a688b1b137c420858c832b066c6ac81949cef09bc1414e7389621762729c4dd0a9e1412460ce531181399e1fc914c9ccb19bc8c34e41883a484a6f6c5772275113e018844f11b5374e37286ef0c8d3716377861c9b8710d43104dbd9da6183476f4d5f8b3a1662674c1bf03f53296193888098eb19b430c4c0b89f2164a5f6d2571d291d2e81b8db48e8b1d143a586c6968703d40ee8140967b440c4274b37889e108a59ace670c1d2cce0a48ace9663440c4084b2f891e413c211447988f24402595c0d7084611ac8684b2981ba46e2582c46b10fd2bc610392bc9593195c5104ac7994a157c4f74abb8ab215745094a8f955604545334a7f8ab2157450b4a6f82a2009c1384a5d995e195465a4a4395be194c5744a358aba27f250dc4d50d8d095e01f8256941328249818a1a86a71c841a9497ba552374a4b4c36525951e4633b87911d11259e07f802c92c31be41a5834f03d64c3c7fe815292bf37148c4495d809602724adc2470cde186a4acc0eb04150ffe2d383ff0a31254e38d876092a313cc98d49498aee10124a3c0db0d6221220fec5cd03f924f645691ca926b1964568493389d61c8c0a6854492631be439e8e9a925f16b4757492d8b3a06d2494c04324f1248e0298518923319e433149118cda1882486c0fd02021652485c2df22bd24261bf8a3491f733a45148551196d23de16a826091eb1b8c98248e18c521eda440c62905aa220246ec49d22b1236e068807091b30d74137827c91af1dac93a8760919f169c29048c391863e9480086332025230e4618f9f0c4a3e9a461c6290c4e400a460cee71e2e06fc78e46a385ca1a8a45fc381147522f607c8140915b474c17648938a521582448c4a124e121f657e83811645218e04180811de1) (ReplayFast.packedGroup 6 0x17342e18e97096a119c6f086a90d0e1f7406480c70c461a943a885c10b0e162477191bb20f200dc76f45c38f6e3b9424781a51d9a079c7678081039601d476a805f03c63b4407081eb1dba0b5434387dd22ce458c77480c9018e378435487c11dce14942e1840f1c461d4431186a51dd9069691e81a48f8310d47758b131dbd06963db8ee5034a3b44070848f00ea3b5402f81cb0f823b740f48ecf01021f2c6ec807511ee3b523e5c07511ba3b523e0c7b71dca0694768848f01c201d476a82d511ba098a0d2c7b71dca123c03a8ed5002207840f28e971d9e3ba476e80dd0a6206923dbced91dd61f0474b829d1da201d476a81cb0592037c2168ee10c523e8c3db47c19dd601d476a889f01b23b440f181e103ca3b347678edd064e1f043e58d0b1e660014440c79900e51f0603a8ed50f82227c06c8ed103c63b3477481e51dba22044448ee091030c9c31485311102005460d489f8f8201d476a81cb113e3b8431487b705aa3b7449e908d1bcf43548e6493d83ca07ac76881631d990ca603a8ed51dd247343c987831b16391476e81eb03d23b3476785271c1a0ca244fc0751daa1f0421584251dbe00dc47b87c38fc601d476a805f0396447c0408ecf03ce07a43e142d785ae3a223e0c0a71dd2126c77087c10f264734444c42b0fc51f0e4e98edc8f83444c05a80751daa1f0431187f5015a3b5c10680c705411f066c587c31dba1f0477447c383ca07ac0f48ed11d9a38347748853092e148c4018ee28f83029c05a80751daa072c06484971dc60f2c401842b13a6079c7244075839601d43e08ed1053a078c0f081e51d2e38a47678ee91dba020476d82731db23b4c06d82cb006a40a43e147c18f8235d23e1cee508563b8424d91ba8f8301d40b18ecd1db60ce41398ed3006a079c76780811db207ac76e82cb1dd21f0c77680d90396222489f8ed70f561eb43118de71dc101d676c80750f0b037c06d85b99da20a7474b4075818e3b6c13b82731d2e3b4c03a879b22561e1476e87c11d9a078c768913f0b723b5c151903a8f833b6c13b87851dba0b2c74b80750f3644ac774889f04e63b4c82e8d8b0f8224f47768ed103c238341769107054a3b843d68ed68f0b41746c5889f039607ac0f4908d1d9a383477087c102823bb43c28796a11b072c0f581e91d9a383487e8ee8a0bb1e4c03a8d749ee70b348bb407580ea3b6244fcf351da6227c76c47cb83c6078476687cb1d9d227e0c78e97006a0c8406d806f0f26362c5378edb06723b3444f893d1ee63b3a537c1e503d607a47688a6f1d9940a624891ba9de3450476f42af9dce1f8c74b81cb053a3b440b28ecd1db6079c13b82791d9e3b5476c8ed30102017c16a80df055d392e3ee88208fc73b9c714816f03c63b423e1cf591dd6072c3e18ed505ae189c7258ecd1c52058c76881e103ca3b3c7068ee91dba0204193826110f61f8c06e8f331dca0c942158ee09c970b5c0e581e31da2036474447c380b6072c3e087c31d9a079c0f18ecf1da2020406c8827905a1fcc4134dbd893a124c7708d4b88563b923e0cd4b03ca3b443e081631aeb063c74b4d4b831e3a5c6a580811d9e078476881631279352e74b8edd05b2072c76d82731db23b4c77480db006a127c8dd4ca581b63b623e0c18f1dd2127c0f48ecf0102072c74b80d90f861f02537c8871d9d24f60638ed91d2e3b7416580d91e6a3b4c49e82a3054a40ec76b4827a2ee3b623e0d3150f823b823e1c2cd1db11f060408e4b237e149c01b8ee7084e3b7a169c069019a38541708ed71daa3b64041821305a6036c7a590a48f0b1f0432187848f83148c015865b0f0b48f4770465b89560e6a173c0b5014a0b141e082e70c4609c434f80271da600d4038879322061024291902903d60562173c0a51aea00d47ec42cf9dbe0ef432d429d8022063e13b8eda8023063c773801104bf10bc7704011831e3b9c77484351dbe1f0476a8eeb01d6018c31483bd0936102c411916321c220dc3fa8ed705be004476681e30346457c2548ee51dc63b6411ac0e30d620e52008ced51dd618a40c78ee7086a3b7c1de8ee90936102c41190e10fea3b5c4108f330f8200441938edb1dba09e40f28ed314de3b62008c25f00220c920c7c7c11daa3bac07580631a963b7c11a8ee5094a0b9c77083bd031e3b5c74582df1dba068c7748ecd093632920c7ced51dd60b9c77086290f8208d47728d4b1dbe03ac03182cf018e0b9476e818f0f0a1fd476687e7104a450429181570f020c8414e8ece8f0b0c9c3e687e7104a14a48a042e7846a10b477242cf9daa084c16784a505ce457a11acd4b0f823b5477588271dc21f0c11a8ed685cf068c0f281e11d9a3ba476e8ecf0a4e0c9c82e82e70c461d4435342359daa3bac76c80e30d623d5c10982cf1dbe3b4c6de8041054a0bc43c282348f831f046a5c4351dce3bac21984291dca209c77047c19dd63b547768d4b1eae1f026a5cef11dd51f067698dbd0f811f0e25580eb00c63a2c16f8edd019a068c16a81e11d9a3ba41938e0d1a961f0c87090f31f95352e6a59081885e3b9a537c2df01d6018c4858ee514de0332169c6290c4e3b841698eec84c7076c02e83272102459c0868d230022098a840c00b001a4302835c0830426429282ec26321d641aa827c6af234941160e781d120873b34816c3431db9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x122c25384a309563ba47718ee51dda077404285b90f6a04343f485271dce109c76f8eeb0d560e5209fc1af027e3ccc3cc81c11d2e3b6414b8e29084e0bce6b78ede852f1e148e641c1827e1f143f4829d085a10bc7688ee51dce070476c41459ada001412d413f835e3b3409f81dd1dd104fe1798edd035e3b343db80f30052051409f852304c60e6c74b86231c52109c2158edb1dbe3b9477580370b723a4476c82970d623b548dd8643066a1b044a242f3835e3b343db80f30052076c62f813f0a460e6c31182631d2e38a4213842b1dbe3b947758e91006e16e414b8ed91daa1ac432191bb0d8209bc4a242979a1a21ea131c29d085e098c76841f59e66000470841af8f6e03cc01481031d9e02040fa829705ea3bb417282df05c63b6476e8ed71daa1e141be805f05e606bc7708ee90ea63b8c837849721fd06be0fa82f51dda0b8c76a81af05be3b5c10987b711ba02b20d7c1f505ea3bb41718ed500be040c76782e51dba0b7c76b837d1db21e1414b80cb01021edc07980290fbe348c88781af22cd0bce0fa82f51dda0b8c76a82df1dae084c76c878505ca3b7406581031d9e041c08287b71ad2359c3118d451dc220ac17980ac85eb3b6417a8e9700b6040c7678785052e02043db8f5916de44ac3c283799ee63baa17ac1031d9e07d417a8ed505c23b7416d8ed706fa1e1442b82751da50bd63c2829702063b3c0408ee9093e0bd474b849d0f0a3a847e542f5852e0b5e16b8eea852f040c7a741f582063b3c7a6802100160a5c06684531da20cbc17a8eed1db21abc24980cf03ea3b7431d8ed502063b3c04083790f75114e17a8eed1eb2040c76781cd06f200840058297019a033c31d8ed50f6e009c49285c086f30bd4776863b093a3b5217ac02100160a5c06680cf0c763b5402f81031d9e041c3db8029004e3ba40ec87dd1dc6125c72387f305423b5c49286230d421aa417a8ed8852f18ec76a8453229e3b5c24581f51dba017c0818ecf01021edc1bc8ee1094e12ac7748ee31dda07642c48d7b0cba1ed43c98291052d0de631d8ed508a6453c76b848b00be040c76780810f6e03cc2e18eed09523ba477181d90d0e446c1bc906e8b87122c0818ecf0f6e18cc7a6892488a7114c6528e9688a70a7476880df1db10a5e245845307820efc7708edf0852109c74b85c3239907d60818ecf01e6009c0fa829722361fbc25487e31dd120ae0eb87b701e600a41be8925035f06bc24a858708ca3b8a3f7c1031d9e00a40838297223603cc0138ee90fba1f8e771906f06fa17023eec46508be16842ca4753a2ba196a14bc1f5052e040c76781d70c763b5402f80810f6e008400587990d0e122c0668ee90922126c8038ee0852f008400580cf0b7203342528ee483eb040c76781d70c763b540798021004e002c7768297019e16e40668ee5094612847708ee91dc61d4c2c487e30a4a3b9c0fa882b10be17061508ed683eb16e47728ee909423b8c2c480a722361f740d585c10b8e07d48ad8ed08fc73934725885c852f3bb431d8ed5052e12763138eea852f040c76781d70c763b5402f87b7004e0a8476b821306fa127414b865d1dc6249401480210016122c249845f09963b9224ec0810f6e03cc3f790e72236465c0d7849d0932161c770906d1dc518ee2d8863a8f9700d48dd463b820e04140138d691ace09c431d8ee10c8b18f432286f28c77041c082802704e2040c76787b7031e3a5c6528f4d1ace35a431d818f1d2e3bb424e86230102377a3e1c02101da112a3e0c1451e72108a3dbc2c5004e0a8476b82c71db119067cf8ed88c7718ec32045c39dce05bc76d85bf875a3b42194c1df1e3a0cdc76e42af83a6378212fc0f3036638320e0c5cf1dd212440d2c0af1dd502a606c807582de01ba008c083054a44da005c7b71dca3a443db8ee50b720044768800b1d2e01d476e81eb03d23b347678e0d1dd202a40d28ee703822fda0d2c00b1d2e069412f40a9834a3b840b2908080eb1edc77285b90652002c74b80a900223b440d28ee100ea3b5402f81cb05aa1a1c3ec8ee90b9a07fc21782ae84c7059477340a98f6e3b942dc81a51dc201d476a808101523b3c0f381e91d9a3b7477482630a4e4202005c0111da21edc77285b900ea3b542df80810002002c76781e703d23b3476e8163115e355a2dfc0111da21edc77285b9065201d476a81cb220a3ba416a8edd03d607a449e8ecd1d9e38348e687990382336a008c7b71dca16e419480751daa072c00881e103ca3a5c76791191db916e606e80e10b710ca631181a51dc21edc77280751daa032406383291d2e0a747688429085e3bac76f8ee70c4e173c77685c3034a3b843db8ee500ea3b5402f81cb0f82200c29187c30d0e20b43ee8833096a119c2a385870b7e3ba23e1c1a51dc20f2c03a8ed505aa3b740f4915c8f831edc77280751daa017c0e58e9b096a20cc47b882c86530ca403a8ed505aa096476e893d1bce29ba194c6230f823b9c3f1832900021f0a3e0c1a51dc201d476a81cb0192031c2138eeb1dbe0b5c01b8eed2376170e041808501023b5c7718ecf100635cc0f48e9f0d4d069603a8ed5034a3b340f58edd05aa1edc77281e31da203842e18e97091e21cc3198eed0f6e3b940d28ecd03c63b44070848f03ce3b3c04081cb00ea3b5402f81eb1dba0b5441688331dd2) (ReplayFast.packedGroup 6 0x208c895894705ee3b5c151907e84ef0b1c1784263865209860ee8ecc831f408476841838b9231247d040ab805a0f0c1e58edf072a3b8a02fced91eae060c776806300be3b94076800b0156128c0668ed3031e3bac35682c50f0a0a747688627041e02b45f88d23054a1fdc76b886105ba3b720c1c06300be3b94076800b0156128c0668785001e0b8c16f82e51daa3b5c76e8f571da609f44268857034e0c841938ecd03060542055c05f1dca03b414e8ed100c6002c77080ab04c23bb425280cd05c60b7c1728ed51dae3b743fa8d230fee44fc7e542619dc2017c7728eeb0d5a3d5c21982ce815703b47758063001618a43128ed51dda0b8c894405f831e3bac358829d1da2017c76680ab0ff61fa44348ee881570a74768800f10c23b7476d81831ae1017e16487851dd60a7476881cf00be3b8424788e080bf0984055829d1da2073c164805f1dd61ac43c28de11dd102ae14e8ed1039e0b2402f87851dd60214055800d1dc60f2c253842f1dce059405788371f5a348c2918b2d0159098614e8ed10b9a3ba2111c48f161d004677684a91dc63ba41e08085041a01842dc848b001e002c12a821b04463b4c76b82c7054a09840088b6f22ce393c35887f122c60a4c204840b0cbe1714297852b0a621efc766837b20590986065800b044e0a5212fced90d621e1425584a71dda3b8c12f821b04463b4c7128ed684bf129c7718ee909563bb43c2800f04e2089c1108d74844f07740ef90428443016c04282cd0916413c8dd8e35005e0f0c1104225844a41141908ed90f0a003c0058edb06720cec1988ecd1bea097c728422582c63022086c2731da61e6c895800f044a3b741138ecd06720a3408681d11da1089e3c982251dba09cc769879b2256362c05f8d691ace076c086832106760cc40a185230a523e12086c0cf017a04343d58e911dae0cbc89f8ed0844b09cc76980cf066a1eac0facfa51dad07060678070835f0b243c2800f00161e0c69191cd028a056c714832102a1050676681db13a504fe31184731de1043602d87ab0d3e3b5c769808305a200d488f4057884a3b7c74b805b00d2003c0058ed511ee015c771810d1dda3b641418d6f0f26444c0a08edd027e3b444858ed70f9a0c8419386811d9904fe3c2805b027d050600580691db21e14172915f1da204fe77481d31c8d043602b8ee300d23b5447b8e97084a3b7c25184af0016126408680cd019e0cbc14182d71da207440e781cd1dba3b3476783371e2d04367758ed50c4e126474b800b017a0b4c76e8ed905061e146b782d70f26076c8898ecd04c20c8478e40579daa109476f80571dda3b647758e970f0a35bc3cd912b1ee5015e034800b00ae132c8fc40579d2e109476f8ed91ade1e0c3c282e505be3b7476b80831dd2391474b80a7084a3b7c01b80710f321f643c99113016602d42158ee7001e002c6b3849f092e3bb477180571e6a3b54141810d05ca0b7c76e8ed713a61f34190868102a23b440ad8108821b002c034849f1dda029c2128edf006e01c43cc87d9016610ac773915f1da205bc084c5cb03fd015e1e58069084a128c13f805705c6190c01680cd0996196c113822509aa25448f986a4801f04247708fa31dd204fc0848ee101e606bc76683250f8a20940ee85310f6e3b642048785001e043209fc13f1daa06bc76681dd02123b8429887b706423b6476d878504ee09cc74b8ed3006a01c43ce82972376209431190d2827f3b640d78ecd03ba04247708531027e3a5c14e8ed10efe3baa09fc785035e3b340ee81091dc214c43db8027021618cc776813f010639ec76b413f835e3b343db81dd1db60424770853101e6380c0868163064e3cc4768410b9afa1db42084109835e3b3402e87b71ad2359c0e08141027e3b543218eed1dd60424767808103aa209c0e0813f1daa09b4010800b019e16e406684a31dc90426084810b0c8904fe09f81af1d9a0c9c0fa8edd1db6073c2df41f59db207d474b81410382188c3db87851a1a44120fac13f035e3b34131818f001607040a081af1d9a0a7476881cf03ea1f0c77285b90c4635a46b38edb04f23b647698eeb1d4227640408eed1d9e18fc31c908a83eb188c13682dd1db23b5476b878520d505060a08e97027e06bc76681f504c73b74193818f831e3b520fac1411d2e122c010800b00f603341728eed085a400a0a0c13f064206bc7668027028238a40b18dbd1db63b44776879705e905060a080a7239905060a08e911dc9050607980b3035e3b343c98d8b028210ac77385271dd1070601481c103ea3b942168e97084a3b7c01b842b035e38a41cd85231d9a03cc77481dd02823ccc44041f59dd216e4257802903820e6c27b8523035e3b3402e87b701e6077424881f51d2e0a7421782631da23bac77385430bce380c7d688690b961c54481865712d507d601481c10736148c0d78ecd0f6e03cc229814103ea380a229c13f064206bc7668e2902c6109c76d8ed11dbe00dc14b82f59daa0c9c79842978f6e1eac76b80832375070609f8321035e3b343db80f3004e032c24584a7094612ac1388ee91dc63b947768ed503ba02142dc81c11c063b3413182d71d2d07062518ee50b7206bc766805d09163ba40ee87b7094e3b8c042882d0f2604fc09e85271dce109c2178edf23723a5a09fc1af1d9a01743db80f3027e)) (q (ReplayFast.packedGroup 6 0x6ac3e9911b05221e9422680070119002e0708c6e800b03646b24003800a19040078321005e3b540088ecd00be3a5c00a8ed102c6001405a8003019e3b6407882c700163b5c77087ab05ce188c7718d6b1121003e0088ecd00be3a5c00a8ed102c6001400180cf001e3b641658edd239a390c3c9893f1d9d00be47b8004802b001476c82cb1dba0b1c76b82cd1dda0b2476a80b500223b340058ee1002a1e4c91e9012802b000c76c800505923b547d58fd8801700141658edd058e3b5c1668eed05923b547b087ac800b000c002800b1d220cba005c00500be000c0788ed11f463b8402b8fd900223b3402f8e9702c63b6400180cf239607d43cd912b1db2002c0028fa31dc2000c06787ad06f23bb2005c0050642002c76a8e9100223b34001805f1d2e0cbc76888511db1002e001805f1d2e3a4419782251da10016002805f1d2e0044766800b1db6058c2df400b800a00447668003019e017c74b8ed900161e643cd80150fb244ac76882ed039e0e2c1534015875a3b6a005c003019e017c7a040059db2000c067805f1d2e016c0088ecd1dba076c04191671a4620b43c980051daa0c9c0a24005800a00447668edd03b6017c74b805b0006033c041882d0f26002c76f8015005e00d4769821b000602f405c805f1d2e003c1388623005a3c4c1e18ee30ff23b8200ac0111d9a3b740ed805f1d2e016c00180cf010620b43c980aa8017017c74b80370006033c02f8e97001e002c0bf806f065e063a002cedd000a005476a40ab80be3a5c0e08002802b0054041c0811d9e003c00581b2802b0c840088ecd03b6000c067805f1d2e016c41691670f2644c4041801502fe3b7a041c0111d9a000c02f8e97001e002c1978ed1110e06cc767401580223b340ed805f1d2e000c06780b9001e35a46b38edb06620cec00687cb1da5003610d8dfc800b00447668edd03b6000c067805f1d2e437419080111d9a3b740ed8003019e017c74b8e2902c63b441978ed9002a3b7c2138ee1000a00040068cc91ad9005601b817f23761e4c006911304b5004600880151dc23ba429c8ee700be3a5c76c80831daa06bc3eb883701563b9424885c9034902ae00880151dc23ba429c8ee700be3a5c00180cf01de3b440b781d30211005676c80831daa0b24008852301561e4c881911311ba02b400a840c8157017c74b8003019e003c00580ab06a20542055ced901063b54008852306423ba4164805f1d2e000c24d80ab03a63b441978fa1028a001c69087e68157000c06780aa8107003c00580830b620542041ced90022000c06780bd0172017c74b800f1ad2359c0a680831dc214e429d853d1dce429c77482710f2e107c776802d1dd6127c01786ad03060cbc6db408382b6000c067805f1d2e2454008815b1db2148c00180cf00be3a5c00791031db60a340c3827301e2108c7738ed31dc6472c09f810c80230044770800f001605640a9815b0006033c02f8e97239a06543c94011801e002c0a98b19001e002c0ac8153028e056c1908003019e02fc02f8e971ad2359c008832f1da2066c76c8339066e0cf41998ed51dba4a6c16481d10c463d6a008c05f095e003c005815300063c5407840039e96020c76b80b300223b840348ed900063b54164805f1d2e1e1402d800b0282459c0428ee3094e033416f8eed0442188c686422180063b5424e8902810702cc76c80031daa0b2402f8e970f0a016c04191670283017c74b8ed900063b540a08ee50f0605fc76f80111dc2109c0d7417f806e3e820a0c0b300223b840348ed900063b54164805f1d2e1e1402d800b0946050406682df1dae020c11091670f0605fa110c14100223b8403484a3001603341728f531db9050677680111dc23b640018ed500be3a5c3c2842b035e3bac3fb8f7281673ba476c80031daa0b243c2805f1d2e02cc11081411dba004477080690016124424f84971dca3bb477182e516a508860088ee11dd212446a540b380223b84034805f1d2e3b640018ed5001e002c059815106423ba4248849f092e3b947768ee316a60b7c76b87cd22261e4c0bfcd6f084a3b7a059c0b300223b8402f8e971db2000c76a8785001e002c0ad814702b214e47738ee9035e1f5c76d817f02123b42008c22101660042110c0031daa237476c82c900be3a5c3c28872821706040a940ab91ba042a008ced900063b54164805f1d2e1e1400886231f4621ca008ced900063b5402f8e971dd618a448188791dd1001602d882d22ce46ec5f487931a4600148e6813d04b5000e00182e31dda3b640088ee50d5e124c16d8ed701060b8476e82c500ce1e1402f8e9704423b4c10d87e11dc23ba402f8e9700b6003c0ef9029105a00bc41980aa844300d4152888a8023000c16d8ed705c63bb476c878500be3a5c77586ad1e6a3b4c4a782770cba1fdc771878308e60bca001c0670016000c7728b531dc608840088ee08443000c77280670016112a008cee900063b940338eeb1db2017c74b800b019a12947768625059a1fe41318eda8007019c76c805f1d2e002c77580cd0442097c770868d1dda004425482711dd23b8c1908227181214c43e08423000620943ce8fa08443017c74b8eeb1db21e14007800b04f23b8432184a708423bb47748ee304de09a40ac8261044109e6311805f1d2e3b6435887850d1a3bb42548ee31226) (q (ReplayFast.packedGroup 6 0x1cf453343c9a04a0f22533c6f314c313ec27c802c943725dc3a691a2940f0d9c1d849eb89261abc25d49e98ed2315c2f4861f0bc927661c2838114cd274e1c48bd884b3057c12c49c58a9e4bda4e1c4a908bd270642e8d771a9d229e04088a69367149c3dd496b83d2356a4b3cbd50b6e2eea4afd2591a2d1986234866092a31be4622494da3a2253493d465d9ff63edc32e8ff8929f074c0ee8f44928f018c0228966928b06c46ea48bf870e22fa279c4f30a8525065af8b7116ea0dfc5b34117844a264c08b89ba927f0e141c58b1486770cec5448383149924f649e893f138a153c4e1493f8aa21574602493d93822fe42ab8bfc9267124c82746ada02e1ab47e149319a7a350c3298d30924b14a421145b1806603640b4806e882316c420844cd8ee6133248ac3db241e09da242c485233611fa24cc4e503421262489c577224614846d0891189e204aa1ffc3ff0dda36ba485c4b10d6d240e03e85750c9d0f0e275810d0ade214443183c30a3121064208eab155a04445db423f847e482a47bc0810b12125c95548e1846e091401647d183861f42110c22113d2045c4d948dd89d6375a46dc8db151e044c0888bb491b727d44ca8117137922f661b8657186907d60fa8a32899b133436348b589e6375438d8d5d0a8522be13d87ab0579227e16a82d11f1122568298592912310c421290e28dbb1b9436e86eb0de24482445cb9707020e2454348898dde1b9437586f1045231a473d8648837306e42cc4887871e461243dc87b11032e2c1c28a5890f70e241c08a7a90f31c1437f8c0690e733346894863823e049401647c1839a1f0230fc0ef0c3d156e383855a851b092c1464861859238021cac1cd072901e61b6807890bf0384747445988b2302a369c6670da51c4e2ce87128fa3075c3e846998afa1a6232fc6710cbd0bc63ba82f090bb123c616410b83c6042a404c5a725a50fc688583f088af167422b417982f2202242bc03111b521462b78932909b1c7c96a44e182c21382241c525090520ae2b58dba8ea31d4489c47e78e4e1f9a413c66b0585208e3b483589033167c6c947f98e36340a3fac07f10c511e639d86df0dce1a7432684ab0e7a41b435180a081d303a423c47f38e4641a22bcc309261d0a3e2bc828e8fe3006c4a047ef8df64c4a3f3c6ff1e351af63b386bc8fc70c1c92f43cd87860f3428f47e19d5a0a0a3e9c0e722011f2e07380968f87014484847c181a633a23dfc12b025e014c6c647bb83aa22f23dbc49708d2173485692dd10d51ed637191448d231a4436047ad8b4a19b426383f708fd170e2f986550a9e170a3d2c3db0ab2257a3cdd1a70e5d1e5e3c582948f1f1dac6c382948f0b1dd43338a1a8a6f4cec29b82908eff1a3c70f45c38b8641da3b6c4d50ea7110c5a784408d3304941fd851c8d1b0bfc72d468787d61462340ce330e55197e1fb918c8c8709bc8f54641883a1c7c275853e8c77044c71646398b46363a319c6f7219d187e25280108b8b155c97245c3a3ae183a2e0cbcd094a47ea2dfc66f23ed16e67da8f0705523f022d8c5b11a721a1469f45b18cf219fc69a44119a7a350c33b8d4084b301fc02d80d121b1050e068803100de1e4c6c5910300fe016c0ee849b220e14c488f801302860964208455b8bf21a1431b41d183a6074445a4537894a4b2c6cf80ef002114be64c855d140d14b62d385188a573de47a381631d6d127e13d849d85c209c224cc4470b221982127c3a5049d121e1c08b24840b08141dc4453a4ca48cc44a444b891e12da210c03d07c22064046417380ba016c0b9440d97ca0e04636440189ba1c0c716439582d214b21bdc2270c0e421400e812a86f349d474f43598e321a643ae435187ee244219ecaf31d1a053c71c433b87160e1459241b98b2606e219cc01d004e04b219aca61066a044c08b89b8866b27bc0888bb08663039c04d432f86ce0c5a195c49b0b9614942048b3d0ac1029e40e87950812029c037432981ee0caa193c4971c410c96133909c85eb04048f142f386c609ac1d0930885e319ac49842e7809648420dac0fd03c206d216fc0e705b7012c04b42d7870a31aa169c38917a90b3e27d84f9207d0a9e6668d1e854b1964818429d807a034c0df8e1b03550a5e6ca861c852b12c43594293a65e49546ca8e8724f90a463ba866b0d8d0a366e290ae84f3397c30e427787b6183a139c4012221098e18083591b5909867e88fb306fa3dc212fc66b12ed096e1218f64849f0d541d942278052007c0954225844a044c08a8a64844b2aa40888bb28443088454f811117590886089811514b5069665481a50aba157c646421b95762b1a0facae902222f920e0c7470765069665481a519b106be2639058834b32a42ad8c96833716ac6784195998e16bc67b418f99f24a8c68841878eee0eca0c1c1e112b1051e0a38a1913ea15345024159a64e0564788816d1d5105660b381611d45051e0a392ad13d5051e2ac9178828b1b8c378834c8283488c2fc9252827f01fc16382a9226d0036033800c821b15bc6d8410987ea233a078c66f0c3d02d63ba8da881671ee408d40ab871e0bfc09e85570f1d020e2a791fc80bf0f5c29b4057849e04a418e40358e921d1c23f8d37090d00be337824721c9005624881df105900461728e3e801f3cf40df8eee800f124406b846b0b12) (ReplayFast.packedGroup 6 0x155c4fb414d86ba14dc46c8e77008e0d741378721258201f458c814d04a50bce222881884030d3c3f88eb8829b009c183931880f30d740a6857500fa0bcc03c864f0402033420c91de980b0fac0164bf9a5822c620a5c14b0cb219545fc8c0707123012603c14b0caa19645fc8adc980b4bcc12d838b16c92fe6960826f02961964390835d1632222a50bcbf919ae155c50b4bf98abe154c5014bb586c615c403e82070c9d2d761e7843e93a70484016414b8296274c62c414b8cae2ed4568838917ae096c5ae406786ba081c2c0807d0332052c03384d30bd9019e1d0806697b70e245ed4bb586ba1c8413792c116322dd65ba8bb497230e145c84bb98aae153c4f64bb594be2a061c08a8096bb0e2c5ae4bad870a31525bac38507122e4258cc3010732298407d834e8af315e498c4a6784de4a02522ca8107062912530c75f1ec927a620e885093a70e1456a49c193a62b524b9cac507122f3a4b8c74d0a31233627a88cc92df08241dc496383e639ca4abc36d124118ee2ae863a92ab25a4973894383ca225e44b820a92770f5c46ec56911b9019e1038066927309b41d5493786ca39fa490c7771cdd247e2d290568b23068427285911cad21160d08844922f185c15e490789d6233247fc50f0242234c37948f98d5e3fd2012cfdb1e0a3fc47f38f55004a3f5a476c8ed11f211ac2348efc91f33f4c2378efe91db3c047ef846d1fa923a61638f88837706ec62b47f983ee432a1bcc7f906f1069610480cc801300240d248e780124642470c00914cd235e0048a608a3b002428e43c380120f0a3e1c0090f85235600488e090c70024431423f801208fa30fc0090c3d14de0048536852f002414b42cf80120b3a17ac00905e9234e0049124919b002496b433d80120cf21bcc00906f123260048dfc8023002400848c580124c42438c0091b29219e00488d690cb002493a486180124ca2384c0090e110a4e00482928fdb002477b47a780124c323d2c009205d132e00484ca8ebf002496146d180123a1a366c0091d1518be0048e148c2f00246bc40cd80120332269c00909a500b6004802c8c2b002481243678e06153c6c143238ce2419a05cc659017109de367827685bb228c186889c84ff0f6c3d286c90d9639b43074217a48a462209cc55d017103161508e7b05ba1d7a061c6751079030622383db11da372a05cd2452381026600489e91bf501a600492e280cf0db41d8406587de14b2031c2df025604bc0808804807700ec156821101161e9c43840598fda2182012c5311381008e07d815280433f940a94009a03e002200cc3bd07c1005e1b38777040e0ed2004c32300ce018c1418c0506ba2fe400b80090a962dd400c87770bbe15c449c872d11422004010891f12ae234c49b82fb22d2396a010c57112722fe45ba854b0e5a228c41f904d1ca623e200ccb750a960d742578217027201648b2852300d2019400c85d90a92136c8268e2f11d100664328867107e229439686cb0e0a245c466924b126d00260048e2700b100260348063087e019c13f835d018202e4032802500420064263800902622eb420280990dee185c01185dd1c4e235475288c5125a2302011c777181d00264b9806900c610fc1eb806704fe08bc010801900461be41fc85a306b60024062812b1b8e389c89d8939177225bc0619171118625544b1844712e1005e5fc80168a071dd46e44017980a01a4031801720160d7448b8705180e228c41f90c306da152c5ba88c9123e185409c85850a060f5c21e450380d2019428184db0a9118565ba8571123e248458c88e6802f301430a806700c64d1400b806700c6430c5ba89370506019c031836d119a045413f8291045e091c4a186cd1275005e805835d0c5d002600490671afe389c00b4615980a0e2403380630c2a09fc12386d08c2b1c1460388a310de01a403188ff176a241c32c843d00ce018c1eb93470c292dd62be8b74980f01a403192410e5930165fc90da976b01a40318023087a2ed4148835a97f3019c031836505052fc63a483b891db19d48ec48e991d207cc47640c5818a0094338845e863b2fc418e4b6f8aba044c48a46d98df2168c36c48d596de23542a788d297ef16a43a74bf18de244ea5f4c59f1b812f1624784088d03195c340497380d2018c97546818e0219dc340496f92e638f44b74bbb87ae36325dcc6ed0dc601a4033864c976b019c031827e975b01a40338063088209fc263824725f92e5e0e981fa96eb15ac2bb805896df15742ab8956871f0e3c4bd4b5f89ba43a25a9c5a30bc92c1e33b86b295f348749188af8832f15f40cb49398e061c1449c4a6d8e061c14583838b14d90f261b68204832f049c1b383c900c601940cb43c99bb61bc41b38b5307911a6616e86dc87931a6438483eb07912d4e1818dda967f0fe42bd90870e8e1d246e846618cc21aca596c6e10dc615ec6d24b198226394a58ad2c9168e153c59f4b1388d615fa002cd491d8a403c8008f7f000a3d72587c6ab0d623f1a224cd611bfe169422449679772259c5e245e98eee17a2563d1d907552aee03f80851de521e63818878953f15dc2d18520834b409428f4147834a051a40fcd151a6234b4694881f19fd2a3e20b8dd2900f1404195451d90c614721cfc1d7073e0df4403910f03590f96280803f07c929be63482c094cf)))) (q (q (ReplayFast.packedGroup 6 0xb022ccc5991b8d187633889508a77300c61144f392d6315a201c6f9120d04362b784eb0b4e0194431810c87e734042d58ce287a30e3438c8e5486a74bfc1d5431b86360e0c1c28381146d0c6e1498aef071228ea149c38b070e294a126ce5510c20ee203cc6ed112a37ea006c7ff0019017e07f812c801b00344f7805f049a0fe4256827900f20d4c30e829284770fe411d4293801a017c1fc827913de0934256831a84f3092c13c424d80be27bc00682930cae09341fc84ad06a6186a126c30b04990a4e4f7830b00be00341fc84ad10f908ee2bb91230bfe13bc278823a849b017c00680798e4613ac1fc856b1056399c3a683f308064b4202fc24d00f227bc00683d10cae017c17583531761017e00682eb07a2195c1268079001a0a4c5df8be100be2bea1e8c24d13de00341e882eb17650f4600682eb001a27bc03c824d17ce2f0418d805f80be12b2149c07913de0d4c006424d87a2093432b8079001a0a4c279865707122a92279c15b06861f9c39688a3107e0e1c8648e5907ae2d24256c66f23190a4e14983d1849a01e41c0865713de00341a989d10c36091c4f64353a4d61c8413790b509561a8c23c90b7095a0d4a126c9ef001a09341e884f30aba0e1c1c083890c422b72279c9ef07a21a74126830b00f2330c65d91b1192a155c7f4838d02b60d7409782251e4d0f46126829382b601e44f7800d0dee1c842fe826f24d642d423c92ff095600843518642849b27bc006830b10fa091c1c089ed13a901e64f7800d1c821a7403c824d09e61eb432b87ed112215742b8829305d614ec5318be1174a2f2433c844707a122460068e4109e61eb432b82eb17611fb617589b88f5b00344f784f3049a01e4720869d05d6298c5d98be7137646ac2ae8571052614ec51a83d1a02247e423183d11d1913ce126800d00f23904279865707020e244e88571052614ec55f8ae10dfe478461a44f380f227bc1c4899309e6157455444f393de003403c824d07123904185838709e6264c1c088bd0c431c0439688a3107e0454864831107ae08bc310866f164513ce37b8a2b16ca1cf42ce866f1afd0a4e391866d0f5a0a4c0a784f28a7735548fc922a849b00344f78e41049a092c123853b0636187632b8afa8a7700341268247049627bc720887d0cae186a126c9ef001a01e4720869d049a14ec32b861d1eca0d445318bd1174a2f8433c84b115f619bc3108293029e224409783351e6d18760068e410a76195c03c821b0702186c337862107ae274461a90c9103622ac8498c648c370e1c926453b9eca27bc44543fd90fa0c6e57e838b14c9093600683511c821bdc4ad861d07fa0fb47b287ed049a195c18d838717a2298c5d28bc924da2f8218dc31b16ae2da45a8926d16c5093600686f70c361d04391861d07fa0fb43d286f326161b4413383510fda118c7b289ef12b601e4720869d049a14ec51588c310fa28d253fca7f194e157c4f94a35974e298c2238bca90fb0e1c43e4a2b97ba32d469d8d0523ca289a126c00d0c3a1bdc30d874126161b44133872307fa0fb43d28b6a8477093411d802c8f5b0fdc26387ad20da10e2188c72d114620fc3fe91c506210d4e2fe87210dee42d4324841b06a525c60808cfa8bff187431086ed12e109e630e82790bfe1804426423f8cde08fa1a9c72125fe1a8c010835289af422426c44c589ae131463349ef917600324f6c07d06c60a1245dc35d1173140c60392ca8537460c14d46198da221c430c478d87f215f41f9475794123faa3a2d1f51541100e07d812b00a2100a30fd2190581133e39184eb17550fce1f986190dda180428e44038c42186c2018870897f133c25f80cc899b421407f43a5977228d464743679d0a24a42214343868632442ab89ee868715742a789fe840b19a42664193a10a4c2a0a6ca110ab227b20a5c59d0e9d00360a58775029a00340c9838d074a0e841d1835d0a6e2bc46cf8209019a131436386c10e9a19d425484ab0bca35342cb854b040a0e640878b190602053475c8dbf0fce0d0c62e8757117222ec41f836718660e1455143679cba0d9c66243438fce19541a18ae1070a31921a1c757117222ec41f8343186a0e0c5a043439cba0d9c66342058eea17942a5838d1632418457c86551fd22f8465c8a2b0f1a33aa006c14b029a302c006819306ba0e841d28d9f20ca1a9a0c9d2cd02950036605814b0eea0d7c0068197188a0e841d1853703260814255857d211d064e35c84a50c3e03340768ec905060d0c1338193024a094a006c35f181605340a58c4507420e8c60382050956490c03e90a90e8a0a0c21e8285067e0d140cf800c988b052c1af92ca9817052c6058c070d81257e4af8cf498371b141a44c0b86ba302a607c20b076d302e35f814a9813146c218851e8d7f1dd40e086be840b1dd410280cc8b3313b42cf81b901fa166219bc337069d2d8630a86f281132b645b080891901286e06682091435301e1d183a112452eae37c86f30e86146a58cc7730c7127de37c873d09da1bca4e9c3fb08860114290492389861354066433786020cdc0a980fb0631213609489d28c7b1bb431e85488c0b248c28d414d8e42052c137814d109a0d7458c853704fa39dc02382530c0a299a4d8c6ff0b5a41f20a6c14d029526be4d889af0aae2eaa4d8c54f0aba26c2297c52f0a9e) (q (ReplayFast.packedGroup 6 0x1ab428f81290a321c64116861b08b21e9a356c3650de213c42778068845b1c6472a83a9074e132c116861b0de21bbc1819111109a105c1ea8647087a01ec1bb461b86ca1bec6428319049223fa116c80513a61bb437884f109de00b43af822c84d30fec1f5884d0c2a37b2116c269045a40f432442798a321484277884c8113022413c861a8d1b091c14242d5961e1ab213cc279065e0a32044c0890d1a1cb434682d50112003430d877d09cd1f7e2b892268d1b1964044868d0c360b5400685fb0efb090c3bb81eb06ca0ecc1dc820311850b5616a877d01120034539838517e51df616a800d0cb229c41c28bee8e5b1e141c2877d0caa316216ac2d50e5a186c04487fd09cd1cb630d82d50cb216be3fe85fa85ab0b5439685af0caa022456e877d870a31822d7c0890e5a0b542d78c588e5b0b54044868d98aa16be1c2878485ab0b5430d432da5fe498216ac08905aa16bc19684e789ce2a1c1c18a4a89cf0e141c58b22865b0b542d78659029a139c1968a448b5f0d94121893707a330f403b8284865b19640448727070a0e2c61989cf163a044c0f982071b2e39cc61342d581120b5419685af040e0f4432c85fb948a0e141c58b1c840f19c410345af81120b5419685af07a317ec38280890e5a228481588010efa264c55a8a87110e1a341e88aea8efb1c1439688ab0f8e0e141c589d518822c8c09e81f3254a24da2fdcacb070a31422d7c08905aa0cb4393865909ce16bc5488385184d16be32c82d50e0a12c41b2872d20fa22ac4148e730bf616ac2d7877d157a2b640d4871912a239523bec1f3070a273a2fdc9fd03e62ac2273cac5070a313a196ca170cb2083a16ac41d0e3e15ac167d287059d083e96c885a815b200409e8e5b065a083c16a80ad0fbe1df42fd84e70da9259672a83a924c10b3e1368365190a0c6412482ce8e131c240138068865f092c19c832e8da334bc32a8d3a83d71da40f543398dde0c0c18286d1252509e61fc8278851b1bd4857828d06720c1436841eb86ca07aa49ac407087122fe0aa873309e244ea2ccccdf0caa339a126c5771b1a373c27687130b320fac22f420786ca1bec1218ddd11120afa0f5c7191046093200bc369040e005c0bacc2503d605d2091c24902451ff61b482431cf91e163fe865712691a5e4e28c950aba280a30dc6970cb2195c006861b0f0a2f5c57d865f12c91e1630d8785143600bc45f4a1b870a0e2c3c2861b005e2bba4f7c1f31b2e39ca30dc6970cb2195c1c48a1b13de186c32f8ad094370e2434b86590cae00344f7861b12ca2b424f7c389070e0e044f7802f147527be34b86590d7925961238e650b7e256e6b08e368ffb2b7432a8ad48fdb003460c865518391eb63d68bbd0aae26da3d6c7ad07122ac23d6c557071226323c3cbc10aae26ea3c2c6970cb22dd23accb9114bd1afe2528ac68d7b0e2454046978112222a04cc5770e32026234ac7030e0a2ffa348c3f909591a1e0bc854089ab15ac6dc40b587f24a0a044c0890522022426484d5267619ac05a82371cf5192e32591810c921094978461f8c2a1864095802d07d6002230cc57d0a3615f434388628b5339747298cce8a8747b44af44c3979e15645d743ed8e0a1c0460b43798882110c20b8404846f007411b9338816b19ac30f8754811302d404482510d2e3c643c286e110cd094626186950d81090632a89fc816b1a5c3338977016905c62a184270a9102d634b878501121d9c33386bd001a1a441bc85e510ca1c9c3f68147016a140c257872d115620a45c78fe1076d02d63b386670d7a25943c288650e7602d44ad85a910ce1b847d7927304a209041f6861908be05c234bc0890d7e13444bb86c10e9a1a5c34a87588ee71c145c047599436080c8d145e58e021eb20cac1950b5a334a102d1f908e610fa044c7590ee613446e4875909a22c643ac84d1001a1e1c3488759040a1794387809b0fda022432a8ae107122f82044c12f0112414400147ed8d2200344f745e58bca1d64268800d0f0f4b9c4b486c104063d0a2f2c7590ee613443c3854b12ee1d342f247878eb2134458c86910eb2134400689ef12ee1d340068af90caa0cd484988a30ffa20fc6d985710fda1e1c5d88e53177d1e1e1c4878723cd1fb63f68b0c8e1f46bc95846bf8d22003438786be946b28d45238385163d28d61c58383150528ae65c85591a350536651814c93df01f41b682e28eb31a4400687590e1f4b9c1b2896903ca1c3c17147598eea1a444f787850eb2372425286a7262e031c965836d12b527be34886bf95f2195430d42e3850a0a0c34f82e305c21afa4e8c38b164d256e3ba8c0e92a325ac0f48939826a0c6235ac3fb07d61e9a349cb011be50dae38f841d06d50b3e17a853e84db1bc429f41b18eea4b2c1dc81e507561a4c13686b525dd05c616781b10b35003e0078170920f01440164691863600348118690912f15745504691a5ce0d944b481e50d2225a497381e5120e225a348c77500fa0f24141826d12461a440664907a5ce25a40f284d125de0eaa461c93904f921f643e88bf946e0a4e1c1829290fb21f445ec389117d22561c4921e91230db473e487d87160e145774861870e25f2415c9230d810d9e3bd83668fdb0e1c91a47ad8e061c1460040798b3a01e2321c61f057d01e637080788c37186c57d462181ce) (ReplayFast.packedGroup 6 0x6c61b286fb1eca0c7c18b86eb0dca1bbc1818a3f128e09c44b4827d093a06c43478a8e84e30d9418b86e51eca28fc03d82711416219a153cccd054e21cc2d58cf28d331d1c34c427186ca0c5c372831f0dde0c0c7b28a3f00ee1bc4505895d187a1d2435a8519085e09f45e68270918b23142238b5525b633fa462ccbd1a6a23146944a4781120cea522c33b14831e145d684e6947f0d94142497192e22dc251dc48111da28ec2088c87167231fc41e8c889477155c2af8c729473139c0559149146908ce5168232946f0ce427385fb01560cec05c8a2d25c22cea516c4e70bf602ac6688a348b5b16b43ad4a258dd60c6418b873f048645ac1f889689437005c19d4a1794260cea285c50b25d105ee0bd85489427307c4f841439f523b1c7848f5f200a050c80c417b82f614fa505d06507720ec43b5893e84e312743148270800f3a9c7638e9d1d623a6476280f7000d1f467e28f751f723fdc79d87d11e1523368d488cd005927f67b283aa93e302ac95785fa93d721941db484d8506272c3f0849d0eee18a22dbca330b6e1d6a19bc26f066d21164d38b5516222c945ac8b4b108a293234cc1c107720b7c34c82bc8c5327541d844619b1a146429684610e9241941dc46278f4e21320b3cf9702ce3d1a312c6250c4e18a47ee46259f2218947ce48b1a09222c2499c45b0b350ed65168933144905d60ba83b493c327c450f8a0b253227824efc3651fd9275605e80c70415142e451883f0a160ce219bc3010e420d2c1d183010e420cda4e3c9d70706269a1a9c2e506a526764e383831339273e01980310005272e141849d076507fe06c81fe9337127c1d9496f87e20eca4aec3b912860eca2dbccef1a1e16dc6a143ef8eee25ba034c5a70d5a14b428d83ef0242170403442d585aa40747e286af2029066e33c867719d5063e0cd818e909b213418c4847992e04f45fe47c98e3a315a089c5db1b55003e73a8113108e3c443e4895d001d262e3389114930f0e14631498195ae0e1462d4971870631b24b2cae9070a31b20c7ccd71a3a16dc0c7419ba546066c0c7493f8196339249cc6770b71151618b831900a2416a136c41d0e3e09b42a28317063213dc7574933943e1d9451849159fba3e743148ff48dc3104437048d395ca0e2c5b642d785ae2b9a462c6530be62452187cdf911a6231213bc277061d1ade25882951ce6455435b85d1059a074c876490f9ab624e247fc56f09d614b247dc73d0e3213cc37948a5900610ea307c5f50c1e49a436a476d817e1db218eca9f04d208f418e48898ed2131c5a94885930a153c4c3485b9316154c4c348098f4e0c5a3feca130962277a3f9c28b258d0dc633c92e1233249bc1b886b28e8b0b2c2eb4117822e08944f946e18d3a3fba365c6e504da10543d3463da40e2e8a30dc9230d8d17de4c68389136d170637885c08b8b1b8431e427f8ab209fa2d7c0e313d502b607080ac89e71b9427944598a2225c220fc1e9036d0f462d084588687020455d432989de2022168c05b1c0904fe01487f281ab035409f41418d0a0502167c3011d7108661668932840305b4194400b83a6002a003c1d9000d07f61a188fa815b074c0fe404185a2086200bc08906ca01040cb80170e420c04137825b05d63d9484b909d0bee0d2c1a7822f021e05dc19c80ab0bf60e346cf8e6109ce21d440d8e5318861bfc4bd40178082048c3848201015a152c02081970ffa01f400b822d962a0e2c103c7450ab2154c54e40ad8082048c38480ad0403107c27a871f0aea14fa056c0410ffa0cbc1b2808914da16bc05592af045e39f2020c61b0082152c16780410a96081c1b282ab015901061038365045a216c0208721060209bc1008f648083081c116885b0bf60ce405583650112010438f841d07a208bc73092af10ea1b2c37f870510361714282810f06321bc4182896487a30d941e8831e90b70d942fe824b25261bd40298c3c867324fc53c8383147d0106116820701560d9437d80890e4e29b415580ad0b0a07ac14685fb255e08bc18b82f911120102116c61b040e0d9411683390bf508b6103836b14da02ac044885b0c121ab41b2836b040e02ac0448317063e1b9437783030d6a21343998417015a191c1ea85130cea11149768885114a1ca443c868f0459171653a838517e90aae399932d02a902b6056838b0706260453585c514f502b6056838513362c5c2e28b02815b28e452085c512f9010643c820701560d94311808900824aba055c8ff07160e0c5424041811201041558fb28083022443c87291146220c45088ff17da17d46c08041113a02ac5818385147102ae0558385121e266c0568b16815728ec520897d0156293a47fcb21070a2922103c3651bba090c37d820711fd13762fa84dd267e4a9a4e4c9c90a9e15744e549c99392155c61745bb9302155c53d436986d2377473f82430b7631a434c827b03120ec24e2c1471fd913ce37884f30d0524de5f1862b115113a638c873b09d123fe14288891ac23a0219cc3391b21230e1b490230361221e134912290b708bc95744e991a62d82056c4e901591df6426875f063d1706181884d04e61e9a283c71f0b82141a396c4a5179918462f886ef257e1842167c41d0e3e0b3a384c3690f4e1c2230dc3650e4209bc5fc422d8e761dac11686731b5108b61fa85a70e76))) (q (ReplayFast.packedGroup 6 0x191c1a983b2813f0aac1b2804d0eee0ecc1d183a109a6027c2d28db306ca0aac026816306c2092c121822f0a9615c419b833b001a1f9c4f8409f86ca0aac19e82cf009a1ddc0b183b307420e8c26983ef019a0d841258243045e067c04f84390832106c19d832d05a9027e02681630556092c121867306ca1ddc1d98571066e1a741dc809f02250cf60268163060b08e40c942f591da0b86615838515310b5600687e709090aae02681630472064c125836505c21ddc1dc8249025a00a41f782ab086a101421990731b650aae026877706ca058c1d983b903ca0eac89983ef127e0044121823920ea064c125825d071a092409680fd005245ac11786fb0556421407f86fd0e4a15c46e68465067a0c141d9838d0902022416a83b50cba0f4c4f142d589ce0bd416a42ab809a0d940b1824305550b8602683650eee0ecc1dc81e507560b8414143d38bf625ec51689a8867b131c33988b0865b07f434b852f0eca0e92182c54912810bd62ae83388557097450d41938b4609a43568e6a82c7013437d8c850de21bac37286ef0606221c02f8077147d0486649869719a20e92034c5710d950136026839912aa0d940268319024225ac1cc89430362090c12487a70472058c24e8069071a0aac3728e710de2092c117895d0e9216540c9851b028e1d5c0ac8dff11823fb4044893112e20bd452641938b0a08cc0044163927e1bbc3728417179904861b2804d073201a415583190dca39c418281b104861bc411c8629053204841d882ef1aa2146c2ca81470eae05646ff8a470fa104861b2804d00d20c643728e710de2161435a82ef0a3d01a61b281b10486092c124804d07320c643d383050d961b9437786f100d239c420a832d011247ec524897080d31b9437786f11ce2152c20a822f065a47ec50b404d86ca01340348d9f25960e8c105807b1cee1c3a04ecc1b076101a60d88243009a01a41b282cf01fa04040c9809d071a0d840a38585066e092c117848913bd02761b081470b0a0d9419b82ef0d3a16547f6800d069d01a61b2816300d2058c6f1812106ca01340c98337036209241218239013a0cf437186df07e215041d190750a8a145c34e83d30b3e1d243a68de30362092c121822f06ca1bec23083b9116228ec2854545980a14622a0c12106ca29841f582ef0a310fc602681630362090c6f183d3009a064c09081630362090c124809d067a1bf46f18365066e092c2a0434f854e104480d433d86ca06c4189833d0746054c1a7827507e209b611c86fb14c223245ae4163824201340d8824b0486152c28a857b02c6151437e83d3045e09b22a2c365009a064c0d883130492090c19e83a30742054c1a7827514c200d41e58a4a82c715ec28785130a2a152c0908365009a064c19b81b10496090c0b186fd07a61506117833b090b139c1a6c729114621bc2fd8db5146909b64f8833a82c706c41218249013a0d940268193066e0c4c125822f0df60cf41c683a312a2054c2ca834f04ea0fc41a68163001a24c415384110b6e09b43a884850d3a1ac47e4434da0ca0ebc94d84d70879058e0b18a0900db3c347658f8100da3dda19ec3b10d8a0d320c9c04d03620c4c1b2833d059e151427b81930a962bca0c9c365009a0cf416784f703621c8c1898545069e0d3413a8243049639c41378193208e0fc43f783d30362092c12185fb0c222034454833b242e28d20c9c2cf0df60ee439f8192891300344b2894105ea24c21e9c00d06750cf602681b1049208e42b584eb067901364aa804c846710d4141404d83620c4c11c824b04921bec119804d025a12242a0872507a642144704035806a132c8b5848087a708cc02684890a82051c2c2836507a60d940a385850362092c1218a411fd915061b2877112b912260d88249009a04b41b2848912ba1d244864489809a08cc1b28e83028e161400b83d3854e3faa026c1b104720d9435681210efa0fac02685190e922572026c489024206c411c83650efa0fac35682330626090c124854b0af6144c39285410b5a0c4c37d82a70e4a2574422873f0de60f4c01a869d08220a7c0268fc91f760aa478745418912152c0d8824b048608bc2a045ad93ee0f4c2c945418112284a244c1b106ca090c7418a1a890b150c3ad888d14210bd617a837f130d0bd61c58ade84db0dfc2d642338362092411c83130496090c1b2895d0e9229b4096854505ea09b4486812d005225743b887490e8e282c426807b1bfe12141058541076210b42148beb091208ca242cdff018e1a941198485086647ba242c465090908ce26c823305aa139a2a4c4110b710bd61b2895d0362092c11c874914da0c4c2a2824904861bec17a8a0b12ba1d1c3a48771025a207c2a5873f0b8a01ec6ff8437085e10d410584890a920ec438f8beb148a23e22e2c84d05061714466481f818e36244a2881f0d3e1c7c610481f8a96043c1418437085e10d424490fb0d4a23e461484e7011223144b4881e91f3139c7f388f9146d29b61b281210efa0fac8a64a1d8cb2195c50e8cad182a33f22d6cd07145216b468c4a4b87d2132c21e41639d823df40b18f54949325a44c0498787162b5a4b4c6530cb2257e4c38ade90e722a4974833a87e721cc0ca865323da0fca0cac1951a1216ac67548738d1e194c4af468f832a346a285ca091f620ed2138c50b0675) (q (ReplayFast.packedGroup 6 0x924002875f0472064c3d3831900da1c6c08080fd0d06090c3f8929d001e26044b280350ca6257a01ac3ef013e13042d28db30a96032c34f80c9021e08bc08e80c1046600d2060c87510360ddc060924f0a0904767308db51a69030665b8cbd0cee0472007c04d06ca005c0f583ef013e130400385a51b66152c00280690ebe09243d383190496090c37d8239032601b437e822f011227c2003c04d002e0d940f583ef0226027c26080690496090c14f86fb049200143af823903261e9c18c806d0e361bf408080fd0d06043c94e87f1012a08bc39d819f0ce6118c6d580c10872196c0078121000e22141c289c8824328bc4ca8a05141a275c51189e50b22269a007c00f031a07f40908cc11272234a007c00f05e903063b585db0771001e0608a1d000d003e0608785143a1fb452e8599027a003a08ecaab1872327c42381a11e7d03061a680c1196a32545fd8caf186e32742f98def05fe4422060cccb256501b639d908500bd01a6002801706ca01340f5876b0e761bec18f8c850dca1bbc18189471335001e4f18162800b005c1b2804d07de044c0f5929d0e7600ac014801f032604b41468e7f063e0c6404a822f0de20be437286ef00d213cc72a886703760e9c1d490750d7e12742458413158e19d41bb83d507ae0fa43398dab000a10d4003808912e201b40fe865319c232c42a88a2280db02244c08f030ca62d9a003cfed127a06340fe870d00da001c46985f905aa493c2a88b3519c100163e480050881001e50689f51446001c517406d99261a5c41e83a4800f03044f2400587ae152c2ed8731000a022450689f51446184c51740058fea050c03689e1129e001c002899d139e0374223846b2376268c1448efa809b013400b817b02461c243b583c900fa0d9451f8243012a05d41f481970dca0c6404f80cb0239027e3b5809e832f395443383a707521afc22a848082eb01f40cb80170ed60cbc0918709147e090c015873b06ca1bec0ba88d703360324487893283371dac1e4809e82eb19cc5fb4113a5960944432404d86ca005c0268719036208e4089884c823b032422a82ce809b005c1b2876b036208e4124824b253a1cec37d8e55074e0ea4026811d005a189c3d3858502260c6402f8101210a05d426584410c8a0a0a0bac19f06f210fc49184a309ad058e5018a2713e6170c510411d809a005c1b28e5507520e9c3b5929d022604742c2816307d2132c21d83cb0826120430b83b882c70d940d882490052047409683190dde013400b929d0b0a08e40898e550496282c432816320461db20b1c76b0b0a213420b83790c8e129426b411d86ca005c0d8876b022639541d386ad07d6047418c832917d21bbc0b18a0b0eba0b8c3504163882e10f494883d4823b0fac014801706ca39541d483a70492092c12182390ed61cec37d831309d20f3c83182e3059e19cc3a78513087222c41dc404d802e06c412182390492092c94e86fb009a00b43d384f723e6286c842404d802e39541d4804c82271dac03d8a0b013f21941d9404d8052105427a9260802f01341b28921013e096c1b08017067502ae2088ff2802f02ac0268365013e425c08e8f65045e096c18082eb032e01f400b800d0226367c9658a250506062c1a2826c82271f9c273822d069902ae026809f06ca425c08e8f650602096c03e87230aea193c1319047075e25bc136409f813e090c089409f82c601340bd832f013e065c6f180ab0227058c02681230e1200ac08988d700fa00a41b2827b093a0b5a055c22f0676022460f89f109ce307c04485fb067228b405585590b162c6c1c78b0a82c70134091870900fa027c08983d10056235c014832f02f6065c1b2816303360de418c82050372166c3a48d5302e9044e026817b013e378c0cb832f022608bc1218a1b0676022460f89f105c209c41c684e70bf628b451a837f0b150b860448879045a27c2138c04d02461c2404f8365082a13d413883190dca14fa138c04d02461c2427a8415013e454c503419b882a180c2834113813e01340918709005605ec03e8365190a058c24f8c8506ca0c7c026811306d21a6416182df140d044e026807d02f6048c384809f190a058c37786e50de20d9418f810f1bc6065c1978113148a066c19d8a2d1629066e34e887304e2204c1a783d710f228e44f88729088a17ec19c8a3509ce02ac45188a107aa182c26e819b245d058e37786e5082e2a3c3968440813f01342c1832f013e090c2ba816285af281c1778d510b29027e026817b02461c24015807d06ca321404f893f0d462a3c24f409f809a0d9404f831e859f0fa401a42ab8da2195c32c8d2685170fcc0c7417b80fa0d9446182e2822710540bd409f8316281a026c365009a1ddc04f92431b3e4b2c268897704be140c12e81e5071a1b043a6867505ca27f4117811312a20aac16790611b66152c84b810f0202165414588d3130217d416a8ef505c10b565558c9f187231c424c8c968517003485882d718ba398443688751016206c94f85a9168a0a2c61d42ab809a0d9404f92cb1b3e079426886c105ca0c144fe411386ca027c9658d9f03ca01342688f430d81027e1b2804d0eee027c37a8e7f07320c7c18c823904921b9403481930f4e39c4089822f0eee0cec0448879065a27c20b1c22f0a960cec044887913e1044e37786e5082e) (ReplayFast.packedGroup 6 0x26ec5c1822b827a15dc45f8f6282e722ac3e388a1205622a43c588a31106001453185d31b020dc40f7817311a104e64ab813884271b3448b4139800a031400381390d7a41445d789b716fe297c2ae87050c76100426d87df177904e6109838107120be48b7813914ed084e0028a630bea0ab4109870514a22dec5b78b7884270d7c5c48217055508462fa8005172a081439590390cf24a3c45188a9054a220c3c589190d660dd410892b8840b26fc5db81391751048e1c48aa9132604e454b412197b22ecc5328ba7040a26ea062c12112ae1ddc00382130456093416a872b1146220c062838902462b4c5688a9125122af2091c38905aa1cac451886f1142168c2a5812306d30de4730412395b60bac49d9032818b084c11582d50e56228c44180070eee00141268a63018a2f5c5d19289178d0316115800514c6084c1a682d50e5622a43c588a3018a048a16acc1f1ac61792115c2130242255c0028365000e1dcc53182d50e5622a43c588a3110638ec115879106d215744d64365a2de157417c435f855a15745c442d5a44a2eba109c005069a222a090c263054600141a6800702420fb439488a910261e2c4e082d507020e245688a9115a62c1c33b821285ab1ca4454878b10262f5c5d18a5f14c62c1c33b8385042717e44a68681096618dc109845082430d341af800511160b54062cd630bca098c2d18957000a1ddc5318e3b07ae15dc8918a9f0dc613c4090812b057a007406242d58e5e2284451886f0b46001460f82d5071215dc1b292af06f30c34307436595ce0d9456d437787120e0418188ef22c223ac1b842d5983e1cbc454878b1146298c091ce3b0bea220c15582d502450d9e2bb860e86bf00140038b75069a001439788a3107e22a43c5888b06ce0d7a116c985045a260a1b3c389070245bc1168a7686bf0d7c819836706d3220c5ce879114c50d9e41f822d05550d9681983d70be61ca445488131c6219fc31a84af12690d7e5d8822b0f350d4e161895b057d0d3e33986d8849309c41fe826d15f202e43cd8249225a0e1c52a41a58eee06941db434d84be098a19ec36312050196277806486772cb459f43398b46244a19bc1d911ed0abe07082ae80c7012c031429d839a0a720a0c70702810cbe0f081a8849f093c599432da436476218fc8a90f2e0aaa18bc54f16bd0c16258872f228e22a4455878b10521adc14a91551ce619f433d81d30ff10c0e1c4838115150826437820885f30e248ba42f58cea17520b1c1630aa6157c50042eb9322155c55942e7925e48844d842e390de298c74a85f505a90b865f188a90cd60b5e3ba92050ba909fe1558b8904fe2e3a16ac88311160b3e33c866081070aac5f188a3107e1bfc5c48217010615744408bb5055b25fc1c289aa855729541c28b86851b3d943ac4277958a2b5493f8ad2845b0f6c7e6821684572e941ed8bb084431dec19882aa84372f6c56c420987b609da04dc77b264a026a091c79117c103c6275856f0a39032e53d8389171500be1108988800f00bc0038005063619bc11582be800f001c1fc8005095a0c6a003c007005e1c9c09180cb13da39040a340cb8246001c017872701961dac4f68953028d032e0918007005e0224078821b06ba1b4c53f869d1fea032c33f86770459048e078802f000a02241ae828d050a070490682ac81e300bc1af800500fa019e346831a800f001c2a58123000e152c01780f107460e84033866f057e0b0c8a184d3003a025c10485e680cf001401780070a9603c4033808921ae0d741b3812f1d660b3a078c02f01431ddc4bc4007805e1bdc078858104c619bc15f80071d6a08ac3bb83b70142080c2ed820922290b3e4cf8f2e851b0d7414281c11b8503c63bb802f04c619bc15f82c31ac21e84319835d051a0bbc078860122850ab61ae827d06ce41fc0978fb91f0e3c2c79d82ad133d0aae3bb85a30bd50a86275856f245108ae1d0822a834b080c0d2428d85861f4c1dc428987120e04535402f84c619bc16185bf005e256a138c2510aba09b644a923884c722f4002887c84b7092452a425184a20e24430425193320e2c4bf424f87160e2457b424b86e2298a124c38b0ae5090e1c48a9a84730afc16d80bd054108b62ae8a30800f1ddc003420596de1574364821683fb07f44e88a8a83fb0e0c1c28a4e83d7155442c41bb878e06c20c9c1930f1106e63338976804b39e401241b1843e34ca0cfc76b074e1a6a0cdcec30abe225a03cc4ed00f223ea0cbc5771111065642d855f0329015e02b8317047a189a0cac557155d064e0c9855f0aa626820c9c9a50aae2d1a0c6cacd1556153455b417b875206ca0bac08915a6085c54a416399aa155c50a414b898e41020a1c04f0585048e1fc85fe82430b7c17385ee823b16144e24113914a11fa087c6971981005e09480168197032c8d88cb28197330c8cf8cbe81830654347409f995632646d38ca080db150c62e4069946628a44848a22809b0aac49840358ca628ca00bc615110d003e3b78734800f1cf40a54005802e1dac127801706ca01343288365002e01341f7811303d64a7437d800500d208bc11c8243049609243af81930f4e0c64087806d0dfa1c6c04f84c1000e16946d9854b001e271c044834d13e6280c5138a211086394a007c04d06ca005c0f583ef0226001c37d80690496))))) (q (q (q (ReplayFast.packedGroup 6 0x39cc16681f303e207dc47290ca8173222c091838107121cbc53b80b91151048e3b9872911520aac05cc78b0f1d0266131866b06a500761b6807d1336007409d40838112001c04c80050436026400280070172020c31e40b9800e01e4002809912e6157c44885f681070264002800715f20a8c03c8e93115222843c5902b010602e44958bd9124e092a05cc38904ed020e74988a120560264002800715f201e404182f1017219ac3ba800505ce25ca05ccbc707122af204cc089017201e404c80051122048a09dc36d04f622bc3d58097057e1d1c1e441238246157c0a689be82470b4c56740999122026405c813d0a96020c03c83890c82065204cc149027a026405c812307122a5c54984530b924752091c12306da026403e827b04aa052409e80b90a96020c1c4813b0962114c56d85f50cf249b42c782f3157d04ee56e8ae30ab6050443b844710de2b0c5dd813a824702e40a4855f027a048c1c489828247026405c81490abe04f41c48993131e048c4c84149827a01e41c48148827b01e405c8083027a22440028172827b02e40418099027a157c002819b112226b20cdc0b90106026409e800502ea12c42298a630bea19e4936858f05e62f220bac005111504f6002807917422f4c09e889102e70dac4da413d800a298c5e881238cf217d45f19033114622a4441878b0cc1026605c80790132048c09e853706da46f42af814d8712265a09ec079017202640918005049e0e241c388910abe25f2091c00517aa157c44889be8133001404c80b9000a01e412788910abe094205cc08901720c0c05c8005024329a41c28b9a8173020c03c8e93115222843c5902b01720e241c38b330242048c54b88f311e20dc454a412387120e1c0918e93114240ac451886f0dfe04f4571814d0bea2fb4730828707ae0c3415e82bf0daa1d1c3a684db229a147c55a82df22d2461209ece93115620a4450902b11521e2c45188310dfe49fc23885b31ce6242c14a89050279053674988a311062b8c2fa8665088a111c40c8ac2827b074416690de82473a4c4558829114240ac454878b0dfe00141fe88df11c628f42d986b71ce6242c14a81f703a2498a090c77500f202e41c48b331d26228481588a90106098c33582e705e219ac99d82f5158102e674988a1205622a43c580050172048412d891b123a2e9c151824a824302e474988a90f16228c00282e281730014131809985c2298a041c89100f2001c04c800d027a020c05c814d07120e1c5998ad51522240447e8305241102e603c813d07122ccc393819b070e020c04c800d024602e439380790336003439788a1205622a43c580070dfe048454688f311e20dc40ba4083813204f40068082827b001403c809906ba0034003827f000a04bc8288f2e8133022404c872700f204f400280070712066c39788a90f1605cc10d8277152105ce3938079027a02641c4819b0e5e228481588a90f162ccc1c3812302e602e612180b9155905ce39380790336001409088f311e2092a090c727033649fc05c8aa6813301e409e8005000e2e540908099179e130c5ec89b71746297c82889ef175d026632c8a7f022e2ecc04c8ba6824300145ca8079027a001c090872b115620a40b98bcf098626dc5d1896314bd05ce0038005027a092415181210422298a09ec089027a020e03c83890e4e066c00280070e5e228c41f888302e6414457c8aa30a0a1d5490486cf050e020c33141738e4e01e41c4819b0e5e228c41f8005025e08b40b9824304122ab20b9c007000a0e241c38173104e3584335872f11521bfc0cf82d7154d067e39788a3107e1e6c10b83dd07b2045492588f30622138c1188ea71e4a036c168417382e609b209ec089000a2e540028079000e1cac4558829027a2f3c26189b714be2be40f985d9095e0a4209ec0050e5622a409e866b05ae298a041c675267501e64ab800700f2020c35e828c8107020c03c835d0eee067c1d983ef07720e841d18213098218e20cfc07902733d9418d408380f21ffc09c807906ba3d943bb83b3071a020c46c830311160e041c48365238e2a0a0b9d12d0f3504f610282710279020e0068083040904e603c8f6502720c6a09ecbe3114609b4922825a82730d743bb866b0eaa03161d983ef046e450a03cc08900f102661ed90a280f304e41478139000a03141a6800706d601e457c89c10d2a0a8c39588a911421e2c8158801027a0e244c68a71120223f45588ad305f6155c72d8371071a026410d413d800a1d6204cc823033e069203cc09907120e04062813906d61be409e807922c20a2453e85bb14f617d46cd413d8272031404c838906d6168c43c872b11462284437813d0a960da4175413d818a04e41b588790e56228481588a90f160d3404c813d070e0dda09ec3890b4614ec539872b05f6228c4508ae310de0d9a04cc34d018a04e416a85a3027a0a8c04c836b000a2df45318e3b0bea1cac450902b11521e2c45188830eee08ac0b98557049a26fc950926e82e70dac0028b7d14c638ec395877702e608844df422b97860b3c5cf422186d600145be8a631c761cac3bb8173170a08ac5e141738bea22a43c588a311060b3c0b9413d800a0944062813906d60acc2ab822102790ace57a838b14b104f600285771e1622fc7c382b31ec62bb409e8af485ab0dac00287871782) (ReplayFast.packedGroup 6 0xb24071800305460bb43fd87e9015e3cba001c35d1e463ca40718f1f07420c846ff800304fa026c6c2820d1e4201640d385b481430d740c38022813b4d14034c04d004604bc137826b04ce0d743ff85c706c201a403d8275034a134c066848b01420e3404d88db0182490c00e409b9e463ca479780e30d6202bc41d912b05ee212415190751e4101a613580a10746134c1ae87ff04de099c1b0809d001a03bc921825f05363cbc04d806881df0e3479780c1a0a2210408b826d0549027626988db1e52027412f882b0d4e0a141ad84ab0879027646d8f231e5e1ac420640699cf2267a026c35d00461ddc37c85770b46013404e806d0c0a04ac07d8349074201a204ec02304d61ddc05080698746134c31c404d8b4637b454f86e309e20fec0b9861e8047008c097835d06c2008c2c281471e5603047f640238ffe013403d807706ba008c960826f0f4a07cc0a08114804703bc1ae804d06c201ec0a286f904fa08bc08a809d0746008c7b383a1019a01dc0959065026a03fc5c681a90dfa0924108800d0e5601a47f840ef86ba013403d8145022a1be403b82670c2a044419f834501dd04461ae83b10d8a070403b82670c2a09d4135836100f6051411390650306165408892cb05861a941088063001a10dc7f88ff51f7e3f9c357818e82230d74135836120fe4b2c1cd835d0d4a0444108414586ba050208ac6f900ee0454133806d045105068388bf0822b185400484350a3501363ff835d1cee0132088c00d08ca07aa060c00d11b501361ae804d050501a681b806880db1b8c10d40698182063c0348db5041d01a60a0806c809b01341b0835d1cd201a40a38585025e3ef47a8811103ba3faa034c35d00d2013437c834504ce089c14281f7099a235204fc01d042101a6026835d013e2e341248e69068a0cfc1d1838d06c20d74398811513ee371c2f8854b050a08bc034800d21ea2dd208ac1b704b502ae34e82a7015503be1bd86f2813f01341a2833f07460d7437c906504164a6c07782850ea610f428683eb036101361ae828306ba0d8404f804d028e16147e78fbd1ea2076c09781119ea23af419081591e56384c07a8e50809b0d7404f814504d60bbc1d88361022a0a8c965804d0192078419786a50222089c1cd828503ae0ad43ee81eb001a0a2c05541eb9fb63fc47aa82611ed214c461f41d786ba070453741119812147c1f583f503ad01361ae81c10762013437c9065044e22c43a9839b20f5013608a835d07620bbc135809f028a0a1412292cb06c2302428d851f084e0fd43e590650d4a0964006804d03d625b47938213148607d408886530ff909667e88fbf1d823f6c7f88f051eaa3cbc165849b03be096208ac35d013e051413382ef046e0a1204fc35d05de0ec41b087810d8a078c0a981070b2a0a240a385851fd63f3c7de8ebd1eda3cac0ef8a0912ce036c1658081006604548dd8c9b092e124404f428986ba0bbc3c083b103c6054c08385950052006c362826b04ce0d84604851f07ea0a1412982a32596075e83287d308ba1a941a181d7001a08420ebcfd11f7e3b047f38f711fe23fd4166805b03ae175a13fcf9109363e6213bc00d206109b608b88410cfe0cd212dc73114123afc7bd8f6f11663cb212ac6210c850946428841510c503163378777018a16fa0f5cd1519c22b5c5118d2d1a4a07ac6f4928a849f168c1e1424d90062062121c6f70485092e1b0820884931dd41d083a30c35090e39090b704de17f493584790af108e639090b721ee09bc2fe874112c108de129835b24a107ce39081f2845b1bc418486050256146a115c227065108a628d84350a3d08861c883930bad086e37686f10af1085e3c081a884272f943298bde842327645cc8389151108261048aff07062e62104c387090d081611482be83ef014412941f3a45a03ec98c41f1860e0c920e8c41d23bd069610182e8833f1ddc2b885a522a1066e22b80cc82e7009c18382672631042640289110211053618a91cc8293443442b41418e963ffa04cc0890131032e1fa81488133001409180990b4e1be40a0831b0ce2419c18181208133298c0a081230636053404c82fb0e0a19c42fa838122de0c0c39583170ed622a406585d50cea22620a6c31b024619c4531814101321c140a683850e562e6c454876b027a222c2ea86750cee40345c9414d94c60264382831b0bea05040918a5314d2295c0a682ff0e5638ec451889d09fe137c52d85a1116a0c8c2ba812f1b3105365be8a5314a2295c52c82ff062d05263bb903522450506002826317c622a40918671027618ac4458123027b19c42ea867509921b0209dc00514c50266144809882470014044813b071204ec1c2801d045e048c3828b768277022409d801d045e0a243828122827702245288705003a08bc091d0390bea298a041c239058501e60028b74803b224400280790276022404187ff003a001418d9023054601e40028b8f1116048c1c0838911de23ac53b830522c1048e0028123204e02665bb838514a10076041809904c61dac00e4099800a01e404c813b971e157c05cc2f90559026604482630546020c03c80990ed600145c7888b01721bf438d8729114222ac400882902460e041c4828905f229dc53d82fb1cb645b47394123915620a4454878b114620c400282ad063e0aac2e884711216)) (q (ReplayFast.packedGroup 6 0x3e3c7b58f1f037a07340408e071c123e642e680ed1df2022c7c6871d068e3e2c13e86b1009a0b1c1668f891f3a0ad4841408b8102412c7c54031886a3e3c7b58f1f1c123e6421b842f1f2a3e44002803100bf06f4291885d10421f64056405382b6008475b8045000a31f2018c00302a900860f7815b00d605a40b7852b1e3e3e5c07d8f99004200c429c809b02a61e040f980c91ed62d3c4018f8f1f2610ac2c487b71f2900c603581ef02de3e5c7cc81691e3e14ac07d80d902b63e440188f6b007613f428a81a91f1e00dc1de80050256089c0258ef9037e0454210846f1f26119c8208f9480770014097403180d607bc0b48f1f0a5603ec0f381b2804301ac0f7816f1f2e3e640e981691e3e14ac07d80d900b6056c7038e090de21b94377805f1df201fc018813106420d0418383011f1a04447c7803b1f2209fc01080531aba3daa029cf9903a603640df80528043031c162802122ce148c8b18c2c80a706747c680311f32016c029808b1f12227c07f408b80fe0a6473d82a31f3a022c16c911c807703ec7038e090a721e047b581bf022a3e4c1e588030f8619247c18e7b00763e22098c05f1df201ac0f7816f1f2e05a478f852b01f603640ad813516124c84399809b018e3dac2918f9104fe06fc029cf6b1f1a05247c780530a2a04c41898f8300761b747c44149877a113c204405f8dde1b9403581ef02de3e5c0b48f1f0a56056c7038e0900960524399856b00bd052602580fb222d03fe1be8081073a0df404081ad073e446c2de40ed88de4aec60840eb885e3e42072c3951ed5033e7cb816d1aa63c7a05fc48d1f2502f62148f9080f7148c42e4075892603fa000c0ed1f2a02fc05d80bd1f32124400085cd1ef203ac30b8eb71df23e2c03a80ed1f2a033c7cd88570d62386203ac00100ea3e4405d80bd017e03b47ca8f990b9a3de430b8ef90b923e5c23784271f1d01d605d80bd017e03b47ca8f990b9a3de430b8ef900f63e4c0c380bb017a02fc0768f950b9a3de430b8ef91f1601d405d80bd017e03b47ca85cd1ef2185c77c80eb1d6e05242bf407b81da3e542e68f791f1602ec05e80bf0c2e3be40758eb709220f04235807b16261e8c3cf9163101e108c2d5844c80f702f403ac2a305620aa47c18d851f1100067cc80011f22039477c80751ef203ac0c6807b1f2506360758eb7006203b47ca849110fe061e0768f95017e119c23792711f1d01d603f806101da3e5403a82af030e3e2a03ac18d01da3e542488f8b058e3e2403a8837106a458c89e917f03363e4c1e0846b08460c9c22685311ed6161c8668f46833703b47ca819b1be23e0c10e8e7a8337119c2378f8f078a270a0c6cf9d1f1601fc03080ed1f2a124406782cd0b5e20cc4168015114e07747c68f6b1e923d1a0c3c6b11f350396072828281cf3adc7d38f8280e3270c7ce400181da3e547cc84910002061c7c983cb00e23be40728eb71f160b3403a8f9d106e270c3c1847701cd01c67cc80ed1f2a12440c687a90fd201c20c6cf990002061c7c983cb031a3adc0758f8b1ef20b341638f9d1f12270c233906d1be242642d08f831e3e243410e8906831b03b47ca84911f1601d441b878310ad061e0768f95092201c441b88350f0644f47c580ed1f2a0b2c1638f8d030e3be40c68f8f10ae063e2148eb6831b42b42c38589083e3daa0c3cf8901da3e540728eb71f4e455c7c140e782fe3e3a038c0ed1f2a002e0c38f8a800303b47ca8f99092201c477c80e501ce3e2c0c38eb700b63de40768f950922033c4198001114e056c0b7852b1ed63e5c29c87808003016c41b88330f06002c000806e80eb03b40c38f9480e303b47ca8f990922033c03a8f7901d63adc7c5803100e21e743f48187815e3e6a0b9c16d1e3d01ee75b803101da3e542488b0480eb01fc0768f951f32124403a807b001501d60768f95019e1e4c41984b508de3e3c2138f9708523adc018807480f7016c03d8eb682b306147a3414589063e62076c0ed0505050e2928f988283074c7cc41359ef23adc2958169139a3c7a08ed0510132236a048c6710b4a1da436d86d70b2a37ec3b081e905ca066c048917d058104561df846d064e4ad404641118a2a33ea07fc6ab096d03be4388c74818b022481840c18caa475433f86b3054a088493340b58112462a055c9cf00dd0286103818c813b0184042849522cd026e29c815480ef01540a14069843a001412940678e2a1cda02cc48d08d221aa026c0e3226e43c415184671251008e6c591030a62126c6ac9106801f1c5c007400980b6018475d400386ba000c37b800900da1ffc0118777047606e4121804d049600340978f2f108209b41cb404d86ba197c062402386ba1ffc01188b906ba0d8408e800d0b0a051c12186e080470d743ff832107f208e425688bb0d3a008c125800d1f363fd47d987cd1a461fdc141807b1f7e05046258519086e3f9a011c29f04f90026001835d04ce09bc011827500ee01ec1a8800700120134062824a809b09bc1b0835d028e161412587ff0a6e1b82004c351000e0d841ae823b07f202d430a814100120a5c3ff80ab01fa1652011c00306ba019a001c04d025e028401187ff009a01a404e83a10746134c03d80cd09160e341ae85c706c2000c0068f2f108240c433a923b0182106c8ee400386ba236c78f8f231e52) (q (ReplayFast.packedGroup 6 0x847bc804d07ea3e5c0018e071c123e3c29686e30dda13ac080806d02aa3d1c0478eb7008a10b40778f9b0e6e3e443268529014727fc1208a04811f3e5c23384fd006e02a43c987951b161f3c1f0801310a6013e2938f98809b13f421b85151d6e3e3c06c8037000610ac0378f910f2a1f3c00c402188ce13f400183f518623e3c3628f47004210dc2158eb71f2200dc00c8811008f008c7cc4021986212f40018001100a373c3718f9910ce2822001c0211ef2013c75b808f02ce3e5c0b68f1f01f6078c0d98f8b00423de40278eb7011e059c0f180031f2a01342608001014618bc7c482c71f32171c7cb816d1e3e1b142918631008e3be4068805b02b6381c7048f6b1b9a0cdc7c9813f0295028e0018f9500423de40268f99098e171c7c5804f1d6e023c0b38f9702da3c7c36285230c62011c77c80d100b63e3447a93070596033c34185471ed60cdc7c9404d80423de40278eb7011e059c0f1804c811f011c77c804f1d6e000c7ca80211ef2056c00085df0416078c7cc8f47085610c47c8827f1f1e14c40a4404f80063e5421b80031f2a056c21980211ef2013c2ee808f0a420114040c0050101023e0018f95009e3e647cb84331f1e10b4268825d1f363e441de8483103a1f3c002815b025e3c7c11283e50cb2236a027c0031f2a056c21980211ef2381c704804f1e3e01140028063010304bc09581010a31018e002874d0e9222c4832812f03ca042496584d6809f3e5c0108f7902c2417c7a3404780063e540108f7902b600040238eb7009e082c2ef8f9702da3c7c26382de809f011c75b805b00063e540748f8f00423de40e581e103ca078c7b58f991f1a3d1c040815f1e3e0b7c7c5846708ea036c1658f93077e125c8c98326808f000c7ca80211ef2056c0218d61086e00142638f97021204bc82f8f1f02c23d1a001c0211ef2056c00080470006013c75b90731ac1013e001804700423de40ad8001009e082c2ed85a51f2e0b6c0b9404f800600847bc81e505dd000e0018f91091e011c0108f7902b600047038e09011e171c057809500c63adc051804f02b600040108f79011e02bc03180a301621ddc7048e07008e025415182bb1f1622b407340af808e00847bc815b03ca078c1a480af1ac237fc12e80cb0cbe001408e812f1e3d02be0108f7903c63d1c023815b1c123adc0b3815f0bc23c7c16f9047123e15dc0974063811e171c0018f91091e011c0108f7902b600047038e090406025475b80dd00c6013e823833109723c7c233801b009e057c25a8f8f1e8e20dc1de815322c6148c20440639c12381c000815b00423de4023808f0406025475b80dd0eee000c7c8848f00c20aec88a8f830572018a04acd61131637fa047c0031f22018402380211ef2056c000820b039607840f28f6b1f323e34040808f1bfe0a8c3a28f8a811f000c7c880211ef200040ad820b03c63d1c7cc853103c23dac04081e51f1a072c83289d5091e01840238e071d6e03740af8f1f05be411c233832325963e2c10c82cb1f3a459c3529163201101a60ec8f9880c73e2c4258f888007011c0108f791c1200040ad8283085e00140318f1f1f2e05847a380050086358404a810920be1ebc32f811d033e000a026c00102b6082a024c157000a000a023cf8b008e3e3c77c80d700fe00847bc815b0002381c7048005009a10d40248f971f3609f435884291f22018424780691e8e058478f8459025604bc01380fd20e20fe47b5823703aa0a8c06a91371f120b2c15b8f8d03ca4452034c0471f1e0134000815b1f163e6c35880211ef200140f1808f1e3e01a41fc815b041606e4112406980423de40f180471f1e0134000815b08523e442478f8b1f361ac413e80491df2035c10585c7015e20ec895884905ee3e241518068815b035c695808c811f10a421a86c508b2454a026c0471f1e00140108f791d6e09ec02a804d1f2e059c0b68c831e3d013602382331f1d011e77c80471d6e11bc0bf879522fe30441c5857e808f3be4026801b008e01147c18f1f1f361834237803d00a6023c0568f91102a10bc1f385011f2d02b623780d700423de40ad87a3106e304425a81c30b8e060c7b5408f88de00f40108f79077a36741f18f971022440c7cc885d0a62148c0858f46809b3e6c0028ef908de00f41eb80d7095e00847bc815b00023e2c13e86b1009a3dac0f08053096e20d48bf808f05460aa41058f8906721ddc034917b1b92045c78f404d8d6211bc06b815b009a12dc029c4911f310136237803d01ae20dc41a881522fe304404781c305460aa478f8f89025e01a427e860907cd00860ad80211d6e014c7a3816502ba3e5c78f842f086a011421b8f911f1e3e541de848f000a03847cd91e91ed603e40268ef9037e11bc0768c1101160a742e687a90b1a3e2c3f48234809b014c7a3815b02ba3c7c0108eb7008a05947cb84371f2a10bc7c8800523d23dac040848f039e01746ff8f9b1f1609f4358804d056a23a2045c46f0841014e7cd815b00a6008475b80ad011610dc7ca40ad82b6014c08180211d6e3e5c0b58f1f008a026e002812a81171e042918e1d086a3e447c78f9904fe21742e69163106e017e0578f8a80a7008475b815b1ed6014c78f816b1f2e10d47c78437085e3e547c88f9900be00c6018842f1f22018421b8f95091e03847cd8107086a) (ReplayFast.packedGroup 6 0x3e6c39c80371df2012c1dd83cb082e3e4c2368c7b07c5012e0238f91085a00ec7a380fb1c0e382402586f10dca1f0c140404b808e3e440008019098e0b6c77c87990fb200ec7a385c70006012c7bc87c11ed600ec7a3801901f6079c4968001022a011c7c885e90097128c36281a30c6214f41d0834a807700847c781151f2e000c01d80fd1ed6012c75b8037023a01ca025c03b0032045401081011bae03ba022c42d1f2100ee09b80a31ed600ec0258eb7008a00148f8404b9ef200847c781151f2e00642e38003000201ac04781990f321f643e08ef9009642ec16d812d025601942e0805680773e640518f6b022a3e5c00c85c70006149c4d987c51e661fac3cc856109fa031c75b81890075031e0108f8f0032000c0008e091652311c7ca8ef90bc642ec16d891f0265028e6a98f9903ba04547cb80471f2200847c780190b8e000c7bc85e7085a3adc04787990fb207fa047c0370151011e08a8f970032171c00180a309fa023c7a38893008e213a047c0190146008408a88dd09fa3e3c1de8f9700061b1404740a38146006408a8021080e131c21d81270075028e00082db1df2101c0638f4704fe028a063c1151f2e00847c78003225e3adc623879322060512051c1151f2e00847c780190b8e000c2948c2d10423ccc3ed87bb0aca3dac00e80fd01a9008608a8f970006048c7c880211f2a03a477c80a31f2603e40638eb681f3008407c40a3804211cc7ca4021824604542578441024603bc27e8f91024a028c75b80dd022e04547cb811f00423be2051c4fd1f2204547cb848f095e00642e380030286158412e83f9109e3e6c881840f0c46028c093c1890bd904962888115095e00648a985e68247063c09184251f29048e0918ef90032000c623879d0fd2014c2e3800a8247000c0748f9508523adc06e814d023f03a47ca800105b600642e380dd017d020600184291d6e0374040411d8f26362c4d98f98822f019c41b4115803215dc2c0803a80c700642e3800300c504462198eb6817f119c23b80bf096904260688003188e1e64083cf990fb22e5a07fc4311f2d03e62198f9481db311c0688c4c803300640768eb701df01f401d40ed80d60a0a06ac0051fc501ce75b800300e5033e0748ef8818f050c026408188ce11dc7c9848d182501d607080030299018e594879d0fd2018c43540679d6e000c45b40638002119c0314035808e3d1a010c1430006035200cc0191f2e00847ca84fd000600047cd803500ea30c403382db1df2423c06387db0f32311c75b8429031236348a68f790e9a173c3c68080818f148c00180c680eb00d400c8021211e0064067833b20aa1cdc03a874925e1033e01a8127023e04947cd80cf10e208fc0448208819f00d400c802100ea3682040cd610a8e23b463c80f918ed01d601a81271f3600640108f95000600041fa85110a2e0fac88084291df23adc06b8c470f3a1fa404088030cb63e4c7ce846b00e9020675b8003188e1e643ed86191f2e13f47038e090fc63e642e48567024625ca01acf9b00323e5c0108f95000600d404083f901da03bc067803d1422286407cc00d0245033e44d87b3049a033a077cf9b00323e5c0108f9500063e440a189db13f612c4501888f01122812076c021003200d40408f971f2a13f40768441000a1a1a076c00122023be4291800308523adc06acc470f321f6c063c03d0ac102067cb8f9500063e3c6c684390a8e3e4c23489dd007b17247cc4035803200842d383f513a6020200cc4fd00423e5428785151f1e15ac01e846700323adc21785131f363e442be80e70446000c2bd80c7006a19a442e86c70ece035406740e7a2c620dc7c580e30d62112a01ac0351592288a063c66d095a496a01ac655006900660018e071c12037401b8b290f2a1e743e787e900320f841f38f9107760efc7c98f9b100601d43068f9d1f06351c31f87c2807b00847ca857b0afa14547c780011f3600f4031c46f05b63be201ec00301122792010c0c71f1e018c7c983bf004213f4001800101ce3e5c076812705b63be401e846d07c220443f291030f3a311c75b842d02f23e444928f4681db031c0318f9301da039c6c68f971f1e008400180cf113603bc07c8ef908da27742a989e481f3008400082da81df49dc4fc40ed9f1e0efc27e80030a46453423d8ef9007a11b41f088110fca440c3ce8423188e3e442168eb681cf018c010857d0af63e6c7c9800301122794517844710322832031c02100c6480a06ac21726823d1a031c0631f2e15f40028226819f000c5048f9880c7008425080c709fa152c6c6845d2636151c00f83bb0a323e442a580031c0e382421f808f0312018a063c47308663adc01084251f2214547cb84fd1f263e641e080030a4a0cac0268f7905be3be2058cb3d0ac502be044895e809b2cdc623402188ce0084057818b009a3de2057c0210b4e119c27e80030002381c7048f9707ea3e3c47f852d1b1a1b8c37686f1097a02bc216929b1d6e192c01b80b102ee1a2c7bc8f9911ea172c05487950f321f3c3ed83e70132159a058ceb7006e3e5c0018f470f6a06640da8f991ed6149c3dd87bd0f8a1f3c3f580b107cd02be7cb83f51f1e0084296846709fa000c7c883bd015e3d1c3da85291f32008c408884f07be02c604c8562815f000c0bb808f9ef20cac7cc402188ce)))) (q (q (ReplayFast.packedGroup 6 0x4c06b846f10ba123c0e191631ed620dc70b8182806b0084217800a8043005404380091f1e002c0018eb701a200847cc80c71e661e648dc40219d6e148c0048f8f0032000c7c880ab00ae1e4a00ac0190016002478f80151ed6070c00984371d6e3e3c01f800301da119c034401580123e3c00580191e3e000c01b8f4701ea3e6401080351f2209fc00a40358856002a010c00b006e3d1c7cc81dd00323c7c07a805d00fe00247c7803f000600047ca80d7004212447c884a711ce10bc16290c700e500862478015a20e14c43e288251859002600580191e3e000c00a8ef90012109c7c880211f2a004c06b81c503863de47b584351d6e02ac3c98035006f040c08540218862002e03180211df2002c0218f9900723dac7cb80191e3e000c000809708ea11dc4678f951f1e172428080650ac2159c29185270e4e00dc7a380a120be06f47bc40658b9212440218001012e119c417883700ca12d2031c0211df2002c0218f991f2e006478f80011f22149404b846708ea11dc7ca8f8f10ba2cc412b400b9f32111475b800b01b63e2a02fc52500323c7c00180e9003a3e3c28080b1090500e67cc80211df2111402f8f9500c63e5c2e4849100323c7c6b0846700d612d441b9131007101ae02f8f9500cb038c7c540639d6e0374005405f8002008477c804588ea128402f402180423de40228f988043111403180211f31018e032842d00ca10a47c784a71f2e006478f8f95002611bc0e18f6b00c63d1c7cc80d70922149c03540659f223e5c00c8f1f000601942198f8f1f3614040388f4702fa3e642928483103a208485e87db1cc6158c7b5800d264101c67c880191e3e3e642708f390905019600c8f1f0392004a031c1e120be040c4968db2808b111401080191e3e3e5c00180d303a607142e5801303f610cc3eb8f8f22c6120c02240219d6e0344005cf9300423adc7cb8f9500323c7c001803300de1e743f485c90922002a030c0191e3e078c0f380e51ef100867cb80191e3e3adc019800300c201bc3c9910308e600847cb406180323c7c019800308ce11d477c806f01da1e4c0e18d8b1ed600e62708d5d1e8d00867c7848323f23e42009c28300323c7c00980f51e8e03dc7b580f300423e547cd80031f161ac40f3807d0f0205441ab800d1465004e00c8f1f0072000c0098eb700c6311a009c01308523e54030806500260f1403d846701163e6c04686ab00e102367ca8f91091e035c00c8f1f0072000c25d8837106a1ee48bf8c0c811700f47cb407b9f2a3e4424780611f2e035c00c8f1f007202343d487e9007a12d2032c0611f2a035c00c8f1f0072000c7c9846b011a1e8c3dc811b0026000c00c8f1f00723e547cb8f9308d603b475b80d7011a1ea43f4848d096a153459580bc80c3018475b8f9501ae006478f8039010e000c055806380c62152030c43500273e547c78c110f461ee48b1800318a63adc00c8f1f007201947cb801309fe01ec08c80eb18221e8c40a91630f3e11bc03f8061015a0ef442e822307c61de438582310ca60bf46f5407b80323c7c07a80f71e8e3dac0c28e1d0f0201ec7c8401398221e8c3dc80d70072022c009811a80cb30443d187b901ae14045b98013011500867ca80d700323c7c01c800300ca3e5c0108f8f0a02304404587a3002602ca010c02100ca3e5c3548f9500323c7c01c80031f3217242488e0b031d00860328f970d523e5406b80191e3e00e47c880df1ef203547ca8f91091e3e5c35480031c123e642e48e0b09763adc419802300423d1a06acf9500ca035c06a40df81ae000c2e7885f020e20e206acf951f2e3e4424785230d52000c7cd8f990b9212ec41b882f01121592056c48f0159019603280eb0d523e5400c8f1f0072123c06a8f8f015b11bc05640d5886a01963548f9500323c7c01c80031d6e314c7c78c4701da1e4c3ce846b0fd23e4c00484271f223e64001886900463de47a3810b02060192063c0191e3e000c291853916863d1a00ac47700024402004c5230006000403f8427086a10c47c88eb700123e547cd80dd188e123c3c991030812103c0098625018e12a47a38f9901aa3de400a81a281ab006478f81c50b9a042200ac011058a00547c640c7800642ac051cf33220e3e62035c07f00323c7c001800101ea0774701931d058a1ef4473917f21323de2034c0191e3e3dac0e18eb701a203dc00180011f1e314c1008f951f2e128421585df09b23e441de8c471f361e4c88181ed1bee01a47ce81ab0d721aec2c386c280cb035c00c8f1f1ed6070c07b8039000638240108eb710aa01bc031c795217a0e1c08c402183c60082029c053086e3ada029c4a100323c7c00080590f321f6402981c51df2017e04b801f08bd014e001814100a5016600c85b11e3d015e881827f1859014e7c580df03f1013e291853100961e047a3404b8a4a14c40ac8f96806f00dc2148282806f3e547c78037085e014c7cd80031f2a3adc594879d0fd2171c02f4047a432007201dcb29062a016201bd2df006e3d1c7c78f9700323c7c2808003009e279a01bce090bce078c221802182fa012200cc019022a00847c7803b1e8e00dc7ca8047225e3adc0298062808f237436285e6806f011c7c880211f1e012c2168eb7006e01ca025c7950f9e011c7c880211f1e045400c8001085a131c2688eb705b6) (q (ReplayFast.packedGroup 6 0x143df4029804e152c0b18c93000236341fc802b005228c42ab8cec805733742ab8a1e805302245f188a310de36341eb808926560072013c54b004e152c6e785a10a961c9c0a38001098e14bc01483a50cda0fdc8e481af022612b46ff40298dfe1c9c04480990bea2f8c81c88a9045e00a4338862b027a043a014cf6504e1009e6e78c92804b298c0448e608047168c134827880430034395401b800a02e2003c3ff000d00661b181f0802f091c32f80068003098c3ff87690b3a1cf431980170032008c6ae85930042032425083590952129c22d87130e2206cc9998763004e006c1d687cb228612744a4843d004a000405740218042008e2ce8091064500862ce8769002e00642c9845f005206cc6a880bb13d5006637184fb02f61d8200bc7690b3a1a0c2cb832d09f240d44e14015870a265a009ce61002308bc00e400f8e4e026400889b914c617d400789bb0efe26fc05a822f11b1003e04c800f1332004c53185f501121bfc5f189371c76228c454867111061e2c16789ac801f02640448a630e4e0a8c00789bf0186387a008c9bd01320044009c7ff137d00464de91ff11521e2c451888314c617d40448701207208bc46588c7001e1a141518663050e1d544dd80c11355003e4de8999013200345f188a310de220c5318e61045e23644d587f31371002e086822a801315dc18e8129002e00ac11e8808800707944ac40018002142448a4001800210a40078f9700163e540048f9300323c7c0018f8f007e0efc234850107c2205c3ed8f9b011200f42b3400f885e0002005c42d0003004c0088f9100163de40048f9300323c7c001800f1f2a000482f8eb7006603747154001801e3e54009800b1ef200440f18f9100123e4c0008e071c12171c00a817d00423be406b846b165d00866b0809508fa112200ac00f1f2a00247c98f91092a008c75b400f802600447c8800b1ef200247c980191e3e000c00a85c70bbe17747cb8f99001e00840be8eb7009a3be421180e910423e3c3ed8e0e8043002c7bc81e300123e4c00c8f1f0006055c0a893211b6235540828f6b06321624017400f80163de400a85df0022381c70480310042002c7bc8015002200c43ff80190732177c00785dd1e3e473c6d893070e46210446d838d0742131413b864d04d900c60058f79002a3e642ef8f97002600447c880091f26000c000817d1d6e013477c84c72432017a00ac01300163de400881e300123e4c7c883c100323c7c001800120be082c75b818100663e5c0268ef90846029c07488210f9e3e3c3ed82570a02119c023856280273e4400a8012804301b4010402380163de40048f9300323c7c001803301ba00ec0378f8f0f3a1fa425a846708d61f4c77c4021803244ec7cb800b1ef2078c0048f1f0006055c3c0909507323dac6af88db110a322c0d089c8802b148c0058f790022078c70481810091004e0a18f9680233e447a393411e8e00247c98f910846006478f80f50006028c410400b9f3200447ca85cd01c200247c9849700323c7c00180131f22002c7c7803f077e11a401d84b51d6e20dc2178815042a3e5a005c0131f2200440058ef91f323e542e6800101024402009c01100163be47cc8f950b9a03840048f9300020f040108f8f002a3e5c2928bc522c6004a010c0091f260f047cc80111f2a17340708497000611a401d84b51d6e20dc010916317890056008800b1df23e647ca85cd01c2000421a8067002720dc00940119f32074c0048f9300323c7c00180151f1e00fc0118011086e10ac75b8f9101b201bc3c1809c80233e5c0048f93010a00547c78f99092e074c01180111d6e006478f8501077e000c216832b1f21008e7cc8037004600c475b40218a463e6400c8525009e14c402580211f2d00c621684371f2214947cb4023814a0b1400c8f1f002a3e3c01f8f99000600c4037879300723e440118f47006a3e2a01cc0191e3e000421584a31f2e13847a380cd00123e4c0f3853500c100de05280371d6e006478f80151f1e00fc0048f931f32125c001806f0f261e6488187db185a3e442158f970b96383a01bc0091f2600547c783bf1f32006478f8003085a10dc7c888071f2d00d600082cb059a3e343458f9c80633ccc3cc8058802b03fc00a8f9903a6006478f85cb022200cc05489750d11005600c8f1f038a033a009c0bf2201004602d80d9218e023a005c0191e3e07140094009802a3be40088f7900323c7c0e2801300123e3c01f800b0006014c233843701da3ada00ac01508ea3e540088f791f32173424880311f220384233800b096a10bc03a8eb68063005423a8f9500123e3c24780111ef2038423380191e3e000c7cc803103a617340fd84b5037a20dc03a8f6b22c63adc027885c802b00447bc80151f2a038400c8f1f00063e640e985cd038e00c60048f8f0016000c3eb878316523adc07587d5006a000c0048f8f0fae1e0c5948eb722c63e640088f790016006442e804f0096008c010c0311e8d00560088f7900a6002a008c001002a3be40228f950506005477c80091f1e002c000842f1f223e6c1de848f0042039c2058625095200447c68f8b0d620b2c4a585328043005477c8043004100d629180091f1e002c8818d8b10ba3e440638f988043119c3e5401580123e3c00580191e3e00542918021032200d47c884371f2a) (ReplayFast.packedGroup 5 0x1ffc0088007001a00843808be300162da2008c011002a003439780210e022f8c3ff81d1145500564ab8011801a2f8c3ff872f002200345f187ff0e5e00542ae83851559004e0058b5a802330ec2ae801a800700446f280130ee20ecc12e800280271dc41dc8de3032200461b08e830ee21f844e582650505003e451886f003a08bc002802480170014149400981322dd2003c4eb0e46002c3488009000e15ac007805500221b9c5d580050025004600586910012001c007856b0e4613ac37c821f037602dc0a788c8801f453426a874300a23ff4007856b09d6007c05b40098012001e003801904a1003e002837a800f15ac348800b0e4613ac37c92c5001e1354267874d0e860fec003840300210026348800b0e4613ac37c800900463ff401392c5001e1d3400840278046002c00486911ffa3d941bd40239eca15ac005872309d61b9c3a18bab0a321814009400980121b9c53340098ad613ac05b814f1862002c39186f91bf21f8c004830f0c0a1d34011400980121352011c2050105007e0a7809a8027001c09540118c0e06c4102400b8026007c0058309060e0c042b584d50022008a009c01f06120c1c1808013021a04ac3744023867a04aa00fc01f060e0c24602401f860e0c040098055002215b404f400b860e002c009856b0021004e2758671012609cc02882c28023007c27586050e9a01dc0788db90f62020a005c3070602002c2b485a3049e08b2005c6eb0016187400882a1002500461838309005a002c180874d078604ac00883cd21dd002e3bb87a50e921d1c18383010786002c009c9d50dba0952008c34106660eca007c3eb09a900261fd802c800f053c39184f702e1000600389570001001e0028b8f0aa621ea000c0130002001c009823b002600042fd80cb003a152c3d6823d0045001e002854b0e4e083c4da8007070e091c0c940018276004c000802b0052001404480090e0621ea004c73b0ed218742fa80112071000601582a3002600a42d180270bea026419080010a96022400486ff17c619e48ca88a31142031443788830c1e077c0208918801300240078bc307122ae2007c5570e06003c507872b2072139416e400986aa0022015c02b004e00bc95b81fc805f00040098027005200ac2d1854b005e155c4d192fb135100be0448b4d0dfe2f8c33c88a31142031458b886f06e6183a015c029004e1aa43048013032e0d3a013c027005306541c480051369009e0ba862d002700144d78381139100060158727028e00042978029004e16740448be3114621bc017810f0372004c1d2402f97c622a43c58727028e152c33c91da8057152c6e381a901fa))) (q (ReplayFast.packedGroup 2 0x1496583a3074212fc6d186750baa298a004c00514c602640068001114621bc730822f0271000e1b78002800f001c00b8262800f00143ff80088003003400380010e5d001e008800b1ac600345f18005000e1a4a005c011000e00345f187ff002600543ff8011000e00343978be30abe27a400589a8802b) (q (ReplayFast.packedGroup 1 0x341c0830b001219c41c48a63126e2a1a003c00b0702001c1c48a8a801700140048099001a0004454800b1116001c3388a63126e0482005c67106ba) (ReplayFast.packedGroup 0 0x180050422098c00b80790132001c0078000800f490c003800b0132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37892 : (runProg 6 (evenMask 217) (s37892,get4 s37892 0) p37892).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4077 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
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
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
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
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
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
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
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
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h78 h84 h88 h93 h96 h100 h111 h116 h117
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s37892 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3572,(R Z7821 u116 116),(R u1 Z4 1)⟩,⟨(R u96 Z790 96),(R Z4872 u117 117),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1756,Z5476,Z1756,Z1756⟩,⟨(R u121 Z2542 121),Z6400,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3801,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z4973 u78 78) u93 93),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1972,Z5742,Z1972,Z1972⟩,⟨Z2831,Z6672,Z2831,Z2831⟩⟩,⟨⟨(R u65 Z422 65),(R Z4099 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1265 121),Z5207,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2151,Z5827,Z2151,Z2151⟩,⟨(R u57 Z3020 57),(R Z6996 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z579,(R (R Z4737 u78 78) u93 93),Z579,Z579⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5322,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u100 Z2286 100),Z6084,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3321,(R (R Z7486 u111 111) u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3647,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z847 65),Z4891,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1808,(R Z5505 u117 117),Z1808,Z1808⟩,⟨(R Z2612 u116 116),Z6464,(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z303 7),Z3858,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R (R (R Z1075 u69 69) u93 93) u117 117),(R Z5014 u78 78),(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,⟨(R u71 Z2007 71),Z5767,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R Z2874 u117 117),Z6733,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z476,Z4278,Z476,Z476⟩,⟨Z1341,(R (R Z5231 u93 93) u117 117),Z1341,Z1341⟩,⟨Z2188,(R Z5853 u117 117),Z2188,Z2188⟩,⟨(R u121 Z3059 121),(R Z7108 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z609,Z4775,Z609,Z609⟩,⟨(R u96 Z1584 96),Z5366,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u126 Z2382 126),Z6180,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3373,Z7614,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3710,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z899,(R Z4928 u78 78),Z899,Z899⟩,⟨(R (R u100 Z1869 100) u116 116),(R Z5556 u93 93),(R (R u100 Z1869 100) u116 116),(R (R u100 Z1869 100) u116 116)⟩,⟨Z2657,(R (R Z6528 u88 88) u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z327 71),Z3911,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5032 u78 78) u117 117),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u100 Z2061 100),Z5786,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R (R Z2927 u88 88) u116 116),(R (R Z6846 u28 28) u116 116),(R (R Z2927 u88 88) u116 116),(R (R Z2927 u88 88) u116 116)⟩⟩,⟨⟨Z515,(R Z4355 u117 117),Z515,Z515⟩,⟨Z1379,Z5272,Z1379,Z1379⟩,⟨(R Z2237 u111 111),(R Z5871 u117 117),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u126 Z3197 126),(R Z7192 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u30 Z655 30),Z4803,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u1 Z1672 1),Z5387,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2425,(R Z6252 u88 88),Z2425,Z2425⟩,⟨Z3427,(R (R Z7696 u28 28) u88 88),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3756,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z942 u20 20),(R Z4947 u78 78),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1921 u69 69) u117 117),(R Z5578 u93 93),(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6600,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4054 u78 78),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1172 71),(R Z5050 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2091 57),Z5805,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2955 121),Z6894,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z550,Z4618,Z550,Z550⟩,⟨(R u96 Z1427 96),Z5302,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2264 u36 36),(R Z6020 u111 111),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R Z3260 u111 111),(R Z7287 u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4855 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1734 u36 36),Z5411,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2499,Z6324,Z2499,Z2499⟩,⟨Z3501,(R (R Z7756 u28 28) u111 111),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3609,(R (R Z7830 u111 111) u116 116),(R u1 Z10 1)⟩,⟨(R u96 Z804 96),Z4876,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R Z1787 u36 36),Z5481,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2560,(R Z6412 u28 28),Z2560,Z2560⟩⟩,⟨⟨Z267,Z3818,Z267,Z267⟩,⟨Z1027,(R (R Z4977 u78 78) u93 93),Z1027,Z1027⟩,⟨Z1976,Z5750,Z1976,Z1976⟩,⟨Z2848,Z6688,Z2848,Z2848⟩⟩,⟨⟨(R u65 Z430 65),(R Z4114 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),Z5214,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5831,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u57 Z3030 57),(R Z7029 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z583,(R Z4743 u78 78),Z583,Z583⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5330 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2310,Z6112,Z2310,Z2310⟩,⟨Z3328,(R Z7568 u28 28),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3663,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),Z4896,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1848 100),(R Z5539 u93 93),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2623,Z6480,Z2623,Z2623⟩⟩,⟨⟨(R u7 Z309 7),Z3862,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1079,(R Z5018 u78 78),Z1079,Z1079⟩,⟨(R u71 Z2019 71),Z5772,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2878,(R Z6754 u28 28),Z2878,Z2878⟩⟩,⟨⟨Z486,Z4290,Z486,Z486⟩,⟨(R Z1362 u28 28),Z5258,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2198,(R Z5858 u117 117),Z2198,Z2198⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7132 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z620,Z4783,Z620,Z620⟩,⟨(R u96 Z1589 96),Z5372,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R Z2396 u78 78),(R Z6196 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3380,(R Z7625 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z904 84),(R (R Z4933 u78 78) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1885,(R (R Z5562 u93 93) u117 117),Z1885,Z1885⟩,⟨(R Z2661 u116 116),(R Z6548 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z331 71),Z3986,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),(R (R Z5038 u78 78) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2068 100),(R Z5792 u117 117),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u57 Z2939 57),(R Z6878 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z523,(R Z4386 u93 93),Z523,Z523⟩,⟨Z1388,Z5280,Z1388,Z1388⟩,⟨(R Z2241 u111 111),Z5968,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u126 Z3202 126),Z7220,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u30 Z669 30),(R Z4816 u93 93),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u65 Z1695 65),Z5392,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2459,Z6268,Z2459,Z2459⟩,⟨Z3439,(R (R Z7731 u88 88) u111 111),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3762,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z947 84),(R Z4951 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1925,(R (R Z5582 u93 93) u117 117),Z1925,Z1925⟩,⟨(R u126 Z2812 126),(R Z6620 u111 111),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4062 u78 78),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1186,(R Z5054 u78 78),Z1186,Z1186⟩,⟨(R u57 Z2099 57),Z5809,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z2959 121),(R Z6898 u111 111),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z557,Z4646,Z557,Z557⟩,⟨(R u84 Z1434 84),Z5306,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2269,Z6032,Z2269,Z2269⟩,⟨(R u126 Z3293 126),Z7303,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4860,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1739 100),(R Z5422 u93 93),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2503 u111 111),(R Z6344 u116 116),(R Z2503 u111 111),(R Z2503 u111 111)⟩,⟨Z3517,(R Z7762 u28 28),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3632,Z7839,(R u1 Z15 1)⟩,⟨(R u1 Z817 1),Z4883,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1791,Z5485,Z1791,Z1791⟩,⟨(R (R Z2582 u54 54) u58 58),Z6432,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z289,Z3826,Z289,Z289⟩,⟨Z1044,(R Z5006 u78 78),Z1044,Z1044⟩,⟨(R u7 Z1986 7),Z5756,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2857,(R (R Z6704 u111 111) u116 116),Z2857,Z2857⟩⟩,⟨⟨Z452,Z4210,Z452,Z452⟩,⟨(R (R Z1312 u28 28) u58 58),Z5220,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2171,Z5836,Z2171,Z2171⟩,⟨(R u121 Z3045 121),(R Z7043 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z590,(R (R Z4747 u78 78) u117 117),Z590,Z590⟩,⟨Z1568,(R Z5334 u93 93),Z1568,Z1568⟩,⟨(R (R Z2320 u46 46) u61 61),Z6144,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3341,(R Z7590 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z873,(R Z4900 u117 117),Z873,Z873⟩,⟨(R u100 Z1855 100),(R Z5543 u93 93),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨Z2631,(R (R Z6496 u28 28) u88 88),Z2631,Z2631⟩⟩,⟨⟨(R u7 Z314 7),Z3868,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1088,(R Z5023 u78 78),Z1088,Z1088⟩,⟨Z2044,Z5777,Z2044,Z2044⟩,⟨Z2897,(R Z6777 u116 116),Z2897,Z2897⟩⟩,⟨⟨Z490,Z4302,Z490,Z490⟩,⟨Z1369,Z5262,Z1369,Z1369⟩,⟨Z2207,Z5862,Z2207,Z2207⟩,⟨(R Z3118 u116 116),(R Z7136 u28 28),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z638,Z4790,Z638,Z638⟩,⟨(R u96 (R (R Z1653 u88 88) u94 94) 96),Z5377,(R u96 (R (R Z1653 u88 88) u94 94) 96),(R u96 (R (R Z1653 u88 88) u94 94) 96)⟩,⟨Z2408,Z6216,Z2408,Z2408⟩,⟨Z3386,(R (R Z7649 u28 28) u111 111),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3727,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z910,(R Z4937 u78 78),Z910,Z910⟩,⟨Z1895,(R Z5569 u93 93),Z1895,Z1895⟩,⟨Z2665,(R Z6568 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z335 7),Z4005,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),(R Z5042 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2073 100),Z5796,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z2946 57),Z6886,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z540,(R Z4414 u93 93),Z540,Z540⟩,⟨Z1392,Z5287,Z1392,Z1392⟩,⟨Z2246,Z5984,Z2246,Z2246⟩,⟨Z3211,(R Z7253 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z713 7),(R Z4821 u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),Z5398,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6284 u111 111),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3447,(R (R Z7739 u28 28) u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3778,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z969,(R Z4960 u78 78),Z969,Z969⟩,⟨(R (R Z1948 u46 46) u54 54),Z5715,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2818 126),Z6636,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z386 u88 88),(R Z4077 u78 78),(R Z386 u88 88),(R Z386 u88 88)⟩,⟨(R Z1205 u20 20),Z5197,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2119 121),Z5815,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),Z6920,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z569 u28 28),(R Z4678 u117 117),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u84 Z1440 84),Z5310,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u100 Z2273 100),Z6048,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 (R u96 Z3303 96) 126),(R (R Z7360 u28 28) u116 116),(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z765,(R Z4864 u117 117),Z765,Z765⟩,⟨Z1744,(R (R Z5427 u93 93) u117 117),Z1744,Z1744⟩,⟨Z2507,(R Z6360 u88 88),Z2507,Z2507⟩,⟨Z3524,(R (R (R Z7766 u28 28) u111 111) u116 116),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R (R Z7846 u111 111) u116 116),(R u65 Z19 65)⟩,⟨(R u1 Z828 1),Z4887,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1796 100),Z5496,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2607 u116 116),Z6448,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R Z296 u69 69),Z3830,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1070 u69 69) u93 93),(R Z5010 u78 78),(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,⟨(R u7 Z1993 7),Z5760,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2868,Z6715,Z2868,Z2868⟩⟩,⟨⟨Z461,(R Z4258 u93 93),Z461,Z461⟩,⟨(R Z1337 u94 94),(R Z5227 u93 93),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2183,Z5845,Z2183,Z2183⟩,⟨(R u121 Z3055 121),Z7069,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z597,Z4768,Z597,Z597⟩,⟨(R Z1574 u32 32),(R Z5338 u93 93),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2346,(R Z6162 u116 116),Z2346,Z2346⟩,⟨Z3355,(R (R Z7594 u28 28) u111 111),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3692,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z892 84),(R Z4922 u78 78),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z5549 u93 93),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨Z2651,(R Z6512 u88 88),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z319 71),Z3882,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1112,(R Z5028 u78 78),Z1112,Z1112⟩,⟨Z2054,Z5782,Z2054,Z2054⟩,⟨Z2907,(R Z6815 u111 111),Z2907,Z2907⟩⟩,⟨⟨Z496,Z4334,Z496,Z496⟩,⟨Z1375,Z5266,Z1375,Z1375⟩,⟨Z2224,Z5866,Z2224,Z2224⟩,⟨(R Z3123 u116 116),(R Z7167 u111 111),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R (R (R Z650 u69 69) u78 78) u93 93),Z4794,(R (R (R Z650 u69 69) u78 78) u93 93),(R (R (R Z650 u69 69) u78 78) u93 93)⟩,⟨(R u96 (R (R Z1658 u88 88) u94 94) 96),Z5382,(R u96 (R (R Z1658 u88 88) u94 94) 96),(R u96 (R (R Z1658 u88 88) u94 94) 96)⟩,⟨Z2415,Z6236,Z2415,Z2415⟩,⟨Z3415,(R Z7683 u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z88,Z3737,Z88,Z88⟩,⟨Z935,(R Z4943 u78 78),Z935,Z935⟩,⟨Z1902,(R Z5574 u93 93),Z1902,Z1902⟩,⟨Z2677,Z6584,Z2677,Z2677⟩⟩,⟨⟨(R u7 Z339 7),Z4038,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),(R Z5046 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2080,Z5800,Z2080,Z2080⟩,⟨(R u121 Z2950 121),(R Z6890 u88 88),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z545,Z4582,Z545,Z545⟩,⟨Z1423,Z5296,Z1423,Z1423⟩,⟨Z2254,Z6004,Z2254,Z2254⟩,⟨(R (R Z3234 u61 61) u64 64),Z7274,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4825 u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1720,Z5405,Z1720,Z1720⟩,⟨(R (R Z2480 u46 46) u64 64),Z6300,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3472,(R (R Z7751 u28 28) u111 111),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3787,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z1010 84),(R (R Z4969 u78 78) u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1963,Z5736,Z1963,Z1963⟩,⟨Z2827,Z6656,Z2827,Z2827⟩⟩,⟨⟨(R u1 Z398 1),(R Z4094 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,Z5202,Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z5820,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6961 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z574,(R Z4718 u117 117),Z574,Z574⟩,⟨(R u30 Z1455 30),Z5316,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2281,(R Z6064 u28 28),Z2281,Z2281⟩,⟨Z3317,(R Z7413 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R Z779 u32 32),Z4868,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1752 100),Z5464,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2518 57),Z6384,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3550,(R Z7806 u116 116),Z3550,Z3550⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3574,Z7822,(R u1 Z5 1)⟩,⟨(R u96 Z794 96),Z4873,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1758,Z5478,Z1758,Z1758⟩,⟨(R u121 Z2547 121),Z6404,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3803,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R Z4974 u78 78) u93 93),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨Z1973,Z5744,Z1973,Z1973⟩,⟨Z2833,Z6676,Z2833,Z2833⟩⟩,⟨⟨(R u65 Z424 65),(R Z4103 u78 78),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1270 121),(R Z5208 u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5828 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u57 Z3021 57),(R Z6997 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z580,(R Z4740 u78 78),Z580,Z580⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5324,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u100 Z2288 100),(R Z6092 u111 111),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3322,(R Z7491 u28 28),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3649,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z4892,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1817,Z5507,Z1817,Z1817⟩,⟨Z2613,Z6468,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z304 7),Z3859,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1076,(R Z5015 u78 78),Z1076,Z1076⟩,⟨(R u71 Z2010 71),Z5768,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R Z2875 u117 117),(R Z6738 u28 28),(R Z2875 u117 117),(R Z2875 u117 117)⟩⟩,⟨⟨Z480,Z4282,Z480,Z480⟩,⟨Z1352,(R Z5232 u93 93),Z1352,Z1352⟩,⟨Z2189,Z5854,Z2189,Z2189⟩,⟨(R u121 Z3060 121),(R (R Z7118 u28 28) u88 88),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z612,Z4776,Z612,Z612⟩,⟨(R u96 Z1585 96),Z5367,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨(R u126 Z2386 126),Z6184,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3375,(R Z7615 u111 111),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3712,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z901 84),(R Z4930 u78 78),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R u100 Z1870 100) u116 116),(R Z5558 u93 93),(R (R u100 Z1870 100) u116 116),(R (R u100 Z1870 100) u116 116)⟩,⟨Z2658,(R Z6532 u88 88),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z328 71),Z3967,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5033 u78 78),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨(R u100 Z2062 100),Z5787,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2928 u88 88),(R Z6866 u111 111),(R Z2928 u88 88),(R Z2928 u88 88)⟩⟩,⟨⟨Z518,Z4358,Z518,Z518⟩,⟨Z1384,Z5275,Z1384,Z1384⟩,⟨(R Z2238 u111 111),Z5872,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u126 Z3198 126),Z7198,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z657,Z4804,Z657,Z657⟩,⟨(R u65 Z1689 65),Z5389,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2426,(R Z6256 u28 28),Z2426,Z2426⟩,⟨Z3428,(R Z7723 u88 88),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3758,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,(R (R Z4948 u78 78) u117 117),Z943,Z943⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z5579 u93 93),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6608,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4055 u78 78),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1174 71),(R (R Z5051 u78 78) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2093 57),Z5806,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2956 121),Z6895,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z551,Z4626,Z551,Z551⟩,⟨(R u84 Z1428 84),(R Z5303 u117 117),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2266 u36 36),(R Z6024 u116 116),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R Z3261 u111 111),(R Z7288 u116 116),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u71 Z736 71),Z4856,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1735 u36 36),(R Z5414 u117 117),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2500,Z6328,Z2500,Z2500⟩,⟨Z3503,(R (R Z7757 u28 28) u116 116),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3610,(R Z7831 u111 111),(R u1 Z12 1)⟩,⟨(R Z806 u78 78),(R Z4879 u117 117),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1788 u36 36),Z5482,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2570,Z6416,Z2570,Z2570⟩⟩,⟨⟨Z268,Z3821,Z268,Z268⟩,⟨Z1032,(R (R Z4978 u78 78) u93 93),Z1032,Z1032⟩,⟨Z1977,Z5753,Z1977,Z1977⟩,⟨Z2849,(R Z6692 u111 111),Z2849,Z2849⟩⟩,⟨⟨(R u65 Z431 65),(R Z4118 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1288,Z5215,Z1288,Z1288⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5832 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u57 Z3032 57),(R Z7032 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z585,(R Z4744 u78 78),Z585,Z585⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5331 u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2313,Z6116,Z2313,Z2313⟩,⟨Z3335,(R (R Z7578 u28 28) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3666,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),Z4897,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1849 100),(R Z5540 u93 93),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2625,(R Z6484 u111 111),Z2625,Z2625⟩⟩,⟨⟨(R u7 Z310 7),Z3863,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u30 Z1081 30),(R Z5019 u78 78),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2022 71),Z5773,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2884,Z6760,Z2884,Z2884⟩⟩,⟨⟨(R Z487 u78 78),Z4291,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1364 u28 28),Z5259,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2200,(R Z5859 u117 117),Z2200,Z2200⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7133 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z621,(R Z4785 u93 93),Z621,Z621⟩,⟨(R Z1605 u93 93),Z5373,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2402,Z6200,Z2402,Z2402⟩,⟨Z3382,(R Z7627 u111 111),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z905 84),(R Z4934 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1888,(R Z5563 u93 93),Z1888,Z1888⟩,⟨(R Z2662 u116 116),(R Z6552 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z332 71),Z3987,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),(R Z5039 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2069 100),Z5793,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z2940 57),(R (R Z6881 u111 111) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z525,(R Z4390 u93 93),Z525,Z525⟩,⟨Z1389,Z5283,Z1389,Z1389⟩,⟨Z2242,Z5972,Z2242,Z2242⟩,⟨(R u126 Z3204 126),Z7223,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z705,(R Z4817 u93 93),Z705,Z705⟩,⟨(R u65 Z1698 65),Z5394,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2461,Z6272,Z2461,Z2461⟩,⟨Z3441,(R Z7734 u28 28),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z141,Z3763,Z141,Z141⟩,⟨(R u84 Z948 84),(R (R Z4952 u78 78) u93 93),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1928,(R (R Z5583 u93 93) u117 117),Z1928,Z1928⟩,⟨(R u126 Z2813 126),(R Z6624 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4065 u78 78) u93 93),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1198,(R Z5055 u78 78),Z1198,Z1198⟩,⟨(R u121 Z2112 121),Z5810,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2960 121),(R Z6899 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z559,Z4667,Z559,Z559⟩,⟨(R u84 Z1435 84),(R Z5307 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u100 Z2270 100),Z6036,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 (R u96 Z3294 96) 126),(R Z7322 u28 28),(R u126 (R u96 Z3294 96) 126),(R u126 (R u96 Z3294 96) 126)⟩⟩,⟨⟨(R u71 Z748 71),Z4861,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1740 100),(R Z5423 u93 93),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2504 u111 111),Z6348,(R Z2504 u111 111),(R Z2504 u111 111)⟩,⟨Z3519,(R (R Z7763 u28 28) u111 111),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3633,(R Z7842 u116 116),(R u1 Z16 1)⟩,⟨(R u1 Z823 1),Z4884,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1792 100),Z5487,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6436,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z292,Z3827,Z292,Z292⟩,⟨Z1046,(R Z5007 u78 78),Z1046,Z1046⟩,⟨(R u7 Z1987 7),(R Z5757 u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2858,(R Z6708 u111 111),Z2858,Z2858⟩⟩,⟨⟨Z453,Z4221,Z453,Z453⟩,⟨Z1322,(R Z5224 u93 93),Z1322,Z1322⟩,⟨Z2175,Z5837,Z2175,Z2175⟩,⟨(R u121 Z3046 121),Z7049,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z593,(R Z4748 u78 78),Z593,Z593⟩,⟨Z1569,(R Z5335 u93 93),Z1569,Z1569⟩,⟨(R Z2342 u111 111),Z6148,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3351,(R Z7591 u28 28),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z882,Z4901,Z882,Z882⟩,⟨(R u100 Z1857 100),(R Z5545 u93 93),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2632,(R Z6500 u88 88),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z315 7),Z3875,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u30 Z1093 30),(R (R Z5025 u78 78) u117 117),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2046,(R Z5779 u117 117),Z2046,Z2046⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6783 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R Z491 u78 78),Z4306,(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1370,Z5263,Z1370,Z1370⟩,⟨Z2210,(R Z5863 u117 117),Z2210,Z2210⟩,⟨(R Z3119 u116 116),(R Z7155 u111 111),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R (R (R Z646 u69 69) u78 78) u93 93),Z4791,(R (R (R Z646 u69 69) u78 78) u93 93),(R (R (R Z646 u69 69) u78 78) u93 93)⟩,⟨(R u96 (R (R Z1654 u88 88) u94 94) 96),Z5379,(R u96 (R (R Z1654 u88 88) u94 94) 96),(R u96 (R (R Z1654 u88 88) u94 94) 96)⟩,⟨Z2409,(R Z6224 u111 111),Z2409,Z2409⟩,⟨Z3388,(R (R Z7650 u28 28) u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3729,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z915,(R (R Z4938 u78 78) u93 93),Z915,Z915⟩,⟨Z1897,(R Z5571 u93 93),Z1897,Z1897⟩,⟨Z2667,Z6572,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z336 7),Z4010,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),(R (R Z5043 u78 78) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2074 100),Z5797,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z2947 57),Z6887,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z541,(R Z4418 u93 93),Z541,Z541⟩,⟨Z1393,(R Z5288 u117 117),Z1393,Z1393⟩,⟨Z2248,(R Z5988 u88 88),Z2248,Z2248⟩,⟨Z3231,(R (R Z7254 u28 28) u111 111),Z3231,Z3231⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4822 u93 93) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),Z5400,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6288 u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3449,(R Z7742 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3780,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z998 84),(R Z4963 u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1951,Z5718,Z1951,Z1951⟩,⟨(R Z2821 u117 117),(R Z6644 u111 111),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z387,(R Z4079 u78 78),Z387,Z387⟩,⟨(R Z1206 u32 32),Z5198,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2121 121),Z5816,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2964 121),Z6926,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z571 u28 28),Z4698,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u30 Z1448 30),Z5311,(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨(R u100 Z2276 100),Z6052,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 Z3304 126),(R Z7392 u111 111),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z771,Z4865,Z771,Z771⟩,⟨Z1746,(R Z5428 u93 93),Z1746,Z1746⟩,⟨(R u57 Z2509 57),(R Z6364 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3545,(R (R Z7767 u28 28) u111 111),Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R Z7850 u111 111),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z4888,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1797 100),(R Z5499 u117 117),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R Z2608 u116 116),(R Z6452 u88 88),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z3833,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5011 u78 78),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u7 Z1995 7),Z5761,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2869,Z6716,Z2869,Z2869⟩⟩,⟨⟨Z462,Z4269,Z462,Z462⟩,⟨Z1338,(R Z5228 u93 93),Z1338,Z1338⟩,⟨Z2185,Z5846,Z2185,Z2185⟩,⟨(R u121 Z3056 121),(R Z7072 u28 28),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z598,(R Z4770 u93 93),Z598,Z598⟩,⟨(R Z1577 u32 32),(R Z5339 u93 93),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R Z2347 u111 111),Z6168,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3357,(R (R Z7595 u28 28) u116 116),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3694,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z894 84),(R (R Z4923 u78 78) u93 93),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1866 100),(R Z5550 u93 93),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2652,(R Z6516 u88 88),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z320 71),Z3883,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1121,(R Z5029 u78 78),Z1121,Z1121⟩,⟨(R Z2055 u36 36),(R Z5783 u117 117),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2912,(R Z6841 u28 28),Z2912,Z2912⟩⟩,⟨⟨Z499,Z4346,Z499,Z499⟩,⟨Z1376,Z5267,Z1376,Z1376⟩,⟨Z2230,Z5867,Z2230,Z2230⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7168 u116 116),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R (R Z651 u69 69) u93 93),Z4796,(R (R Z651 u69 69) u93 93),(R (R Z651 u69 69) u93 93)⟩,⟨Z1659,Z5383,Z1659,Z1659⟩,⟨Z2417,Z6240,Z2417,Z2417⟩,⟨Z3422,(R Z7686 u111 111),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3738,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z938 u20 20),(R Z4944 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1908,(R Z5575 u93 93),Z1908,Z1908⟩,⟨(R (R Z2689 u20 20) u36 36),Z6588,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u7 Z340 7),Z4042,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1167 71),(R (R Z5047 u78 78) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z5802,Z2083,Z2083⟩,⟨(R u121 Z2952 121),(R Z6891 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z546,Z4586,Z546,Z546⟩,⟨Z1424,Z5297,Z1424,Z1424⟩,⟨Z2255,Z6008,Z2255,Z2255⟩,⟨Z3255,(R Z7275 u111 111),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z722 7),Z4850,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1729,Z5407,Z1729,Z1729⟩,⟨Z2493,Z6304,Z2493,Z2493⟩,⟨Z3489,(R (R Z7752 u28 28) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3789,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R (R u84 Z1017 84) u88 88),(R (R Z4970 u78 78) u93 93),(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1965,Z5738,Z1965,Z1965⟩,⟨Z2828,Z6660,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z415 65),(R Z4095 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1239 57),Z5203,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z5821,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6980 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z576,Z4730,Z576,Z576⟩,⟨Z1458,Z5317,Z1458,Z1458⟩,⟨(R u100 Z2282 100),Z6068,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3318,(R (R Z7450 u28 28) u111 111),Z3318,Z3318⟩⟩,⟨⟨Z780,Z4869,Z780,Z780⟩,⟨(R u100 Z1753 100),Z5470,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2524 57),Z6388,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3551,(R Z7817 u116 116),Z3551,Z3551⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,(R Z7825 u116 116),(R u1 Z6 1)⟩,⟨(R u96 Z801 96),Z4874,(R u96 Z801 96),(R u96 Z801 96)⟩,⟨Z1763,Z5479,Z1763,Z1763⟩,⟨(R u121 Z2548 121),(R Z6408 u88 88),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3805,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R Z4975 u78 78) u93 93) u117 117),(R (R (R u84 Z1022 84) u88 88) u116 116),(R (R (R u84 Z1022 84) u88 88) u116 116)⟩,⟨Z1974,Z5745,Z1974,Z1974⟩,⟨Z2836,(R Z6680 u111 111),Z2836,Z2836⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4105 u78 78) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1271 121),Z5211,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5829,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u57 Z3022 57),(R (R Z6999 u28 28) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z581,(R Z4741 u78 78),Z581,Z581⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5326,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2291,Z6100,Z2291,Z2291⟩,⟨Z3323,(R (R Z7529 u28 28) u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3651,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),(R Z4894 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1845 100),(R Z5534 u93 93),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2619,Z6472,Z2619,Z2619⟩⟩,⟨⟨(R u7 Z305 7),Z3860,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1077,(R Z5016 u78 78),Z1077,Z1077⟩,⟨(R u71 Z2013 71),Z5769,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2876,Z6744,Z2876,Z2876⟩⟩,⟨⟨Z481,Z4286,Z481,Z481⟩,⟨Z1355,(R Z5233 u93 93),Z1355,Z1355⟩,⟨Z2194,Z5855,Z2194,Z2194⟩,⟨Z3069,(R (R Z7126 u88 88) u116 116),Z3069,Z3069⟩⟩,⟨⟨Z615,Z4777,Z615,Z615⟩,⟨(R u96 Z1586 96),Z5368,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨(R u126 Z2388 126),Z6188,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3376,(R Z7621 u116 116),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z902 84),(R Z4931 u78 78),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1871,(R Z5559 u93 93),Z1871,Z1871⟩,⟨Z2659,(R Z6536 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z329 71),(R Z3974 u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,(R Z5036 u78 78),Z1129,Z1129⟩,⟨Z2064,Z5790,Z2064,Z2064⟩,⟨(R (R Z2929 u88 88) u116 116),(R Z6872 u116 116),(R (R Z2929 u88 88) u116 116),(R (R Z2929 u88 88) u116 116)⟩⟩,⟨⟨Z519,Z4359,Z519,Z519⟩,⟨Z1385,Z5276,Z1385,Z1385⟩,⟨Z2239,Z5956,Z2239,Z2239⟩,⟨(R u126 Z3200 126),(R Z7200 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z663,Z4811,Z663,Z663⟩,⟨(R u65 Z1692 65),Z5390,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2427,Z6260,Z2427,Z2427⟩,⟨Z3430,(R (R Z7728 u88 88) u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3759,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z944 84),(R Z4949 u78 78),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z5580 u93 93),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6612,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4057 u78 78),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),(R (R Z5052 u78 78) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),(R Z5807 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2957 121),Z6896,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z553,(R Z4633 u117 117),Z553,Z553⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5304,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨(R Z2267 u36 36),Z6028,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u126 Z3291 126),(R (R Z7290 u111 111) u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4857,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1736 u36 36),Z5415,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2501 u111 111),Z6332,(R Z2501 u111 111),(R Z2501 u111 111)⟩,⟨Z3505,(R (R Z7760 u28 28) u111 111),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3613,(R Z7834 u111 111),(R u1 Z13 1)⟩,⟨Z811,Z4881,Z811,Z811⟩,⟨(R Z1789 u36 36),Z5483,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2576,Z6424,Z2576,Z2576⟩⟩,⟨⟨Z269,Z3823,Z269,Z269⟩,⟨Z1034,(R Z5002 u78 78),Z1034,Z1034⟩,⟨(R u7 Z1981 7),Z5754,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2850,(R Z6696 u116 116),Z2850,Z2850⟩⟩,⟨⟨Z436,Z4194,Z436,Z436⟩,⟨(R u30 Z1293 30),Z5217,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2164,(R Z5834 u117 117),Z2164,Z2164⟩,⟨(R u57 Z3033 57),(R (R Z7034 u111 111) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z588,(R Z4745 u78 78),Z588,Z588⟩,⟨Z1553,(R Z5332 u93 93),Z1553,Z1553⟩,⟨(R (R Z2316 u46 46) u61 61),Z6124,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3337,(R Z7588 u28 28),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3668,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z859,(R Z4898 u117 117),Z859,Z859⟩,⟨(R u100 Z1851 100),(R Z5541 u93 93),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨Z2626,(R Z6488 u116 116),Z2626,Z2626⟩⟩,⟨⟨(R u7 Z311 7),Z3864,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1082,(R Z5020 u78 78),Z1082,Z1082⟩,⟨(R Z2024 u111 111),Z5774,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z2885,(R Z6761 u111 111),Z2885,Z2885⟩⟩,⟨⟨(R Z488 u78 78),Z4294,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1365 u28 28),Z5260,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2204,Z5860,Z2204,Z2204⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7134 u28 28) u111 111),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z623,Z4788,Z623,Z623⟩,⟨(R u96 Z1638 96),Z5374,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2404,Z6208,Z2404,Z2404⟩,⟨Z3384,(R (R Z7630 u111 111) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z906 84),(R Z4935 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1893,(R Z5565 u93 93),Z1893,Z1893⟩,⟨(R Z2663 u116 116),(R Z6556 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z3990,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u7 Z1139 7),(R Z5040 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2070,Z5794,Z2070,Z2070⟩,⟨(R u57 Z2941 57),Z6884,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z529,(R Z4403 u93 93),Z529,Z529⟩,⟨Z1390,Z5284,Z1390,Z1390⟩,⟨Z2243,Z5976,Z2243,Z2243⟩,⟨(R u126 Z3207 126),(R Z7224 u111 111),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4818 u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),Z5396,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2463,Z6276,Z2463,Z2463⟩,⟨Z3443,(R Z7736 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3775,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z950 84),(R Z4957 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1931,(R Z5584 u93 93),Z1931,Z1931⟩,⟨(R u126 Z2815 126),Z6628,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4066 u78 78) u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1203 u20 20) u32 32),Z5193,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u121 Z2115 121),(R Z5813 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),Z6900,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z561,Z4670,Z561,Z561⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z5308 u117 117),(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨Z2271,Z6040,Z2271,Z2271⟩,⟨(R u126 Z3301 126),(R Z7358 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z754 u111 111),Z4862,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u100 Z1741 100),(R Z5424 u93 93),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2505 u111 111),Z6352,(R Z2505 u111 111),(R Z2505 u111 111)⟩,⟨Z3521,(R (R Z7764 u28 28) u116 116),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3635,(R Z7844 u116 116),(R u1 Z17 1)⟩,⟨(R u1 Z825 1),(R Z4885 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u100 Z1793 100),(R Z5490 u117 117),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6440 u111 111),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3828,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨Z1047,(R (R Z5008 u78 78) u117 117),Z1047,Z1047⟩,⟨(R u7 Z1990 7),Z5758,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2859,(R Z6712 u116 116),Z2859,Z2859⟩⟩,⟨⟨Z456,Z4249,Z456,Z456⟩,⟨Z1328,(R Z5225 u93 93),Z1328,Z1328⟩,⟨Z2177,Z5841,Z2177,Z2177⟩,⟨(R u121 Z3047 121),(R Z7050 u111 111),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z594,(R Z4749 u78 78),Z594,Z594⟩,⟨Z1571,(R (R Z5336 u93 93) u117 117),Z1571,Z1571⟩,⟨(R Z2344 u111 111),Z6152,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3352,(R Z7592 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z887 u20 20),Z4903,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1859 100),(R Z5546 u93 93),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2634,(R Z6504 u88 88),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z316 7),Z3880,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1108,(R Z5026 u78 78),Z1108,Z1108⟩,⟨(R Z2052 u36 36),Z5780,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z2900 u54 54) u64 64),Z6789,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R Z492 u78 78),Z4310,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1372,(R Z5264 u117 117),Z1372,Z1372⟩,⟨Z2212,(R Z5864 u117 117),Z2212,Z2212⟩,⟨Z3120,Z7158,Z3120,Z3120⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4792,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R u96 (R Z1655 u94 94) 96),Z5380,(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨Z2412,(R Z6228 u116 116),Z2412,Z2412⟩,⟨Z3390,(R Z7651 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3732,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z917,(R Z4941 u78 78),Z917,Z917⟩,⟨Z1898,(R Z5572 u93 93),Z1898,Z1898⟩,⟨Z2668,Z6576,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z337 7),Z4014,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R Z5044 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2075 100),(R Z5798 u117 117),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6888,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z543,Z4530,Z543,Z543⟩,⟨(R u96 Z1421 96),Z5290,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2249,(R Z5992 u28 28),Z2249,Z2249⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7255 u28 28) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4823 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1706,Z5402,Z1706,Z1706⟩,⟨(R (R Z2478 u46 46) u64 64),Z6292,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3469,(R Z7743 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3782,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z999 84),(R Z4965 u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1954,Z5731,Z1954,Z1954⟩,⟨Z2825,(R Z6648 u116 116),Z2825,Z2825⟩⟩,⟨⟨(R u1 Z389 1),(R Z4082 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1207 u20 20) u32 32),Z5199,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u121 Z2123 121),Z5817,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6928,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z572 u28 28),Z4699,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u30 Z1449 30),Z5312,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u100 Z2277 100),Z6056,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u126 (R u96 Z3305 96) 126),(R Z7393 u116 116),(R u126 (R u96 Z3305 96) 126),(R u126 (R u96 Z3305 96) 126)⟩⟩,⟨⟨Z773,Z4866,Z773,Z773⟩,⟨(R u100 Z1749 100),(R Z5430 u93 93),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2512 57),Z6368,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3546,(R (R Z7768 u28 28) u116 116),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3644,(R Z7851 u116 116),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),Z4889,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1799 100),Z5500,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2610 u116 116),(R Z6456 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3835,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R (R (R Z1073 u69 69) u93 93) u117 117),(R Z5012 u78 78),(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,⟨(R u7 Z1996 7),Z5765,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z2872 u117 117),(R Z6729 u116 116),(R Z2872 u117 117),(R Z2872 u117 117)⟩⟩,⟨⟨Z469,Z4271,Z469,Z469⟩,⟨(R Z1339 u94 94),(R Z5229 u93 93),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2186,Z5851,Z2186,Z2186⟩,⟨(R u121 Z3057 121),Z7078,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z599,Z4773,Z599,Z599⟩,⟨(R Z1578 u32 32),Z5363,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u126 Z2377 126),Z6172,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3359,(R Z7596 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z895,(R Z4926 u78 78),Z895,Z895⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5551 u93 93),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨Z2655,(R Z6520 u88 88),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z321 71),Z3884,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5030 u78 78),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨(R u100 Z2057 100),(R Z5784 u117 117),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R Z2925 u116 116),(R Z6844 u28 28),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨Z503,Z4350,Z503,Z503⟩,⟨Z1377,Z5268,Z1377,Z1377⟩,⟨Z2235,Z5868,Z2235,Z2235⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7178 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z653,Z4797,Z653,Z653⟩,⟨(R u1 Z1663 1),Z5384,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2418,Z6244,Z2418,Z2418⟩,⟨Z3424,(R (R Z7693 u28 28) u88 88),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3739,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z940 u20 20),(R Z4945 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1919 u69 69),(R Z5576 u93 93),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2735,(R Z6592 u111 111),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z341 7),Z4046,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1169 71),(R Z5048 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),(R Z5803 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2953 121),Z6892,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z547,Z4590,Z547,Z547⟩,⟨(R u96 (R u84 Z1425 84) 96),Z5298,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2258,Z6012,Z2258,Z2258⟩,⟨(R Z3258 u111 111),(R Z7281 u116 116),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u7 Z723 7),Z4852,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1732,Z5409,Z1732,Z1732⟩,⟨Z2495,(R Z6308 u88 88),Z2495,Z2495⟩,⟨Z3498,(R Z7753 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3799,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R Z4971 u78 78) u93 93),(R (R (R u84 Z1018 84) u88 88) u116 116),(R (R (R u84 Z1018 84) u88 88) u116 116)⟩,⟨Z1968,Z5740,Z1968,Z1968⟩,⟨Z2829,(R Z6664 u111 111),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z418 65),(R Z4097 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1244 57),Z5205,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2136,Z5823,Z2136,Z2136⟩,⟨Z3018,(R Z6993 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z577,(R Z4734 u78 78),Z577,Z577⟩,⟨Z1461,Z5318,Z1461,Z1461⟩,⟨(R u100 Z2283 100),Z6076,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3319,(R (R Z7451 u28 28) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z782 u32 32),Z4870,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R u100 Z1754 100),Z5471,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2535 121),(R Z6392 u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3564,Z7818,Z3564,Z3564⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3608,(R Z7827 u111 111),(R u1 Z7 1)⟩,⟨(R u96 Z803 96),Z4875,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1765,Z5480,Z1765,Z1765⟩,⟨(R Z2556 u117 117),(R Z6410 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z247,Z3806,Z247,Z247⟩,⟨Z1023,(R (R Z4976 u78 78) u93 93),Z1023,Z1023⟩,⟨Z1975,(R Z5748 u117 117),Z1975,Z1975⟩,⟨Z2839,(R Z6684 u116 116),Z2839,Z2839⟩⟩,⟨⟨(R u65 Z428 65),(R Z4110 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),Z5213,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2160 u58 58),Z5830,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u57 Z3029 57),(R Z7000 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z582,(R Z4742 u78 78),Z582,Z582⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5329 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2295,Z6108,Z2295,Z2295⟩,⟨Z3326,(R Z7562 u116 116),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3661,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),Z4895,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u100 Z1846 100),(R Z5536 u93 93),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2620,Z6476,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z306 7),Z3861,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u30 Z1078 30),(R (R Z5017 u78 78) u117 117),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2016 71),Z5771,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2877 u117 117),(R Z6746 u116 116),(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨Z482,Z4289,Z482,Z482⟩,⟨Z1358,(R Z5234 u93 93),Z1358,Z1358⟩,⟨Z2196,Z5856,Z2196,Z2196⟩,⟨Z3071,(R Z7128 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z618,Z4782,Z618,Z618⟩,⟨(R u96 Z1588 96),Z5370,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u126 Z2391 126),(R Z6192 u88 88),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3378,Z7622,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3715,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z903 84),(R Z4932 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1879,(R Z5561 u93 93),Z1879,Z1879⟩,⟨(R Z2660 u116 116),(R Z6544 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z330 71),Z3985,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R Z5037 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2067 100),Z5791,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R (R Z2930 u88 88) u116 116),(R Z6876 u116 116),(R (R Z2930 u88 88) u116 116),(R (R Z2930 u88 88) u116 116)⟩⟩,⟨⟨Z522,Z4366,Z522,Z522⟩,⟨Z1386,Z5278,Z1386,Z1386⟩,⟨(R Z2240 u111 111),Z5964,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u126 Z3201 126),(R Z7217 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4815 u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1694 65),Z5391,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z6264,Z2454,Z2454⟩,⟨Z3437,(R Z7729 u88 88),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3760,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z945 84),(R Z4950 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1924,(R (R Z5581 u93 93) u117 117),Z1924,Z1924⟩,⟨(R u126 Z2809 126),Z6616,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4058 u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1177 u88 88),(R (R Z5053 u78 78) u117 117),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u57 Z2097 57),Z5808,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2958 121),Z6897,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z555,Z4642,Z555,Z555⟩,⟨(R u96 Z1432 96),Z5305,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2268 u36 36),Z6030,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u126 Z3292 126),(R Z7292 u116 116),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4859,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1738 u36 36),Z5416,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2502 u111 111),(R Z6340 u111 111),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3506,(R (R Z7761 u28 28) u116 116),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3620,(R Z7835 u116 116),(R u1 Z14 1)⟩,⟨(R u1 Z814 1),Z4882,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1790 u36 36),(R Z5484 u117 117),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6428,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z270,Z3824,Z270,Z270⟩,⟨Z1038,(R Z5005 u78 78),Z1038,Z1038⟩,⟨(R u7 Z1984 7),Z5755,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2856,Z6700,Z2856,Z2856⟩⟩,⟨⟨Z440,(R Z4197 u93 93),Z440,Z440⟩,⟨(R u30 Z1305 30),(R Z5218 u117 117),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2166,Z5835,Z2166,Z2166⟩,⟨(R u57 Z3034 57),(R Z7035 u111 111),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z589,(R Z4746 u78 78),Z589,Z589⟩,⟨Z1566,(R Z5333 u93 93),Z1566,Z1566⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6128 u88 88),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3339,(R Z7589 u28 28),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3670,Z35,Z35⟩,⟨Z864,(R Z4899 u117 117),Z864,Z864⟩,⟨(R u100 Z1853 100),(R Z5542 u93 93),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2629,Z6492,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z313 7),Z3866,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u30 Z1087 30),(R Z5022 u78 78),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2030,Z5776,Z2030,Z2030⟩,⟨Z2888,Z6764,Z2888,Z2888⟩⟩,⟨⟨(R Z489 u78 78),(R Z4298 u117 117),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R Z1366 u28 28),Z5261,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2206,Z5861,Z2206,Z2206⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7135 u28 28) u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z625,Z4789,Z625,Z625⟩,⟨(R u96 Z1642 96),Z5376,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2407,Z6212,Z2407,Z2407⟩,⟨Z3385,(R Z7648 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3725,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z907,(R Z4936 u78 78),Z907,Z907⟩,⟨Z1894,(R Z5566 u93 93),Z1894,Z1894⟩,⟨(R Z2664 u116 116),(R (R Z6560 u28 28) u111 111),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z334,(R Z3994 u93 93),Z334,Z334⟩,⟨(R u7 Z1141 7),(R Z5041 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2072,Z5795,Z2072,Z2072⟩,⟨(R u57 Z2945 57),Z6885,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z535,(R (R Z4406 u93 93) u117 117),Z535,Z535⟩,⟨Z1391,Z5286,Z1391,Z1391⟩,⟨Z2245,Z5980,Z2245,Z2245⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7244 u88 88),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4820 u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),Z5397,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2472,Z6280,Z2472,Z2472⟩,⟨Z3446,(R Z7737 u28 28),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3776,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u84 Z952 84),(R Z4959 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1937,(R Z5585 u93 93),Z1937,Z1937⟩,⟨(R u126 Z2816 126),Z6632,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4067 u78 78) u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z5194 u93 93),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u121 Z2117 121),Z5814,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),(R Z6907 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z564,Z4674,Z564,Z564⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z5309 u117 117),(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨Z2272,Z6044,Z2272,Z2272⟩,⟨(R u126 Z3302 126),(R (R Z7359 u28 28) u111 111),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z758,Z4863,Z758,Z758⟩,⟨Z1743,(R Z5425 u93 93),Z1743,Z1743⟩,⟨Z2506,Z6356,Z2506,Z2506⟩,⟨Z3522,(R Z7765 u28 28),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3637,Z7845,(R u1 Z18 1)⟩,⟨(R u1 Z827 1),Z4886,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1794 100),Z5494,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2605,(R Z6444 u116 116),Z2605,Z2605⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3829,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨Z1049,(R Z5009 u78 78),Z1049,Z1049⟩,⟨(R u7 Z1992 7),Z5759,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2860,Z6713,Z2860,Z2860⟩⟩,⟨⟨Z459,Z4254,Z459,Z459⟩,⟨(R Z1336 u94 94),(R Z5226 u93 93),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2180,Z5842,Z2180,Z2180⟩,⟨(R u121 Z3048 121),Z7064,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z596,(R Z4750 u78 78),Z596,Z596⟩,⟨Z1572,(R Z5337 u93 93),Z1572,Z1572⟩,⟨(R Z2345 u111 111),(R Z6160 u111 111),(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3353,(R Z7593 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z891 84),(R Z4921 u78 78),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1862 100),(R Z5548 u93 93),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2635,(R Z6508 u88 88),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z317 7),Z3881,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1109,(R Z5027 u78 78),Z1109,Z1109⟩,⟨(R Z2053 u36 36),Z5781,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z6808 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z493,Z4330,Z493,Z493⟩,⟨Z1373,Z5265,Z1373,Z1373⟩,⟨Z2213,(R Z5865 u117 117),Z2213,Z2213⟩,⟨(R Z3121 u116 116),Z7166,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R (R (R Z649 u69 69) u78 78) u93 93),Z4793,(R (R (R Z649 u69 69) u78 78) u93 93),(R (R (R Z649 u69 69) u78 78) u93 93)⟩,⟨(R u96 (R (R Z1656 u88 88) u94 94) 96),Z5381,(R u96 (R (R Z1656 u88 88) u94 94) 96),(R u96 (R (R Z1656 u88 88) u94 94) 96)⟩,⟨Z2413,Z6232,Z2413,Z2413⟩,⟨Z3413,(R Z7665 u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z87,Z3735,Z87,Z87⟩,⟨Z932,(R Z4942 u78 78),Z932,Z932⟩,⟨Z1899,(R (R Z5573 u93 93) u117 117),Z1899,Z1899⟩,⟨Z2671,Z6580,Z2671,Z2671⟩⟩,⟨⟨(R u7 Z338 7),Z4030,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),(R Z5045 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2076,Z5799,Z2076,Z2076⟩,⟨(R u121 Z2949 121),Z6889,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z544,Z4554,Z544,Z544⟩,⟨(R u84 Z1422 84),Z5293,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2252,Z5996,Z2252,Z2252⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7263 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4824 u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1712,Z5403,Z1712,Z1712⟩,⟨(R Z2479 u64 64),Z6296,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3471,(R (R Z7746 u28 28) u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3786,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z1004 84),(R (R Z4968 u78 78) u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1957,Z5732,Z1957,Z1957⟩,⟨Z2826,Z6652,Z2826,Z2826⟩⟩,⟨⟨(R u1 Z392 1),(R Z4093 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1208 u20 20) u32 32),Z5201,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u121 Z2125 121),Z5818,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6942,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z573,(R Z4709 u117 117),Z573,Z573⟩,⟨(R u30 Z1450 30),(R Z5313 u93 93),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R u100 Z2279 100),(R Z6060 u88 88),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u126 (R u96 Z3306 96) 126),(R (R Z7395 u111 111) u116 116),(R u126 (R u96 Z3306 96) 126),(R u126 (R u96 Z3306 96) 126)⟩⟩,⟨⟨Z776,Z4867,Z776,Z776⟩,⟨(R u100 Z1750 100),Z5456,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2516 57),Z6380,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3547,(R Z7792 u116 116),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3645,(R (R Z7852 u111 111) u116 116),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),(R Z4890 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,Z5502,Z1805,Z1805⟩,⟨Z2611,Z6460,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z302 7),Z3854,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5013 u78 78),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨(R u7 Z1997 7),Z5766,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z2873 u117 117),Z6732,(R Z2873 u117 117),(R Z2873 u117 117)⟩⟩,⟨⟨Z470,Z4274,Z470,Z470⟩,⟨(R Z1340 u94 94),(R Z5230 u93 93),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2187,Z5852,Z2187,Z2187⟩,⟨(R u121 Z3058 121),(R Z7097 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z605,Z4774,Z605,Z605⟩,⟨Z1579,Z5364,Z1579,Z1579⟩,⟨(R u126 Z2380 126),Z6176,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3372,Z7612,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z897,(R Z4927 u78 78),Z897,Z897⟩,⟨(R (R u100 Z1868 100) u116 116),(R (R Z5555 u93 93) u117 117),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨Z2656,(R (R Z6524 u88 88) u111 111),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z322 71),Z3885,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5031 u78 78),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2059,(R Z5785 u117 117),Z2059,Z2059⟩,⟨(R (R Z2926 u88 88) u116 116),(R (R Z6845 u28 28) u111 111),(R (R Z2926 u88 88) u116 116),(R (R Z2926 u88 88) u116 116)⟩⟩,⟨⟨Z514,(R Z4354 u117 117),Z514,Z514⟩,⟨Z1378,Z5270,Z1378,Z1378⟩,⟨(R Z2236 u111 111),(R Z5869 u117 117),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u126 Z3195 126),Z7187,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z654,Z4798,Z654,Z654⟩,⟨(R u1 Z1666 1),Z5385,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2423,Z6248,Z2423,Z2423⟩,⟨Z3425,(R (R (R Z7695 u28 28) u88 88) u116 116),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3754,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z941 u20 20),(R Z4946 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R Z5577 u93 93) u117 117),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨Z2738,(R Z6596 u116 116),Z2738,Z2738⟩⟩,⟨⟨(R u7 Z342 7),(R Z4053 u78 78),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R Z5049 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),Z5804,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2954 121),Z6893,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z548,Z4614,Z548,Z548⟩,⟨(R u96 Z1426 96),Z5301,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2261,Z6016,Z2261,Z2261⟩,⟨Z3259,(R Z7285 u116 116),Z3259,Z3259⟩⟩,⟨⟨(R u7 Z725 7),Z4854,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1733 u36 36),Z5410,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨Z2498,Z6316,Z2498,Z2498⟩,⟨Z3500,(R Z7754 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3800,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R Z4972 u78 78) u93 93),(R (R (R u84 Z1019 84) u88 88) u116 116),(R (R (R u84 Z1019 84) u88 88) u116 116)⟩,⟨Z1971,Z5741,Z1971,Z1971⟩,⟨Z2830,(R Z6668 u116 116),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z421 65),(R Z4098 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1248 57),Z5206,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2145,Z5826,Z2145,Z2145⟩,⟨(R u57 Z3019 57),(R Z6995 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z578,(R Z4735 u78 78),Z578,Z578⟩,⟨Z1464,Z5321,Z1464,Z1464⟩,⟨(R u100 Z2285 100),Z6080,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3320,(R Z7477 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R Z783 u32 32),Z4871,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1755,Z5475,Z1755,Z1755⟩,⟨(R u121 Z2541 121),(R Z6396 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3568,(R Z7820 u111 111),Z3568,Z3568⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37892 ok37892)
