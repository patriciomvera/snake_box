import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s37514 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408241) (lf 8191102048734865047574) (lf 90117)) (node (lf 55528894341157) (lf 139646433230859) (lf 999903583229689918) (lf 55528894341157)) (node (lf 12027736546106338197510) (lf 105559156588596) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110621361574202983892762670) (lf 999907976779907142) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 106507) (lf 100064886702108) (lf 7453376403172240179226) (lf 106507)) (node (lf 95119165653132) (lf 837753098675372056) (lf 95119165653132) (lf 95119165653132)) (node (lf 7449862223) (lf 100061598629942) (lf 7449862223) (lf 7449862223)) (node (lf 1144050661371723958) (lf 828759097586614280) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 1812111379) (lf 126453166161972) (lf 7969741127546529169444) (lf 1812111379)) (node (lf 11437512780695877238806) (lf 136347495333916) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825498701915) (lf 1026926274868248640) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195157) (lf 999887087602483212) (lf 3195157) (lf 3195157))) (node (node (lf 7969822190145161560200) (lf 1035933476472012864) (lf 8781505954281794551846) (lf 7969822190145161560200)) (node (lf 106115691405487) (lf 8412535047308448284716) (lf 106115691405487) (lf 106115691405487)) (node (lf 13208400242012120989734) (lf 1117019159478976598) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3473729) (lf 7231871355800711905300) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1204359) (lf 3506553) (lf 999900282413105174) (lf 1204359)) (node (lf 127005875364007) (lf 1117021359777448042) (lf 1071967774337515594) (lf 127005875364007)) (node (lf 14564335813) (lf 125351037157428) (lf 14564335813) (lf 14564335813)) (node (lf 7449747505) (lf 7231790284410349322248) (lf 7449747505) (lf 7449747505))) (node (node (lf 95117487743109) (lf 128649974218763) (lf 792724804620124198) (lf 95117487743109)) (node (lf 16040468655) (lf 83568655695896) (lf 16040468655) (lf 16040468655)) (node (lf 5436448785) (lf 1116992771199860790) (lf 5436448785) (lf 5436448785)) (node (lf 1007723) (lf 7674728314962298044424) (lf 1007723) (lf 1007723))) (node (node (lf 83417800140907063963435012) (lf 100064618561590) (lf 8781442902787499622436) (lf 83417800140907063963435012)) (node (lf 9076653869361651925158) (lf 105559156588572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17047478430) (lf 1026926274868412480) (lf 17047478430) (lf 17047478430)) (node (lf 3375389) (lf 1044931879968833548) (lf 3375389) (lf 3375389))) (node (node (lf 1302559) (lf 136348502523980) (lf 7969786166841337839658) (lf 1302559)) (node (lf 9371810785588751483038) (lf 94564443062316) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 9076870068535266394310) (lf 1144040757645852762) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244363) (lf 7453340371076686266388) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483134469) (lf 3506559) (lf 8781650060673777647638) (lf 2483134469)) (node (lf 32438613270563) (lf 774702702281457688) (lf 8191264200311683235902) (lf 32438613270563)) (node (lf 1663051) (lf 1035953265466703924) (lf 1663051) (lf 1663051)) (node (lf 1007667) (lf 720660611901636616) (lf 1007667) (lf 1007667))) (node (node (lf 1433745) (lf 94563771711499) (lf 107764488863812) (lf 1433745)) (node (lf 4362477585) (lf 1035911484024766488) (lf 4362477585) (lf 4362477585)) (node (lf 52232775721031) (lf 9150449853951027707962) (lf 52232775721031) (lf 52232775721031)) (node (lf 140204243140798) (lf 6272559594774731063308) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 100615582834835) (lf 1144014369970962486) (lf 8191264186018032074788) (lf 100615582834835)) (node (lf 34638576115755) (lf 6443188252) (lf 34638576115755) (lf 34638576115755)) (node (lf 7181459523) (lf 136347495645260) (lf 7181459523) (lf 7181459523)) (node (lf 3260715) (lf 1071984264059142156) (lf 3260715) (lf 3260715))) (node (node (lf 14966841503) (lf 136347495612423) (lf 7969930282029413957674) (lf 14966841503)) (node (lf 1597507) (lf 1026915279752134700) (lf 1597507) (lf 1597507)) (node (lf 109412288176133265261609002) (lf 9150639028225121796196) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3440987) (lf 6051225692985136201750) (lf 3440987) (lf 3440987)))) (node (node (node (lf 73735) (lf 83568923705355) (lf 6493992588950267789338) (lf 73735)) (node (lf 1417261) (lf 1026904284635496472) (lf 8191327255104513048646) (lf 1417261)) (node (lf 59928820162629) (lf 9150422830154240180278) (lf 59928820162629) (lf 59928820162629)) (node (lf 8523817079) (lf 7305649318299359805448) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288473609) (lf 105562176487476) (lf 936857584882286662) (lf 3288473609)) (node (lf 12282388627) (lf 9371999915328597213208) (lf 12282388627) (lf 12282388627)) (node (lf 1549304248486510616) (lf 1026922976333479994) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 3227913) (lf 7674521151578461880332) (lf 3227913) (lf 3227913))) (node (node (lf 88520954929289) (lf 1053944576715079738) (lf 1044931881713664038) (lf 88520954929289)) (node (lf 1564735) (lf 819749693805723692) (lf 1564735) (lf 1564735)) (node (lf 13134604257418382180388) (lf 1144050653250650188) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3473719) (lf 891800697082265620) (lf 3473719) (lf 3473719))) (node (node (lf 11208532131) (lf 136347495645191) (lf 8191246178216592326704) (lf 11208532131)) (node (lf 55530505150469) (lf 1026920777309929524) (lf 55530505150469) (lf 55530505150469)) (node (lf 893029) (lf 765696606900404250) (lf 893029) (lf 893029)) (node (lf 3457381) (lf 1071944682311630870) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 155659) (lf 3506545) (lf 828759098526138390) (lf 155659)) (node (lf 125355869642914) (lf 1053967666190827620) (lf 972885284000301124) (lf 125355869642914)) (node (lf 15503777987) (lf 1053947873035026484) (lf 15503777987) (lf 15503777987)) (node (lf 140203773485263) (lf 1071978764957499486) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1155211) (lf 5100503051) (lf 8191264180520473935898) (lf 1155211)) (node (lf 3288719399) (lf 8412553050711841521688) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 1053942375477067830) (lf 16040730831) (lf 16040730831)) (node (lf 1693419988264583256) (lf 8191147077034557440008) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013707411) (lf 139646432870411) (lf 7453250307880231714852) (lf 12013707411)) (node (lf 101717107957911) (lf 100061329932316) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825498701903) (lf 1144019866924712000) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211543) (lf 7453223273088327909388) (lf 3211543) (lf 3211543))) (node (node (lf 50031738740763) (lf 1144019867529101376) (lf 8191246172719034187814) (lf 50031738740763)) (node (lf 140200686117047) (lf 837764094731173932) (lf 140200686117047) (lf 140200686117047)) (node (lf 135805726957799) (lf 1144050653250650198) (lf 135805726957799) (lf 135805726957799)) (node (lf 3178821) (lf 7969741118750436147220) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 3375485) (lf 7453340372176197894166) (lf 1335435)) (node (lf 1035927981531652230) (lf 1144050654123114616) (lf 1071971072872398928) (lf 1035927981531652230)) (node (lf 14564237449) (lf 139646433148980) (lf 14564237449) (lf 14564237449)) (node (lf 202317522141232) (lf 8191020976244990836744) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 94567463469188) (lf 136348770959388) (lf 999890387479543846) (lf 94567463469188)) (node (lf 12819226791) (lf 1053925882802569240) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 9150611981338590085174) (lf 6107619411) (lf 6107619411)) (node (lf 208915397509228) (lf 8191264170624869285896) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 83572884127876) (lf 100062001020939) (lf 999900283352629284) (lf 83572884127876)) (node (lf 9076653868811560468630) (lf 1144019866924613660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690018385) (lf 9150611986836148224064) (lf 53332690018385) (lf 53332690018385)) (node (lf 3490077) (lf 972878683977744396) (lf 3490077) (lf 3490077))) (node (node (lf 4228112407) (lf 9060434006) (lf 999900283755282474) (lf 4228112407)) (node (lf 175926223028272) (lf 1116987273641558060) (lf 175926223028272) (lf 175926223028272)) (node (lf 9076870068535266164902) (lf 1035953265466703968) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490125) (lf 8191246162823429537812) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630814725) (lf 9060483083) (lf 765699907918315546) (lf 4630814725)) (node (lf 90068884532267570048622602) (lf 8412490000317058220056) (lf 8191327250706466537534) (lf 90068884532267570048622602)) (node (lf 99739700883462732043010058) (lf 1053968763756265524) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 111830139851395718072385586) (lf 738678308946083848) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1695883) (lf 94567060471852) (lf 118759605141592) (lf 1695883)) (node (lf 105564995961004) (lf 1026904284635856920) (lf 105564995961004) (lf 105564995961004)) (node (lf 52232641470487) (lf 1026922976333365306) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195139) (lf 7231790286609372577804) (lf 3195139) (lf 3195139))) (node (node (lf 819742003801809030) (lf 102259682131979) (lf 8781623046772594769956) (lf 819742003801809030)) (node (lf 11585104751532957909018) (lf 136347495645212) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15369789635) (lf 128649974775884) (lf 15369789635) (lf 15369789635)) (node (lf 3440941) (lf 6124994653782087483412) (lf 3440941) (lf 3440941))) (node (node (lf 864779649745617040) (lf 139647037456470) (lf 909828291610361904) (lf 864779649745617040)) (node (lf 13356277955) (lf 9150611975841031946284) (lf 13356277955) (lf 13356277955)) (node (lf 131407411962027) (lf 9372063008604333998182) (lf 131407411962027) (lf 131407411962027)) (node (lf 3277151) (lf 1044919786011836438) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122439) (lf 1026904286984699928) (lf 7305658335394219212826) (lf 1122439)) (node (lf 59926403964941) (lf 1143997876691959832) (lf 1071984267951456326) (lf 59926403964941)) (node (lf 12249124496039062568972) (lf 864791190456238134) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523800679) (lf 1044925282630533128) (lf 8523800679) (lf 8523800679))) (node (node (lf 9731940489) (lf 5771788295) (lf 999910178688843850) (lf 9731940489)) (node (lf 1387172460461703204) (lf 94564040146972) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 16711884953) (lf 1144016568389943354) (lf 16711884953) (lf 16711884953)) (node (lf 3195149) (lf 7453178237092054122508) (lf 3195149) (lf 3195149))) (node (node (lf 88520954912905) (lf 1144016568389681163) (lf 891813892429758502) (lf 88520954912905)) (node (lf 35738356211759) (lf 94563771777068) (lf 35738356211759) (lf 35738356211759)) (node (lf 127558718603428) (lf 128649974726742) (lf 127558718603428) (lf 127558718603428)) (node (lf 3440955) (lf 999887088139354132) (lf 3440955) (lf 3440955))) (node (node (lf 11476983971) (lf 139647037456474) (lf 8191264192615101841456) (lf 11476983971)) (node (lf 1614019) (lf 1144014369366392884) (lf 1614019) (lf 1614019)) (node (lf 7315693613) (lf 118757994225752) (lf 7315693613) (lf 7315693613)) (node (lf 3424615) (lf 7453223278585886048278) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548883) (lf 3424627) (lf 7969786155846221561878) (lf 548883)) (node (lf 125355869642884) (lf 1144039658738401380) (lf 936857586492899398) (lf 125355869642884)) (node (lf 15637995717) (lf 6443073588) (lf 15637995717) (lf 15637995717)) (node (lf 1144045712696983758) (lf 7231754255613330292744) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1155085) (lf 9328836636) (lf 765702107344224292) (lf 1155085)) (node (lf 4228243499) (lf 864774696439644184) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 1026920777310224438) (lf 14966972615) (lf 14966972615)) (node (lf 136905775325369) (lf 936849886690279432) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14161207443) (lf 864791193073483830) (lf 7010555471708161441828) (lf 14161207443)) (node (lf 101717107859607) (lf 1053942375476805660) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364451407) (lf 1116998268757917760) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326231) (lf 7453232280287582666764) (lf 3326231) (lf 3326231))) (node (node (lf 86871821664394) (lf 9328869452) (lf 1044946175365038118) (lf 86871821664394)) (node (lf 105015911309471) (lf 864785691555921964) (lf 105015911309471) (lf 105015911309471)) (node (lf 135805324288167) (lf 136347495694426) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162439) (lf 828759098391920660) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 3473789) (lf 7674728322658879438870) (lf 1597603)) (node (lf 3288653833) (lf 837753097467166744) (lf 1071978769453793374) (lf 3288653833)) (node (lf 15638077577) (lf 128649974726708) (lf 15638077577) (lf 15638077577)) (node (lf 958547) (lf 6051207670890045292552) (lf 958547) (lf 958547))) (node (node (lf 385035) (lf 94561490010123) (lf 882802294725836848) (lf 385035)) (node (lf 3288719405) (lf 83569326866456) (lf 3288719405) (lf 3288719405)) (node (lf 14564352197) (lf 9371999931821271629878) (lf 14564352197) (lf 14564352197)) (node (lf 14093884496544902529086) (lf 8191327221019652587528) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 47832447000599) (lf 1026920779927552054) (lf 8191210142822503530532) (lf 47832447000599)) (node (lf 136902151184537) (lf 128649974611996) (lf 136902151184537) (lf 136902151184537)) (node (lf 1585320401457315920) (lf 125351037157452) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309863) (lf 7453340366678639755276) (lf 3309863) (lf 3309863))) (node (node (lf 10805829783) (lf 9328918614) (lf 8781532978078582079530) (lf 10805829783)) (node (lf 106115691389105) (lf 1035922479141011500) (lf 106115691389105) (lf 106115691389105)) (node (lf 16712016103) (lf 1053968763756265568) (lf 16712016103) (lf 16712016103)) (node (lf 3359063) (lf 8781559987581718446100) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221568645) (lf 83571943833624) (lf 882793498230161434) (lf 13221568645)) (node (lf 102815948431523) (lf 9371720692151699734552) (lf 8781541999571487998020) (lf 102815948431523)) (node (lf 113263322349706) (lf 1144042956669141044) (lf 113263322349706) (lf 113263322349706)) (node (lf 1859795) (lf 101165808287752) (lf 1859795) (lf 1859795))) (node (node (lf 1433759) (lf 1116987274916986924) (lf 909831589071503422) (lf 1433759)) (node (lf 105564995944592) (lf 1143997876692320280) (lf 105564995944592) (lf 105564995944592)) (node (lf 103367511432038939215151174) (lf 1144016568389828666) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3350935) (lf 7969660049559096819724) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346069) (lf 102263641817146) (lf 7453250308979743342630) (lf 48929945346069)) (node (lf 105015911276715) (lf 128649974775836) (lf 105015911276715) (lf 105015911276715)) (node (lf 15504007331) (lf 1053967664244621388) (lf 15504007331) (lf 15504007331)) (node (lf 3391797) (lf 7453178241490100633620) (lf 3391797) (lf 3391797))) (node (node (lf 864779649745617040) (lf 9328918618) (lf 7453340386469849055280) (lf 864779649745617040)) (node (lf 13624729795) (lf 9371999926323713490988) (lf 13624729795) (lf 13624729795)) (node (lf 130857656139946) (lf 747674511809495052) (lf 130857656139946) (lf 130857656139946)) (node (lf 3408225) (lf 101165808402454) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 1116976279800709144) (lf 7453250302382673575962) (lf 1122313)) (node (lf 11068532857727317475340) (lf 819738700836945944) (lf 1044953874765119568) (lf 11068532857727317475340)) (node (lf 5436465223) (lf 100061330112566) (lf 5436465223) (lf 5436465223)) (node (lf 7986798647) (lf 7305658325498614562824) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715081) (lf 9060433972) (lf 999917875270238296) (lf 10805715081)) (node (lf 1499191) (lf 100059182432284) (lf 1499191) (lf 1499191)) (node (lf 12765696389844703002698) (lf 1144016568389992506) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3162383) (lf 792721504743063564) (lf 3162383) (lf 3162383))) (node (node (lf 101715631349897) (lf 105558888153099) (lf 999900283486847014) (lf 101715631349897)) (node (lf 69823350956063) (lf 1035922479140732972) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892455) (lf 126450683084886) (lf 1892455) (lf 1892455)) (node (lf 3211583) (lf 7231862348601457147924) (lf 3211583) (lf 3211583))) (node (node (lf 15235113123) (lf 126452897726560) (lf 8191327243009885143088) (lf 15235113123)) (node (lf 1613957) (lf 102261024309300) (lf 1613957) (lf 1613957)) (node (lf 8523735147) (lf 101166076616740) (lf 8523735147) (lf 8523735147)) (node (lf 3391851) (lf 1044925283570057238) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 891813891356016662) (lf 1138821)) (node (lf 6912598055) (lf 1117019160754192486) (lf 1071965575314260038) (lf 6912598055)) (node (lf 14027382921) (lf 136347495530548) (lf 14027382921) (lf 14027382921)) (node (lf 1144045712428351662) (lf 720657313366704136) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 42334217805837) (lf 6442680331) (lf 909817295420342308) (lf 42334217805837)) (node (lf 7449600047) (lf 8486367048604578218008) (lf 7449600047) (lf 7449600047)) (node (lf 5436465229) (lf 1144014369366687798) (lf 5436465229) (lf 5436465229)) (node (lf 136905708208312) (lf 7305766411889671651336) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1220629) (lf 100064886882358) (lf 7674638258362913259556) (lf 1220629)) (node (lf 105015642742935) (lf 102259682131996) (lf 105015642742935) (lf 105015642742935)) (node (lf 105785658228184424395685918) (lf 1035933474257322048) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244315) (lf 1044928581433901068) (lf 3244315) (lf 3244315))) (node (node (lf 156132597514260) (lf 125353654517836) (lf 1044957170481479718) (lf 156132597514260)) (node (lf 140200551833759) (lf 8412580083304722071596) (lf 140200551833759) (lf 140200551833759)) (node (lf 127008828350631) (lf 1117018059967332442) (lf 127008828350631) (lf 127008828350631)) (node (lf 3293511) (lf 855785094202769428) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 3383707) (lf 8781559988681230073878) (lf 1409359877)) (node (lf 162730942447624) (lf 1026904284635299864) (lf 8191246185913173721150) (lf 162730942447624)) (node (lf 1044949476048404616) (lf 126450683084852) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 974931) (lf 7453160220494521352200) (lf 974931) (lf 974931))) (node (node (lf 81605370723245044590002182) (lf 837764098019508268) (lf 972874287273410608) (lf 81605370723245044590002182)) (node (lf 4362477613) (lf 1116976278525362200) (lf 4362477613) (lf 4362477613)) (node (lf 1777813) (lf 864793389076840506) (lf 1777813) (lf 1777813)) (node (lf 140204310257855) (lf 5682263784414951669772) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 84023517438318590189256710) (lf 1053942375476805643) (lf 8191246171619522560036) (lf 84023517438318590189256710)) (node (lf 136351858475160) (lf 125351037157404) (lf 136351858475160) (lf 136351858475160)) (node (lf 7181475939) (lf 6443188300) (lf 7181475939) (lf 7181475939)) (node (lf 3522857) (lf 1044946173620207628) (lf 3522857) (lf 3522857))) (node (node (lf 12819095707) (lf 126452897726550) (lf 7969903260431649685546) (lf 12819095707)) (node (lf 106115624272048) (lf 1035922479141044268) (lf 106115624272048) (lf 106115624272048)) (node (lf 59930564976683) (lf 1144042956669141088) (lf 59930564976683) (lf 59930564976683)) (node (lf 3277145) (lf 1044953870738587668) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11074183301) (lf 837753102903230488) (lf 972865490777735194) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 83567984410648) (lf 8781560015069509140550) (lf 6862972516324592599178)) (node (lf 44535388921925) (lf 837769592289312822) (lf 44535388921925) (lf 44535388921925)) (node (lf 991349) (lf 999887087334047752) (lf 991349) (lf 991349))) (node (node (lf 1187857) (lf 100064886702132) (lf 909834887606386756) (lf 1187857)) (node (lf 3557187603) (lf 9371972893730832941080) (lf 3557187603) (lf 3557187603)) (node (lf 53332287348761) (lf 1035930175722405946) (lf 53332287348761) (lf 53332287348761)) (node (lf 3547567) (lf 720658413146783756) (lf 3547567) (lf 3547567))) (node (node (lf 1261056275853246472) (lf 102263910301754) (lf 7305703377987562766374) (lf 1261056275853246472)) (node (lf 104466155454618) (lf 1144039658134208540) (lf 104466155454618) (lf 104466155454618)) (node (lf 1876069) (lf 1117019159478976588) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 792721505279934484) (lf 3522869) (lf 3522869))) (node (node (lf 2885984291) (lf 126452897726554) (lf 8191237171017337569328) (lf 2885984291)) (node (lf 15235375299) (lf 100060658843700) (lf 15235375299) (lf 15235375299)) (node (lf 893035) (lf 936825696562053132) (lf 893035) (lf 893035)) (node (lf 3514795) (lf 936836693490270230) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10268778629) (lf 9060122652) (lf 999900282681540634) (lf 10268778629)) (node (lf 97318390243469) (lf 8486322012608304431128) (lf 1044957173836922968) (lf 97318390243469)) (node (lf 6375989323) (lf 1035927976699068470) (lf 6375989323) (lf 6375989323)) (node (lf 16712130743) (lf 1044926382142177288) (lf 16712130743) (lf 16712130743))) (node (node (lf 14027071633) (lf 9328918580) (lf 828753601907441700) (lf 14027071633)) (node (lf 65425170161703) (lf 6040223772) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584825607806998102042) (lf 9150639005135377612858) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293455) (lf 891800696545394700) (lf 3293455) (lf 3293455))) (node (node (lf 6789122479188201341064) (lf 105562176749632) (lf 7453340380972290916390) (lf 6789122479188201341064)) (node (lf 96111964126363120197550110) (lf 819749695282135084) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 65427854647335) (lf 1053967664244621398) (lf 65427854647335) (lf 65427854647335)) (node (lf 3350935) (lf 7969732111551181389844) (lf 3350935) (lf 3350935))) (node (node (lf 55528894275619) (lf 136347495694343) (lf 891817192172601406) (lf 55528894275619)) (node (lf 56630151012419) (lf 1116994970222805044) (lf 56630151012419) (lf 56630151012419)) (node (lf 8523735119) (lf 101166881923120) (lf 8523735119) (lf 8523735119)) (node (lf 3285391) (lf 7305658333195195957270) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 155653) (lf 3441009) (lf 1044926383081701398) (lf 155653)) (node (lf 125905692565667) (lf 139647305891936) (lf 127556101013566) (lf 125905692565667)) (node (lf 12027736550504854511622) (lf 105559559241780) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 140203773485287) (lf 999910175803162698) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 221195) (lf 102258473926667) (lf 8781541976481743814682) (lf 221195)) (node (lf 96768634421388) (lf 837753099346460696) (lf 96768634421388) (lf 96768634421388)) (node (lf 14027448523) (lf 100062001283126) (lf 14027448523) (lf 14027448523)) (node (lf 2039929) (lf 7305703361494888349704) (lf 2039929) (lf 2039929))) (node (node (lf 1812127763) (lf 136348502523956) (lf 1044926384021225508) (lf 1812127763)) (node (lf 11437512784544503480342) (lf 837769590141796380) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 53332690001999) (lf 1035933474257207360) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227925) (lf 6493992581253686394892) (lf 3227925) (lf 3227925))) (node (node (lf 1269787) (lf 1053947873035026443) (lf 8191237165519779430438) (lf 1269787)) (node (lf 106115691405471) (lf 8633895976193365557292) (lf 106115691405471) (lf 106115691405471)) (node (lf 131407277777123) (lf 1144040757645852758) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506497) (lf 7305658332095684329492) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335431) (lf 3539321) (lf 127555698081814) (lf 1335431)) (node (lf 819750800901554310) (lf 1144042956669141003) (lf 972891881070067792) (lf 819750800901554310)) (node (lf 15638077637) (lf 126450683002932) (lf 15638077637) (lf 15638077637)) (node (lf 202317522370640) (lf 7305577260705321746440) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 774698310208405636) (lf 128652189450268) (lf 101166211137574) (lf 774698310208405636)) (node (lf 11745452199) (lf 83569326784536) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502292496) (lf 1144014369366736950) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1007707) (lf 8191237149027105013768) (lf 1007707) (lf 1007707))) (node (node (lf 10182728842672787832836) (lf 100061598367755) (lf 891813892295540772) (lf 10182728842672787832836)) (node (lf 9076653869361651925142) (lf 1026926274868150300) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 139652943691934) (lf 1116998268757999680) (lf 139652943691934) (lf 139652943691934)) (node (lf 3391773) (lf 882806691430170636) (lf 3391773) (lf 3391773))) (node (node (lf 2080595991) (lf 136347495530507) (lf 1044931881982099498) (lf 2080595991)) (node (lf 9371810785588483047582) (lf 1026915279751970860) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9076870068535266394278) (lf 1117021358502264922) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342667) (lf 8781505944386189901844) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 3539327) (lf 1071984264730230806) (lf 4630618117)) (node (lf 58827831877675) (lf 7084324427007554584600) (lf 1044946176975650878) (lf 58827831877675)) (node (lf 50033081294923) (lf 1053967664244621364) (lf 50033081294923) (lf 50033081294923)) (node (lf 811091) (lf 6125012661583527231496) (lf 811091) (lf 811091))) (node (node (lf 1695889) (lf 94567328825388) (lf 108864000491590) (lf 1695889)) (node (lf 106114751783085) (lf 1053925882802683928) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232775720983) (lf 102260353368122) (lf 52232775720983) (lf 52232775720983)) (node (lf 140203706269886) (lf 6493920523659648335884) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 6715326495144419672198) (lf 1144014370239397942) (lf 8191291207615796346916) (lf 6715326495144419672198)) (node (lf 34638576050203) (lf 125351037190172) (lf 34638576050203) (lf 34638576050203)) (node (lf 7181459491) (lf 139646433181772) (lf 7181459491) (lf 7181459491)) (node (lf 3309867) (lf 5682272796012252938260) (lf 3309867) (lf 3309867))) (node (node (lf 8191210140627843104918) (lf 136348502523990) (lf 8781623050071129653290) (lf 8191210140627843104918)) (node (lf 4765294659) (lf 1035922479141093420) (lf 4765294659) (lf 4765294659)) (node (lf 109412288176133265261412394) (lf 9371999957110039068772) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3473755) (lf 6125012669280108625942) (lf 3473755) (lf 3473755)))) (node (node (node (lf 188423) (lf 83572212580376) (lf 828752501724708890) (lf 188423)) (node (lf 26941055131685) (lf 1035911484024455192) (lf 8781623065464292442182) (lf 26941055131685)) (node (lf 44535388872717) (lf 864791189114060854) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121147495) (lf 7453223270889304653832) (lf 8121147495) (lf 8121147495))) (node (node (lf 5435957257) (lf 105557411659787) (lf 972886381901316166) (lf 5435957257)) (node (lf 12550824099) (lf 9372062965723380514840) (lf 12550824099) (lf 12550824099)) (node (lf 12691900407449987498008) (lf 1035930175722438714) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 3260681) (lf 6051225687487578062860) (lf 3260681) (lf 3260681))) (node (node (lf 101715631349911) (lf 1116994971229945914) (lf 8781442903887011250214) (lf 101715631349911)) (node (lf 35738356244535) (lf 837764092583641132) (lf 35738356244535) (lf 35738356244535)) (node (lf 128108474425509) (lf 6443188310) (lf 128108474425509) (lf 128108474425509)) (node (lf 3522871) (lf 909815095591780372) (lf 3522871) (lf 3522871))) (node (node (lf 11476967587) (lf 136348502523994) (lf 8781541988576371720240) (lf 11476967587)) (node (lf 1459208065340948484) (lf 1035927976698888244) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 893005) (lf 101165405528090) (lf 893005) (lf 893005)) (node (lf 3539301) (lf 6125057705276382412822) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 286731) (lf 3539313) (lf 7010555464011580047382) (lf 286731)) (node (lf 1026915284114751620) (lf 1053967664244621323) (lf 999906881764573252) (lf 1026915284114751620)) (node (lf 1035941177349128326) (lf 1116998268757737524) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203773485231) (lf 5460866824533992112136) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1269899) (lf 9328754716) (lf 1044946174559731738) (lf 1269899)) (node (lf 4228259887) (lf 8486340027006813945880) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 1116992771199778870) (lf 13893198023) (lf 13893198023)) (node (lf 206716307144792) (lf 1044931879700398088) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 14161191059) (lf 837769595309211702) (lf 7969759141945038684196) (lf 14161191059)) (node (lf 105015777091751) (lf 100061598367772) (lf 105015777091751) (lf 105015777091751)) (node (lf 69825498701855) (lf 105559156768832) (lf 69825498701855) (lf 69825498701855)) (node (lf 3227927) (lf 8191093036038052151308) (lf 3227927) (lf 3227927))) (node (node (lf 50031738707987) (lf 1144019866924613643) (lf 7674755353052736733222) (lf 50031738707987)) (node (lf 140200686117039) (lf 8412553061706957799468) (lf 140200686117039) (lf 140200686117039)) (node (lf 131407277777095) (lf 125351037239386) (lf 131407277777095) (lf 131407277777095)) (node (lf 3195205) (lf 8191102047635353419796) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 3391869) (lf 7969849206241004863510) (lf 1597579)) (node (lf 8486322024707295297670) (lf 774702701744455704) (lf 999917876880851032) (lf 8486322024707295297670)) (node (lf 15637979273) (lf 6443188276) (lf 15637979273) (lf 15637979273)) (node (lf 202317387923504) (lf 1044916486537379848) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 253969) (lf 139647037456412) (lf 127554490204198) (lf 253969)) (node (lf 16040452263) (lf 1116976278525280280) (lf 16040452263) (lf 16040452263)) (node (lf 5839151123) (lf 9371972910223507357750) (lf 5839151123) (lf 5839151123)) (node (lf 2089087) (lf 1044946173351772168) (lf 2089087) (lf 2089087))) (node (node (lf 1237015) (lf 100064887046198) (lf 127555698196516) (lf 1237015)) (node (lf 106115288719513) (lf 6040420380) (lf 106115288719513) (lf 106115288719513)) (node (lf 1585320401457315920) (lf 9371972915721065496640) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522845) (lf 999900281742016524) (lf 3522845) (lf 3522845))) (node (node (lf 6375596055) (lf 9328869462) (lf 127555698245674) (lf 6375596055)) (node (lf 21475369022) (lf 1144008871808434220) (lf 21475369022) (lf 21475369022)) (node (lf 9076870067985174806694) (lf 1053967664244621408) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178833) (lf 8781541973183208931348) (lf 3178833) (lf 3178833)))) (node (node (node (lf 9463472261) (lf 136348770959367) (lf 792721505682587674) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 8486276976612030644248) (lf 1044953873557159998) (lf 90068884532267569981440010)) (node (lf 99740291179273090748661770) (lf 1117019159478976564) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 747685508200841224) (lf 2023651) (lf 2023651))) (node (node (lf 1302663) (lf 1026915279751708683) (lf 122058140024926) (lf 1302663)) (node (lf 97318457409680) (lf 1035911484024815640) (lf 97318457409680) (lf 97318457409680)) (node (lf 47834326425623) (lf 1035930175722324026) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 7305577262904345001996) (lf 3227907) (lf 3227907))) (node (node (lf 819742003734659206) (lf 102263641784378) (lf 1044957170347261988) (lf 819742003734659206)) (node (lf 11585104751532957843482) (lf 139646433181724) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15369789603) (lf 136347495694412) (lf 15369789603) (lf 15369789603)) (node (lf 3457325) (lf 6272568606372032331796) (lf 3457325) (lf 3457325))) (node (node (lf 88521290481808) (lf 139646433148939) (lf 972878686393663536) (lf 88521290481808)) (node (lf 13624713411) (lf 9371972904725949218860) (lf 13624713411) (lf 13624713411)) (node (lf 131407411765419) (lf 9372063010803357253738) (lf 131407411765419) (lf 131407411765419)) (node (lf 3318163) (lf 738678309885607958) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1237127) (lf 1035911486239457304) (lf 7453232287984164061210) (lf 1237127)) (node (lf 26941055082509) (lf 6863008534118911098904) (lf 1044953874362466378) (lf 26941055082509)) (node (lf 12249124497688531337228) (lf 8412580088802280210486) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8523800663) (lf 6272640657369000624136) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805715085) (lf 9060401204) (lf 127556906123338) (lf 10805715085)) (node (lf 1387172460461703188) (lf 1026915279751708700) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16711884953) (lf 1026922976333529146) (lf 16711884953) (lf 16711884953)) (node (lf 3244301) (lf 738678309214519308) (lf 3244301) (lf 3244301))) (node (node (lf 101715631349909) (lf 1144016569262653498) (lf 909828290939273254) (lf 101715631349909)) (node (lf 35738356211743) (lf 94564040212524) (lf 35738356211743) (lf 35738356211743)) (node (lf 1044961022799544484) (lf 136347495645270) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3473723) (lf 6125057704176870785044) (lf 3473723) (lf 3473723))) (node (node (lf 12013854883) (lf 139646433181707) (lf 1044946176036126768) (lf 12013854883)) (node (lf 15369543875) (lf 102259682132020) (lf 15369543875) (lf 15369543875)) (node (lf 7315497005) (lf 122056529059934) (lf 7315497005) (lf 7315497005)) (node (lf 3457383) (lf 7674584207470803320854) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548899) (lf 3473779) (lf 8191147084731138834454) (lf 548899)) (node (lf 1368103) (lf 1144039658134208523) (lf 972886383511928902) (lf 1368103)) (node (lf 13356277897) (lf 125351037075508) (lf 13356277897) (lf 13356277897)) (node (lf 1144045712696983726) (lf 7453115184498247565320) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 24740957921293) (lf 6040027147) (lf 792723705108496420) (lf 24740957921293)) (node (lf 7449468971) (lf 864774697379168280) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 1035927976699183158) (lf 16040714439) (lf 16040714439)) (node (lf 136904835801273) (lf 972878683709308936) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013756563) (lf 864791188308672523) (lf 7231916400593078714404) (lf 12013756563)) (node (lf 135802102669479) (lf 1116992771199516700) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825364451359) (lf 1144019866924793920) (lf 69825364451359) (lf 69825364451359)) (node (lf 3408153) (lf 8191102043237306908684) (lf 3408153) (lf 3408153))) (node (node (lf 102265185853578) (lf 9060483148) (lf 7969930279830390702118) (lf 102265185853578)) (node (lf 140200551866551) (lf 864785692227010604) (lf 140200551866551) (lf 140200551866551)) (node (lf 128108608413863) (lf 139646433230938) (lf 128108608413863) (lf 128108608413863)) (node (lf 3211591) (lf 7453277320681902964756) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 3506557) (lf 8191246163922941165590) (lf 7158066364012550996100)) (node (lf 3288637449) (lf 83567984214040) (lf 130857454469230) (lf 3288637449)) (node (lf 15638143113) (lf 136347495645236) (lf 15638143113) (lf 15638143113)) (node (lf 958515) (lf 6124994647185017716744) (lf 958515) (lf 958515))) (node (node (lf 385031) (lf 819749693805658123) (lf 891809493980594224) (lf 385031)) (node (lf 401455) (lf 1026904284635775000) (lf 401455) (lf 401455)) (node (lf 1728709) (lf 9372062982216054931510) (lf 1728709) (lf 1728709)) (node (lf 14093884496544902398014) (lf 1044953869933281288) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 47832446984211) (lf 1035927978913873974) (lf 8191237164420267802660) (lf 47832446984211)) (node (lf 105565532897432) (lf 136347495530524) (lf 105565532897432) (lf 105565532897432)) (node (lf 193520556769360) (lf 126450683002956) (lf 193520556769360) (lf 193520556769360)) (node (lf 3375401) (lf 7674737324360576057356) (lf 3375401) (lf 3375401))) (node (node (lf 12819112095) (lf 125353386082390) (lf 7453376411968333201450) (lf 12819112095)) (node (lf 106115691389089) (lf 1116987273641639980) (lf 106115691389089) (lf 106115691389089)) (node (lf 16712016101) (lf 1117019159478976608) (lf 16712016101) (lf 16712016101)) (node (lf 3424599) (lf 7969930269934786052116) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000375941) (lf 83572212269080) (lf 891800697484918810) (lf 10000375941)) (node (lf 129204227498147) (lf 819738698689445912) (lf 8781587035567761784900) (lf 129204227498147)) (node (lf 128656686538890) (lf 1144050653250650164) (lf 128656686538890) (lf 128656686538890)) (node (lf 1859763) (lf 891800696276959240) (lf 1859763) (lf 1859763))) (node (node (lf 1695903) (lf 1144008871808172043) (lf 936853186835775550) (lf 1695903)) (node (lf 1466419) (lf 8486529178191163850776) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151126) (lf 102260621885498) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3449251) (lf 8191020978444014092300) (lf 3449251) (lf 3449251))) (node (node (lf 48929945346057) (lf 102260621656075) (lf 1044928583178731558) (lf 48929945346057)) (node (lf 105015911211163) (lf 136347495694364) (lf 105015911211163) (lf 105015911211163)) (node (lf 15772442819) (lf 1117018059967332428) (lf 15772442819) (lf 15772442819)) (node (lf 3424565) (lf 738678309751390228) (lf 3424565) (lf 3424565))) (node (node (lf 105563922038928) (lf 125353386082394) (lf 7969849220534656024624) (lf 105563922038928)) (node (lf 14161600707) (lf 9372062976718496792620) (lf 14161600707) (lf 14161600707)) (node (lf 130857655943338) (lf 792710508083281932) (lf 130857655943338) (lf 130857655943338)) (node (lf 3440993) (lf 855771900197453846) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1677795333) (lf 1143997877296545816) (lf 8781415875692177211418) (lf 1677795333)) (node (lf 11068532859376786243596) (lf 819738701105381400) (lf 8781623070961850581072) (lf 11068532859376786243596)) (node (lf 6376005711) (lf 100061598548022) (lf 6376005711) (lf 6376005711)) (node (lf 7986667575) (lf 7453232278088559411208) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456905) (lf 6040223755) (lf 1071975469308297304) (lf 11879456905)) (node (lf 34638307680295) (lf 105557411659804) (lf 34638307680295) (lf 34638307680295)) (node (lf 12765696389844703002650) (lf 8634103149472806371386) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3211535) (lf 101165808320524) (lf 3211535) (lf 3211535))) (node (node (lf 119307817394313) (lf 105562176700480) (lf 127555698212902) (lf 119307817394313)) (node (lf 34638576148527) (lf 1053936877918650412) (lf 34638576148527) (lf 34638576148527)) (node (lf 61029808365639) (lf 128649974775894) (lf 61029808365639) (lf 61029808365639)) (node (lf 3244351) (lf 7305649324896429572116) (lf 3244351) (lf 3244351))) (node (node (lf 8338730055520019054755) (lf 126453166162016) (lf 8781623053369664536624) (lf 8338730055520019054755)) (node (lf 15369543813) (lf 1026922976333217844) (lf 15369543813) (lf 15369543813)) (node (lf 8523735143) (lf 127554355683364) (lf 8523735143) (lf 8523735143)) (node (lf 3441003) (lf 6494001593950499291158) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 909828289865531414) (lf 1204357)) (node (lf 6912663591) (lf 1144040758250029158) (lf 936859785516154954) (lf 6912663591)) (node (lf 15638143175) (lf 139646433067060) (lf 15638143175) (lf 15638143175)) (node (lf 9372022478413690945710) (lf 6051198663690790535176) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 80999653353768227677749252) (lf 9328918556) (lf 972867690203643940) (lf 80999653353768227677749252)) (node (lf 11879702699) (lf 8633941001194523066392) (lf 11879702699) (lf 11879702699)) (node (lf 6510223439) (lf 1026920777310273590) (lf 6510223439) (lf 6510223439)) (node (lf 1121531562716496056) (lf 7453340364479616499720) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 29139004465171) (lf 100064618528822) (lf 7969786163542802956324) (lf 29139004465171)) (node (lf 135802505322663) (lf 102260353220636) (lf 135802505322663) (lf 135802505322663)) (node (lf 105785658223678075989245982) (lf 1053947873035239488) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277083) (lf 828759097855049740) (lf 3277083) (lf 3277083))) (node (node (lf 156132597514252) (lf 126450682920971) (lf 8781650069469870669862) (lf 156132597514252)) (node (lf 7084410014100092207262) (lf 9150449846254446313516) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 135805726941383) (lf 1144039658134208602) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342663) (lf 909828289731313684) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 3408255) (lf 8191291199919214952470) (lf 2483101701)) (node (lf 162730942431240) (lf 1035911484024258584) (lf 1044943977952362558) (lf 162730942431240)) (node (lf 1044953874094915720) (lf 128649974775860) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 974899) (lf 7674521149379438624776) (lf 974899) (lf 974899))) (node (node (lf 1187979) (lf 864785690750451723) (lf 999895885037682736) (lf 1187979)) (node (lf 4362477585) (lf 1143997876692238360) (lf 4362477585) (lf 4362477585)) (node (lf 14564237461) (lf 864793389479493690) (lf 14564237461) (lf 14564237461)) (node (lf 140203773386943) (lf 720657313635139596) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 84023517546404981246148614) (lf 1053942377691824182) (lf 1044943976207532068) (lf 84023517546404981246148614)) (node (lf 1116998273120780440) (lf 126450683002908) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6778806339) (lf 125351037190220) (lf 6778806339) (lf 6778806339)) (node (lf 3162411) (lf 8781559983183671934988) (lf 3162411) (lf 3162411))) (node (node (lf 14966579355) (lf 126453166162006) (lf 8191264189316566958122) (lf 14966579355)) (node (lf 106115624272032) (lf 1053936877918961708) (lf 106115624272032) (lf 106115624272032)) (node (lf 61030076604459) (lf 1144050653250650208) (lf 61030076604459) (lf 61030076604459)) (node (lf 3342681) (lf 8781623037976501747732) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13221666949) (lf 864774695634010123) (lf 1071944682580066330) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 83568655499288) (lf 7969930297422576746566) (lf 8633859947400709554314)) (node (lf 59928820162635) (lf 837769592691966006) (lf 59928820162635) (lf 59928820162635)) (node (lf 958565) (lf 6125057697579801018376) (lf 958565) (lf 958565))) (node (node (lf 1140957193) (lf 102263641554996) (lf 936856485370658884) (lf 1140957193)) (node (lf 3959873587) (lf 8634112137980363456536) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882073) (lf 1116994970223034426) (lf 66526426882073) (lf 66526426882073)) (node (lf 3383707) (lf 828744804203675660) (lf 3383707) (lf 3383707))) (node (node (lf 88520954929301) (lf 1026922976333217803) (lf 7453277330577507614758) (lf 88520954929301)) (node (lf 104466155389082) (lf 1144040757645852700) (lf 104466155389082) (lf 104466155389082)) (node (lf 13134604257418382426180) (lf 1144040757645852748) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3359031) (lf 101165808386068) (lf 3359031) (lf 3359031))) (node (node (lf 2886000675) (lf 126450683035659) (lf 8781532981377116962864) (lf 2886000675)) (node (lf 8338874188302428700867) (lf 100061329932340) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7315742821) (lf 972854493581082636) (lf 7315742821) (lf 7315742821)) (node (lf 3375461) (lf 972865490509299734) (lf 3375461) (lf 3375461)))) (node (node (node (lf 10268844169) (lf 3489890315) (lf 127555698114586) (lf 10268844169)) (node (lf 96768634470564) (lf 8633895965198249279512) (lf 1071984269562069086) (lf 96768634470564)) (node (lf 7449731147) (lf 1053942375476985910) (lf 7449731147) (lf 7449731147)) (node (lf 17114783975) (lf 8781397851398063046664) (lf 17114783975) (lf 17114783975))) (node (node (lf 14027202705) (lf 125353386082356) (lf 7010510435711887654948) (lf 14027202705)) (node (lf 11437260579116744491030) (lf 6442876956) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1826911) (lf 9371999934020294885434) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 909815095054909452) (lf 3326223) (lf 3326223))) (node (node (lf 7969714099905612644488) (lf 105559559241739) (lf 7969849215037097885734) (lf 7969714099905612644488)) (node (lf 96114251527134608856825886) (lf 819749695953223724) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 13208400242012121219142) (lf 1117018059967332438) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375425) (lf 8191093040436098662420) (lf 3375425) (lf 3375425))) (node (node (lf 3557138469) (lf 136348502524000) (lf 909831590682116158) (lf 3557138469)) (node (lf 56630687883331) (lf 1144016568389681204) (lf 56630687883331) (lf 56630687883331)) (node (lf 8523735087) (lf 936845487771353136) (lf 8523735087) (lf 8523735087)) (node (lf 3309935) (lf 7453232285785140805654) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 548869) (lf 3457393) (lf 828755799991205910) (lf 548869)) (node (lf 125905692565637) (lf 1035953267681312868) (lf 909834889216999492) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 1026926274868150324) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411994831) (lf 999913474338046032) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 352267) (lf 102263909990428) (lf 7674755346455666966554) (lf 352267)) (node (lf 1433647) (lf 837753099614896152) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 1026920777310191670) (lf 14027448519) (lf 14027448519)) (node (lf 1693419988264583256) (lf 7453277314084833198088) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10134659219) (lf 136348770959412) (lf 6494019616045590200356) (lf 10134659219)) (node (lf 105015777091763) (lf 864791188308672540) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825498701911) (lf 1053947873035124800) (lf 69825498701911) (lf 69825498701911)) (node (lf 3326229) (lf 828752500785184780) (lf 3326229) (lf 3326229))) (node (node (lf 50029725442067) (lf 1116998269764829248) (lf 7674737338654227218470) (lf 50029725442067)) (node (lf 140200686117051) (lf 9150404810258172526636) (lf 140200686117051) (lf 140200686117051)) (node (lf 128108608643271) (lf 1117021358502264918) (lf 128108608643271) (lf 128108608643271)) (node (lf 3522881) (lf 7453232284685629177876) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597575) (lf 3187075) (lf 1071957876451164182) (lf 1597575)) (node (lf 1035923583015338118) (lf 1144042957541720170) (lf 999913478834339920) (lf 1035923583015338118)) (node (lf 14027366537) (lf 128649974693940) (lf 14027366537) (lf 14027366537)) (node (lf 202317522370608) (lf 7453151213295266594824) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 79174300680324) (lf 136348502523932) (lf 909818394931970086) (lf 79174300680324)) (node (lf 12819226795) (lf 1026904284635693080) (lf 12819226795) (lf 12819226795)) (node (lf 14027440272) (lf 8486529194683838267446) (lf 14027440272) (lf 14027440272)) (node (lf 1007675) (lf 8191246156226359771144) (lf 1007675) (lf 1007675))) (node (node (lf 10268876947) (lf 100064886997046) (lf 909828290805055524) (lf 10268876947)) (node (lf 9076626847213796245654) (lf 1053947873035026460) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 139652943691934) (lf 1144019866924875840) (lf 139652943691934) (lf 139652943691934)) (node (lf 3440925) (lf 909828289194442764) (lf 3440925) (lf 3440925))) (node (node (lf 4228112411) (lf 136348770959436) (lf 882806693443436586) (lf 4228112411)) (node (lf 9371806279240076607646) (lf 1035922479140929580) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 8781695141208057757862) (lf 1144042956669141082) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391821) (lf 7453367392674450538516) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483200005) (lf 83571943604235) (lf 738678310154043418) (lf 2483200005)) (node (lf 90067113590792198824411146) (lf 774702703892070424) (lf 8781560010671462629438) (lf 90067113590792198824411146)) (node (lf 50032947060803) (lf 1117018059967332404) (lf 50032947060803) (lf 50032947060803)) (node (lf 811059) (lf 7010456377123196321800) (lf 811059) (lf 811059))) (node (node (lf 1302667) (lf 94564040146955) (lf 111063023747146) (lf 1302667)) (node (lf 106114751766673) (lf 1116976278525394968) (lf 106114751766673) (lf 106114751766673)) (node (lf 48934106488855) (lf 102260621803578) (lf 48934106488855) (lf 48934106488855)) (node (lf 1148553160883421374) (lf 828743704692031500) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 711652314142883974) (lf 864793392096739386) (lf 1044949473765752868) (lf 711652314142883974)) (node (lf 32439015923739) (lf 126450683035676) (lf 32439015923739) (lf 32439015923739)) (node (lf 15504023779) (lf 125351037239372) (lf 15504023779) (lf 15504023779)) (node (lf 3375405) (lf 720658413683654676) (lf 3375405) (lf 3375405))) (node (node (lf 106113677910169) (lf 136347495612427) (lf 1071984266072408106) (lf 106113677910169)) (node (lf 5033730115) (lf 1053936877919010860) (lf 5033730115) (lf 5033730115)) (node (lf 109412288167125515646877738) (lf 9150639029324633423974) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3490139) (lf 828747003898052630) (lf 3490139) (lf 3490139)))) (node (node (node (lf 319495) (lf 83571944194072) (lf 7453223280784909303834) (lf 319495)) (node (lf 26941055131661) (lf 1053925882802372632) (lf 1044957172628963398) (lf 26941055131661)) (node (lf 12249124497688531386436) (lf 864791189785149494) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 8121147479) (lf 7969732104954111623176) (lf 8121147479) (lf 8121147479))) (node (node (lf 5436219409) (lf 5100699655) (lf 999907979665588294) (lf 5436219409)) (node (lf 12550824083) (lf 94561490010140) (lf 12550824083) (lf 12550824083)) (node (lf 2040025) (lf 1053944574500356154) (lf 2040025) (lf 2040025)) (node (lf 3326217) (lf 6493947545257412608012) (lf 3326217) (lf 3326217))) (node (node (lf 119307817394327) (lf 1116994971498381370) (lf 855785095410728998) (lf 119307817394327)) (node (lf 35738356244511) (lf 864785690750517292) (lf 35738356244511) (lf 35738356244511)) (node (lf 128108474179749) (lf 125351037190230) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359035) (lf 936836693356052500) (lf 3359035) (lf 3359035))) (node (node (lf 12013838499) (lf 136347495645195) (lf 7674755358550294872112) (lf 12013838499)) (node (lf 11953940561512599404548) (lf 1053942375476805684) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 892973) (lf 999883787524096026) (lf 892973) (lf 892973)) (node (lf 3359079) (lf 6493992586751244533782) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548875) (lf 3359091) (lf 7305703369191469744150) (lf 548875)) (node (lf 125355399856260) (lf 1117018060974129252) (lf 1071964475802632260) (lf 125355399856260)) (node (lf 14027382981) (lf 5771984948) (lf 14027382981) (lf 14027382981)) (node (lf 140203773452495) (lf 720652915320127496) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1400971) (lf 9060401180) (lf 8191327230915257237530) (lf 1400971)) (node (lf 7449485359) (lf 9150422813661565763608) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 1144014369366655030) (lf 14966972619) (lf 14966972619)) (node (lf 136905775456473) (lf 855785093397463048) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403111059) (lf 837769590141796363) (lf 1044928583044513828) (lf 10403111059)) (node (lf 105015777091735) (lf 100062001020956) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909938767) (lf 1026926274868330560) (lf 52232909938767) (lf 52232909938767)) (node (lf 3277079) (lf 1044925282898968588) (lf 3277079) (lf 3277079))) (node (node (lf 85231410240267290920763402) (lf 9060401228) (lf 7969903258232626429990) (lf 85231410240267290920763402)) (node (lf 140200686117023) (lf 8633913990591875072044) (lf 140200686117023) (lf 140200686117023)) (node (lf 131407277777063) (lf 126450683084890) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227973) (lf 1044926382947483668) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 3416479) (lf 8191210135125922136086) (lf 1335443)) (node (lf 3288653861) (lf 83566373601304) (lf 127557845844056) (lf 3288653861)) (node (lf 15638143185) (lf 125351037190196) (lf 15638143185) (lf 15638143185)) (node (lf 974965) (lf 5682272789415183171592) (lf 974965) (lf 974965))) (node (node (lf 385041) (lf 139646432673803) (lf 909820593955225642) (lf 385041)) (node (lf 16040583343) (lf 1143997876692156440) (lf 16040583343) (lf 16040583343)) (node (lf 1728707) (lf 9150620988537844842550) (lf 1728707) (lf 1728707)) (node (lf 69826438225983) (lf 8781559980984648679432) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 47830433718291) (lf 1026920779659116598) (lf 1071957877390688292) (lf 47830433718291)) (node (lf 136902151184567) (lf 125351037075484) (lf 136902151184567) (lf 136902151184567)) (node (lf 193520556818520) (lf 9371981922920320254016) (lf 193520556818520) (lf 193520556818520)) (node (lf 3227943) (lf 127555697999884) (lf 3227943) (lf 3227943))) (node (node (lf 6375858207) (lf 9060483158) (lf 7453340383171314171946) (lf 6375858207)) (node (lf 175926223028272) (lf 94564040491052) (lf 175926223028272) (lf 175926223028272)) (node (lf 136904835916005) (lf 1117018059967332448) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211601) (lf 7674755343157132083220) (lf 3211601) (lf 3211601)))) (node (node (node (lf 10000343173) (lf 136348502523915) (lf 101165808435226) (lf 10000343173)) (node (lf 102816082665643) (lf 8633850929201975492632) (lf 8781623061066245931070) (lf 102816082665643)) (node (lf 99740291233317385788735498) (lf 1144040757645852724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023635) (lf 765699906710355976) (lf 2023635) (lf 2023635))) (node (node (lf 1433735) (lf 1026915282369413164) (lf 15570763936) (lf 1433735)) (node (lf 864788446912544912) (lf 1053925882802733080) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 65427317907527) (lf 1053944574500241466) (lf 65427317907527) (lf 65427317907527)) (node (lf 3260675) (lf 7453151215494289850380) (lf 3260675) (lf 3260675))) (node (node (lf 1253401) (lf 102260353220619) (lf 6494019617145101828134) (lf 1253401)) (node (lf 11585104749883086422042) (lf 125351037239324) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15772475619) (lf 139646433230924) (lf 15772475619) (lf 15772475619)) (node (lf 3522861) (lf 7453160227091591118868) (lf 3522861) (lf 3522861))) (node (node (lf 105563922088088) (lf 139647305891926) (lf 127555698294832) (lf 105563922088088)) (node (lf 14161584323) (lf 9371981911925203976236) (lf 14161584323) (lf 14161584323)) (node (lf 129207851638955) (lf 666609718516678668) (lf 129207851638955) (lf 129207851638955)) (node (lf 3342687) (lf 747685509140365334) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1368199) (lf 1035911486507892760) (lf 1044926383350136858) (lf 1368199)) (node (lf 11068532859376786292772) (lf 7084369463003828371480) (lf 8781650089261079969866) (lf 11068532859376786292772)) (node (lf 1695823) (lf 8486367065097252634678) (lf 1695823) (lf 1695823)) (node (lf 8523800631) (lf 6494001586253917896712) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456909) (lf 5771788299) (lf 1071967772726902858) (lf 11879456909)) (node (lf 11363716796102272647188) (lf 1053936877918584860) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 52232909840411) (lf 1053944574500405306) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293453) (lf 747685508469276684) (lf 3293453) (lf 3293453))) (node (node (lf 101715094446217) (lf 105558217064459) (lf 936849888703545382) (lf 101715094446217)) (node (lf 69823350956087) (lf 94564442865708) (lf 69823350956087) (lf 69823350956087)) (node (lf 125909249589412) (lf 139646433181782) (lf 125909249589412) (lf 125909249589412)) (node (lf 3506491) (lf 6493992585651732906004) (lf 3506491) (lf 3506491))) (node (node (lf 15235080355) (lf 139647305891930) (lf 8781560002974881234992) (lf 15235080355)) (node (lf 15369543875) (lf 102260353220660) (lf 15369543875) (lf 15369543875)) (node (lf 1957999) (lf 792723702222815268) (lf 1957999) (lf 1957999)) (node (lf 3539303) (lf 7969732112650693017622) (lf 3539303) (lf 3539303))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3252619) (lf 8781442895090918227990) (lf 77978150488493595035746308)) (node (lf 3691307043) (lf 1053968765970890854) (lf 999907981276201030) (lf 3691307043)) (node (lf 14564335815) (lf 126450682921012) (lf 14564335815) (lf 14564335815)) (node (lf 1076488969238724782) (lf 7674476113383164837896) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 42334217707533) (lf 9328869404) (lf 101166076919844) (lf 42334217707533)) (node (lf 4228243495) (lf 864774697781821464) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 1053942375477100598) (lf 16040845519) (lf 16040845519)) (node (lf 136905708339416) (lf 999900281473581064) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 14161240211) (lf 100060658843655) (lf 7305703376888051138596) (lf 14161240211)) (node (lf 135802102669463) (lf 1144014369366392860) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825364418639) (lf 105559559454784) (lf 69825364418639) (lf 69825364418639)) (node (lf 3490073) (lf 828755799320117260) (lf 3490073) (lf 3490073))) (node (node (lf 837756402512576650) (lf 6443073547) (lf 8191291208715307974694) (lf 837756402512576650)) (node (lf 140200551866543) (lf 864785692495446060) (lf 140200551866543) (lf 140200551866543)) (node (lf 131407143526599) (lf 1035953265466703962) (lf 131407143526599) (lf 131407143526599)) (node (lf 3227975) (lf 7969786154746709934100) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 3539325) (lf 7674755344256643710998) (lf 1089541)) (node (lf 162730942447652) (lf 83568923738136) (lf 8781532989073698357310) (lf 162730942447652)) (node (lf 1044953874766020804) (lf 139646433181748) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 1007735) (lf 6493929528659879837704) (lf 1007735) (lf 1007735))) (node (node (lf 647199) (lf 819749699509993516) (lf 909823892490108976) (lf 647199)) (node (lf 4362477613) (lf 1035911484024733720) (lf 4362477613) (lf 4362477613)) (node (lf 1728661) (lf 864793388137316410) (lf 1728661) (lf 1728661)) (node (lf 140204310388959) (lf 8781650052977196253192) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 47832447049751) (lf 1035927979182309430) (lf 7674737337554715590692) (lf 47832447049751)) (node (lf 136352328261814) (lf 139646433067036) (lf 136352328261814) (lf 136352328261814)) (node (lf 1859683) (lf 128649974693964) (lf 1859683) (lf 1859683)) (node (lf 3408169) (lf 8191246158425383026700) (lf 3408169) (lf 3408169))) (node (node (lf 14966595743) (lf 125351037157387) (lf 8781541985277836836906) (lf 14966595743)) (node (lf 106115691323553) (lf 94564443177004) (lf 106115691323553) (lf 106115691323553)) (node (lf 136355080093924) (lf 1144040757645852768) (lf 136355080093924) (lf 136355080093924)) (node (lf 3178841) (lf 8781587009179482718228) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11074117765) (lf 819738704125280280) (lf 909815095994433562) (lf 11074117765)) (node (lf 129205167038635) (lf 837753097467363352) (lf 8781650085962545086532) (lf 129205167038635)) (node (lf 128656485138570) (lf 837769591349788726) (lf 128656485138570) (lf 128656485138570)) (node (lf 1728691) (lf 909815094786473992) (lf 1728691) (lf 1728691))) (node (node (lf 1695919) (lf 100064618266676) (lf 972881983854805054) (lf 1695919)) (node (lf 3691421747) (lf 8634103130781108699160) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 102261024538682) (lf 1777753) (lf 1777753)) (node (lf 3482023) (lf 1044916486805815308) (lf 3482023) (lf 3482023))) (node (node (lf 48929945329673) (lf 102263910252602) (lf 8781415882289246978086) (lf 48929945329673)) (node (lf 102816351084699) (lf 139646433230876) (lf 102816351084699) (lf 102816351084699)) (node (lf 15772442787) (lf 1144039658134208588) (lf 15772442787) (lf 15772442787)) (node (lf 3473717) (lf 747685509006147604) (lf 3473717) (lf 3473717))) (node (node (lf 1335331) (lf 125351037190155) (lf 7453367408067613327408) (lf 1335331)) (node (lf 15235342531) (lf 837769590141796404) (lf 15235342531) (lf 15235342531)) (node (lf 129207784521898) (lf 792710508485935116) (lf 129207784521898) (lf 129207784521898)) (node (lf 3473761) (lf 891800697216483350) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1677860873) (lf 94560953008139) (lf 7453277323980437848090) (lf 1677860873)) (node (lf 97318390292645) (lf 819738701508034584) (lf 8781650092559614853200) (lf 97318390292645)) (node (lf 7449747535) (lf 100062001201206) (lf 7449747535) (lf 7449747535)) (node (lf 17114800375) (lf 7969741112153366380552) (lf 17114800375) (lf 17114800375))) (node (node (lf 14026940553) (lf 9328869428) (lf 127558248300638) (lf 14026940553)) (node (lf 30239992635415) (lf 5100699676) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696389844702937114) (lf 9371972912422530613306) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244303) (lf 855771899526365196) (lf 3244303) (lf 3244303))) (node (node (lf 119309428072601) (lf 105559156588555) (lf 1071957877524906022) (lf 119309428072601)) (node (lf 34638576148511) (lf 1116987273641361452) (lf 34638576148511) (lf 34638576148511)) (node (lf 56631493189671) (lf 136347495694422) (lf 56631493189671) (lf 56631493189671)) (node (lf 3277119) (lf 7453223277486374420500) (lf 3277119) (lf 3277119))) (node (node (lf 1351717) (lf 128651921014880) (lf 8781650074967428808752) (lf 1351717)) (node (lf 15369543813) (lf 1035930175722176564) (lf 15369543813) (lf 15369543813)) (node (lf 7449927759) (lf 101166479269930) (lf 7449927759) (lf 7449927759)) (node (lf 3457387) (lf 828753600967917590) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 936849887629803542) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1144040758518464614) (lf 999910180299456586) (lf 88859811120685952352403462)) (node (lf 14564253833) (lf 6040502324) (lf 14564253833) (lf 14564253833)) (node (lf 7449976913) (lf 6124985639985762959368) (lf 7449976913) (lf 7449976913))) (node (node (lf 81000833945388945089052676) (lf 125353654517788) (lf 999889287967916068) (lf 81000833945388945089052676)) (node (lf 11879702695) (lf 9150449835259330035736) (lf 11879702695) (lf 11879702695)) (node (lf 6510223437) (lf 1035927976699232310) (lf 6510223437) (lf 6510223437)) (node (lf 136904768684216) (lf 8191210127429340741640) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 29139004497941) (lf 100061329932299) (lf 8191147092427720228900) (lf 29139004497941)) (node (lf 135802505322647) (lf 1026922976333217820) (lf 135802505322647) (lf 135802505322647)) (node (lf 17047478478) (lf 1116998268757950528) (lf 17047478478) (lf 17047478478)) (node (lf 3293467) (lf 7010555458514021908492) (lf 3293467) (lf 3293467))) (node (node (lf 1279038238836817932) (lf 128649974611979) (lf 1071984265803972646) (lf 1279038238836817932)) (node (lf 9371810785588751548590) (lf 9371810775139363586092) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 135805726941351) (lf 1053968763756265562) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162443) (lf 936849887495585812) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 3441023) (lf 8191327228716233981974) (lf 4630585349)) (node (lf 1400875) (lf 1116976278524887064) (lf 8781541996272953114686) (lf 1400875)) (node (lf 1044953874766020744) (lf 136347495694388) (lf 1044953874766020744) (lf 1044953874766020744)) (node (lf 1007715) (lf 8191029983444245594120) (lf 1007715) (lf 1007715))) (node (node (lf 1187975) (lf 94567328743468) (lf 127555161292848) (lf 1187975)) (node (lf 532529) (lf 83569326899224) (lf 532529) (lf 532529)) (node (lf 1613973) (lf 8412580091001303466042) (lf 1613973) (lf 1613973)) (node (lf 140204243271902) (lf 6051198665889813790732) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 84023517546408279848181766) (lf 1116992772206690358) (lf 7674755351953225105444) (lf 84023517546408279848181766)) (node (lf 136352328261784) (lf 136347495612444) (lf 136352328261784) (lf 136352328261784)) (node (lf 6778806307) (lf 126450683035724) (lf 6778806307) (lf 6778806307)) (node (lf 3195179) (lf 1044953870201716748) (lf 3195179) (lf 3195179))) (node (node (lf 12819095703) (lf 128649974693899) (lf 1044946175633473578) (lf 12819095703)) (node (lf 106115624206496) (lf 1116987273641672748) (lf 106115624206496) (lf 106115624206496)) (node (lf 58830516477995) (lf 8634112179761805312100) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359067) (lf 8781650059574266019860) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221798021) (lf 83571944112152) (lf 6125057707475405668378) (lf 13221798021)) (node (lf 8633913991695816810634) (lf 83568923934744) (lf 8191291226307494019142) (lf 8633913991695816810634)) (node (lf 44535388921869) (lf 8412553067204515938358) (lf 44535388921869) (lf 44535388921869)) (node (lf 958517) (lf 6493992579054663139336) (lf 958517) (lf 958517))) (node (node (lf 3288473613) (lf 102258474123275) (lf 999906880153960516) (lf 3288473613)) (node (lf 12550856883) (lf 9371981900930087698456) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769369) (lf 1144016568389910586) (lf 66526963769369) (lf 66526963769369)) (node (lf 3178761) (lf 7231799293808627335180) (lf 3178761) (lf 3178761))) (node (node (lf 84122774184073) (lf 1026922978950807610) (lf 7969786164642314584102) (lf 84122774184073)) (node (lf 102816283967642) (lf 1144042956669141020) (lf 102816283967642) (lf 102816283967642)) (node (lf 13134604257418382426148) (lf 1117021358502264908) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3408183) (lf 855771900063236116) (lf 3408183) (lf 3408183))) (node (node (lf 3422871587) (lf 128649974726667) (lf 7453376415266868084784) (lf 3422871587)) (node (lf 1613893) (lf 100061598367796) (lf 1613893) (lf 1613893)) (node (lf 7315742797) (lf 101165137092630) (lf 7315742797) (lf 7315742797)) (node (lf 3391845) (lf 999887088273571862) (lf 3391845) (lf 3391845)))) (node (node (node (lf 684626317392527492) (lf 9328558108) (lf 7453340374375221149722) (lf 684626317392527492)) (node (lf 792728653582860428) (lf 9150404799263056248856) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6375989319) (lf 1116992771199696950) (lf 6375989319) (lf 6375989319)) (node (lf 17114783927) (lf 6494019600652427411464) (lf 17114783927) (lf 17114783927))) (node (node (lf 1204243) (lf 125351036878859) (lf 7305658340891777351716) (lf 1204243)) (node (lf 11437512784544503578662) (lf 125351036878876) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332690034775) (lf 9372062984415078187066) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457297) (lf 936836692819181580) (lf 3457297) (lf 3457297))) (node (node (lf 7969822186296669536392) (lf 1026926277217255488) (lf 8191210143922015158310) (lf 7969822186296669536392)) (node (lf 96114251522628260181950494) (lf 819749696221659180) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 13208400242012121219110) (lf 1144039658134208598) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3408193) (lf 6494001592850987663380) (lf 3408193) (lf 3408193))) (node (node (lf 6778363941) (lf 136347495694347) (lf 936853188446388286) (lf 6778363941)) (node (lf 56630687948871) (lf 105558217064500) (lf 56630687948871) (lf 56630687948871)) (node (lf 69826438324327) (lf 114361558278224) (lf 69826438324327) (lf 69826438324327)) (node (lf 3342703) (lf 7674593214670058078230) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 155655) (lf 3482023) (lf 7453250300183650320406) (lf 155655)) (node (lf 94569074278532) (lf 1035953267949748324) (lf 936856486981271620) (lf 94569074278532)) (node (lf 13893165251) (lf 1035933474257109044) (lf 13893165251) (lf 13893165251)) (node (lf 131407411994799) (lf 999917872384557144) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 614411) (lf 105557411463179) (lf 7969903251635556663322) (lf 614411)) (node (lf 3288719403) (lf 837753100017549336) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 1035927976699150390) (lf 14966989007) (lf 14966989007)) (node (lf 206716307161204) (lf 7969786148149640167432) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10403094675) (lf 139647037456436) (lf 828755800930730020) (lf 10403094675)) (node (lf 101717107957927) (lf 100060658843676) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332690001951) (lf 1116998268757835840) (lf 53332690001951) (lf 53332690001951)) (node (lf 3162391) (lf 7010501415318493364236) (lf 3162391) (lf 3162391))) (node (node (lf 50031738724379) (lf 1116998270033264704) (lf 7969885243834116915238) (lf 50031738724379)) (node (lf 106115691372719) (lf 837764093791649836) (lf 106115691372719) (lf 106115691372719)) (node (lf 128108608643239) (lf 1144042956669141078) (lf 128108608643239) (lf 128108608643239)) (node (lf 3547567) (lf 7674593213570546450452) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3219847) (lf 7305766419586253045782) (lf 1204363)) (node (lf 1035927981061849222) (lf 1144050653854679160) (lf 127557308973136) (lf 1035927981061849222)) (node (lf 15638143173) (lf 136347495612468) (lf 15638143173) (lf 15638143173)) (node (lf 1657385143260282928) (lf 7674512142180183867400) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 94567664820362) (lf 136347495137291) (lf 972868789715271718) (lf 94567664820362)) (node (lf 16040452267) (lf 1035911484024651800) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 8634103147273783115830) (lf 1728595) (lf 1728595)) (node (lf 1007725) (lf 7674755336560062316552) (lf 1007725) (lf 1007725))) (node (node (lf 10268876933) (lf 100064618610742) (lf 972878685588357156) (lf 10268876933)) (node (lf 9076653869361651826838) (lf 1116998268757737500) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 139652943691934) (lf 8486529200181396406336) (lf 139652943691934) (lf 139652943691934)) (node (lf 3473693) (lf 936849886958714892) (lf 3473693) (lf 3473693))) (node (node (lf 6375596059) (lf 139646433067019) (lf 909828291207708714) (lf 6375596059)) (node (lf 1581121) (lf 1053936877918847020) (lf 1581121) (lf 1581121)) (node (lf 9076843046387410583718) (lf 1144050653250650202) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457357) (lf 7674728321559367811092) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630683653) (lf 9060122635) (lf 747685509408800794) (lf 4630683653)) (node (lf 90068884478223274941366282) (lf 774702705234247704) (lf 7969930293024530235454) (lf 90068884478223274941366282)) (node (lf 58829979623499) (lf 1144039658134208564) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 7453178234893030866952) (lf 679987) (lf 679987))) (node (node (lf 1433739) (lf 94567328858156) (lf 114361558630480) (lf 1433739)) (node (lf 864788446912544912) (lf 1143997876692271128) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232641470535) (lf 102261024456762) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162371) (lf 7010429357724455305228) (lf 3162371) (lf 3162371))) (node (node (lf 819738705199775878) (lf 864793387331960843) (lf 8191327236412815376420) (lf 819738705199775878)) (node (lf 11585104751532957909034) (lf 128649974726684) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15772459235) (lf 126450683084876) (lf 15772459235) (lf 15772459235)) (node (lf 3391789) (lf 6051207677487115059220) (lf 3391789) (lf 3391789))) (node (node (lf 106113677861009) (lf 136348770959446) (lf 855785096081817648) (lf 106113677861009)) (node (lf 5033746499) (lf 1116987273641721900) (lf 5033746499) (lf 5033746499)) (node (lf 131407411962059) (lf 9371999958209550696550) (lf 131407411962059) (lf 131407411962059)) (node (lf 3539291) (lf 7453178242589612261398) (lf 3539291) (lf 3539291)))) (node (node (node (lf 581639) (lf 83569326358539) (lf 828753601236353050) (lf 581639)) (node (lf 24741897609229) (lf 1116976278525083672) (lf 8781650087062056714310) (lf 24741897609229)) (node (lf 12249124497688531386380) (lf 864791190053584950) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8121147447) (lf 8191093033839028895752) (lf 8121147447) (lf 8121147447))) (node (node (lf 10035389090457605734408) (lf 5100699659) (lf 936859783905542218) (lf 10035389090457605734408)) (node (lf 837769598262853778) (lf 94563100622876) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1777817) (lf 1116994970223067194) (lf 1777817) (lf 1777817)) (node (lf 3178765) (lf 828747003226963980) (lf 3178765) (lf 3178765))) (node (node (lf 101715094462601) (lf 1144016568994218042) (lf 882806693175001126) (lf 101715094462601)) (node (lf 69823350956091) (lf 94563100688428) (lf 69823350956091) (lf 69823350956091)) (node (lf 127558718603460) (lf 126450683035734) (lf 127558718603460) (lf 127558718603460)) (node (lf 3391803) (lf 972865490375082004) (lf 3391803) (lf 3391803))) (node (node (lf 15235063971) (lf 136348770959450) (lf 7969903263730184568880) (lf 15235063971)) (node (lf 1459221259480481796) (lf 1116992771199516724) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7315693645) (lf 96767761621040) (lf 7315693645) (lf 7315693645)) (node (lf 3408231) (lf 828752501456273430) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 286739) (lf 3391859) (lf 7453277321781414592534) (lf 286739)) (node (lf 1026915284114751620) (lf 1117018061242564708) (lf 909835988728627270) (lf 1026915284114751620)) (node (lf 14564253893) (lf 6040420404) (lf 14564253893) (lf 14564253893)) (node (lf 140203773452463) (lf 828739306377019400) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1663115) (lf 5771591691) (lf 747687708834709540) (lf 1663115)) (node (lf 3154468903) (lf 9371783742546483036184) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 100062001315894) (lf 16040714443) (lf 16040714443)) (node (lf 136905775456441) (lf 909828288926007304) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013723795) (lf 837769595577647158) (lf 828759099465662500) (lf 12013723795)) (node (lf 135802505339063) (lf 1026920777309929500) (lf 135802505339063) (lf 135802505339063)) (node (lf 69825364451415) (lf 1035933474257289280) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293463) (lf 828753600296828940) (lf 3293463) (lf 3293463))) (node (node (lf 85232590957989897410068490) (lf 6040420363) (lf 8191264187117543702566) (lf 85232590957989897410068490)) (node (lf 105015911309487) (lf 9150422824656682041388) (lf 105015911309487) (lf 105015911309487)) (node (lf 135805324288199) (lf 128649974775898) (lf 135805324288199) (lf 135805324288199)) (node (lf 3342661) (lf 7453250299084138692628) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 3441021) (lf 7453367393773962166294) (lf 1597587)) (node (lf 2617548809) (lf 819738698689249304) (lf 127558248497246) (lf 2617548809)) (node (lf 14564335753) (lf 126450683035700) (lf 14564335753) (lf 14564335753)) (node (lf 958563) (lf 720658412878348296) (lf 958563) (lf 958563))) (node (node (lf 647185) (lf 139647305891868) (lf 101166882226224) (lf 647185)) (node (lf 1450033) (lf 83568924213272) (lf 1450033) (lf 1450033)) (node (lf 1728659) (lf 9371981917422762115126) (lf 1728659) (lf 1728659)) (node (lf 14093884496544902529118) (lf 8191291192222633558024) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 47830836387863) (lf 1026920777309929483) (lf 7453340379872779288612) (lf 47830836387863)) (node (lf 136901614297241) (lf 126450682920988) (lf 136901614297241) (lf 136901614297241)) (node (lf 193520556818512) (lf 9372062987713613070400) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260711) (lf 1071957875780075532) (lf 3260711) (lf 3260711))) (node (node (lf 10805829787) (lf 6443155467) (lf 7453367404769078444074) (lf 10805829787)) (node (lf 21475369008) (lf 1026915279752052780) (lf 21475369008) (lf 21475369008)) (node (lf 15638257893) (lf 1144039658134208608) (lf 15638257893) (lf 15638257893)) (node (lf 3342673) (lf 8191264177221939052564) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074084997) (lf 83572212072472) (lf 855771900465889306) (lf 11074084997)) (node (lf 129204361732267) (lf 9150359763266782461976) (lf 1071984267414585406) (lf 129204361732267)) (node (lf 129206509461699) (lf 1117021358502264884) (lf 129206509461699) (lf 129206509461699)) (node (lf 2023603) (lf 792721504474628104) (lf 2023603) (lf 2023603))) (node (node (lf 1695879) (lf 1053936880133685292) (lf 130854233047150) (lf 1695879)) (node (lf 105564995960976) (lf 1116976278525444120) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232641372183) (lf 1116994970222952506) (lf 52232641372183) (lf 52232641372183)) (node (lf 3318163) (lf 7674512144379207122956) (lf 3318163) (lf 3318163))) (node (node (lf 13745439023113) (lf 102263910219834) (lf 828755801064947750) (lf 13745439023113)) (node (lf 94905178124557991190806554) (lf 126450683084828) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15504007363) (lf 1035953265466703948) (lf 15504007363) (lf 15504007363)) (node (lf 3375413) (lf 8191029990041315360788) (lf 3375413) (lf 3375413))) (node (node (lf 105563922088080) (lf 6443188235) (lf 7305766433879904206896) (lf 105563922088080)) (node (lf 15235326147) (lf 9150638997438796218412) (lf 15235326147) (lf 15235326147)) (node (lf 130857656139978) (lf 666609718919331852) (lf 130857656139978) (lf 130857656139978)) (node (lf 3375457) (lf 792721505414152214) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1630343) (lf 1116976279532273688) (lf 828755800259641370) (lf 1630343)) (node (lf 11068532859376786292748) (lf 819738700165857304) (lf 1071984268219891786) (lf 11068532859376786292748)) (node (lf 5436465227) (lf 8633941017687197483062) (lf 5436465227) (lf 5436465227)) (node (lf 7986798679) (lf 828753600028393480) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940557) (lf 9328836660) (lf 972891879459455056) (lf 14026940557)) (node (lf 1387172460461588500) (lf 1116987273641295900) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 50033349713947) (lf 1116994970223116346) (lf 50033349713947) (lf 50033349713947)) (node (lf 3326221) (lf 765699906978791436) (lf 3326221) (lf 3326221))) (node (node (lf 119307280490633) (lf 105562176667712) (lf 972878685722574886) (lf 119307280490633)) (node (lf 69823350956079) (lf 1026915279751774252) (lf 69823350956079) (lf 69823350956079)) (node (lf 127558718357668) (lf 125351037239382) (lf 127558718357668) (lf 127558718357668)) (node (lf 3522875) (lf 7010501419716539875348) (lf 3522875) (lf 3522875))) (node (node (lf 12013887651) (lf 125353386082400) (lf 7969930285327948841008) (lf 12013887651)) (node (lf 1876165) (lf 102260621656116) (lf 1876165) (lf 1876165)) (node (lf 7449960551) (lf 792723702625468452) (lf 7449960551) (lf 7449960551)) (node (lf 3359083) (lf 8191093041535610290198) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1106053) (lf 3375481) (lf 855785094336987158) (lf 1106053)) (node (lf 6912532515) (lf 1117019160485757030) (lf 127556637884486) (lf 6912532515)) (node (lf 15638077639) (lf 128649974612020) (lf 15638077639) (lf 15638077639)) (node (lf 1144045712696787118) (lf 5534689829625983565832) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 42334217674757) (lf 9060483100) (lf 891802896910827556) (lf 42334217674757)) (node (lf 7449468967) (lf 8412580072309605793816) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 1116992771199811638) (lf 1712209) (lf 1712209)) (node (lf 136905708339384) (lf 127555697967112) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 7748434236364146507923) (lf 100060658843659) (lf 7453277329477995986980) (lf 7748434236364146507923)) (node (lf 105015642841239) (lf 864793387331960860) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364418591) (lf 1026926274868363328) (lf 69825364418591) (lf 69825364418591)) (node (lf 3195163) (lf 7453250294686092181516) (lf 3195163) (lf 3195163))) (node (node (lf 15944730714125) (lf 125353386082380) (lf 8191327237512327004198) (lf 15944730714125)) (node (lf 140200551833775) (lf 864785692898099244) (lf 140200551833775) (lf 140200551833775)) (node (lf 131407143526567) (lf 1053967664244621402) (lf 131407143526567) (lf 131407143526567)) (node (lf 3260743) (lf 1044931880505704468) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 3359103) (lf 8191264178321450680342) (lf 872488965)) (node (lf 162730271342600) (lf 83569326391320) (lf 7969885257028256448574) (lf 162730271342600)) (node (lf 972891882010476680) (lf 125351037239348) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 974947) (lf 828744803935240200) (lf 974947) (lf 974947))) (node (node (lf 647215) (lf 837764092583575563) (lf 936845490254381104) (lf 647215)) (node (lf 401453) (lf 1053925882802651160) (lf 401453) (lf 401453)) (node (lf 14161584277) (lf 864793388808405050) (lf 14161584277) (lf 14161584277)) (node (lf 140204310388927) (lf 5534689831825006821388) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 84022336846697872777953286) (lf 1053942377423388726) (lf 7969885242734605287460) (lf 84022336846697872777953286)) (node (lf 1116998273120780440) (lf 6443155484) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6913040483) (lf 136347495612492) (lf 6913040483) (lf 6913040483)) (node (lf 3457321) (lf 7674755338759085572108) (lf 3457321) (lf 3457321))) (node (node (lf 10671579287) (lf 125353654517846) (lf 7674755355251759988778) (lf 10671579287)) (node (lf 106115288670369) (lf 1026915279752085548) (lf 106115288670369) (lf 106115288670369)) (node (lf 1925227) (lf 1117021358502264928) (lf 1925227) (lf 1925227)) (node (lf 3227993) (lf 8191327227616722354196) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221601413) (lf 819738704393715736) (lf 936836693758705690) (lf 13221601413)) (node (lf 129205167022243) (lf 864774695634239512) (lf 1071984267817238596) (lf 129205167022243)) (node (lf 1053955576127045770) (lf 837769592020877366) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 135255098540210) (lf 972865489569775624) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 7600842271574581133446) (lf 100059182432267) (lf 999903581619077182) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 9150611964845915668504) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769431) (lf 1026922976333447226) (lf 66526963769431) (lf 66526963769431)) (node (lf 3514795) (lf 8781316788803793485836) (lf 3514795) (lf 3514795))) (node (node (lf 1261056275853262868) (lf 102263641866298) (lf 828759099599880230) (lf 1261056275853262868)) (node (lf 104466155454634) (lf 1035953265466703900) (lf 104466155454634) (lf 104466155454634)) (node (lf 8634112179769926238370) (lf 1053968763756265548) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506485) (lf 765699907515662356) (lf 3506485) (lf 3506485))) (node (node (lf 2617548835) (lf 125353654517850) (lf 7969876242132420296752) (lf 2617548835)) (node (lf 14161633475) (lf 864791188308672564) (lf 14161633475) (lf 14161633475)) (node (lf 1071985919098699946) (lf 936825696159399948) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3490145) (lf 909815095725998102) (lf 3490145) (lf 3490145)))) (node (node (node (lf 9739988966106397196292) (lf 94567328481308) (lf 909828290133966874) (lf 9739988966106397196292)) (node (lf 95119232770189) (lf 8412535036313332006936) (lf 1071984268622544976) (lf 95119232770189)) (node (lf 5302214727) (lf 1026920777310109750) (lf 5302214727) (lf 5302214727)) (node (lf 16712130791) (lf 8191102041038283653128) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879587985) (lf 9060483124) (lf 6494001601647080685604) (lf 11879587985)) (node (lf 34638307581975) (lf 5771788316) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696388194831515674) (lf 9371981919621785370682) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260687) (lf 882793497290637324) (lf 3260687) (lf 3260687))) (node (node (lf 119309428007049) (lf 105562445135936) (lf 7305766428382346068006) (lf 119309428007049)) (node (lf 69823216705591) (lf 1144008871808237612) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029808136231) (lf 1035953265466703958) (lf 61029808136231) (lf 61029808136231)) (node (lf 3309887) (lf 7674584206371291693076) (lf 3309887) (lf 3309887))) (node (node (lf 6778298403) (lf 128649974775819) (lf 1071984266475061296) (lf 6778298403)) (node (lf 1630279) (lf 1053944574500094004) (lf 1630279) (lf 1630279)) (node (lf 7449927727) (lf 101166881873968) (lf 7449927727) (lf 7449927727)) (node (lf 3539307) (lf 7010510428015306260502) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1597573) (lf 3473785) (lf 972878684648833046) (lf 1597573)) (node (lf 127005875298467) (lf 1117021359509012586) (lf 127556906319946) (lf 127005875298467)) (node (lf 15637995657) (lf 6443155508) (lf 15637995657) (lf 15637995657)) (node (lf 7449976881) (lf 6493920521460625080328) (lf 7449976881) (lf 7449976881))) (node (node (lf 81000834017446539126980612) (lf 126450682527755) (lf 127554355986468) (lf 81000834017446539126980612)) (node (lf 12819243183) (lf 9371810764144247308312) (lf 12819243183) (lf 12819243183)) (node (lf 53331750395921) (lf 1053942375477149750) (lf 53331750395921) (lf 53331750395921)) (node (lf 1040507) (lf 7453367386077380771848) (lf 1040507) (lf 1040507))) (node (node (lf 29139004465157) (lf 100064886964278) (lf 1044931881579446308) (lf 29139004465157)) (node (lf 7010591510958326464662) (lf 1144016568389681180) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14966964382) (lf 1144019866924826688) (lf 14966964382) (lf 14966964382)) (node (lf 3326235) (lf 7453277316283856453644) (lf 3326235) (lf 3326235))) (node (node (lf 156132597465100) (lf 128652189450316) (lf 7453277332776530870314) (lf 156132597465100)) (node (lf 9371810785588751548574) (lf 94564040409132) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 131407143297191) (lf 1117019159478976602) (lf 131407143297191) (lf 131407143297191)) (node (lf 3195211) (lf 999900282278887444) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409392645) (lf 3473791) (lf 1044953870872805398) (lf 1409392645)) (node (lf 32438747504683) (lf 1143997876691763224) (lf 7674755366246876266558) (lf 32438747504683)) (node (lf 1044953874766004360) (lf 139646433230900) (lf 1044953874766004360) (lf 1044953874766004360)) (node (lf 1007699) (lf 1044917586049024008) (lf 1007699) (lf 1007699))) (node (node (lf 1302673) (lf 94567060389932) (lf 1071953479075741744) (lf 1302673)) (node (lf 401425) (lf 1026904284635807768) (lf 401425) (lf 401425)) (node (lf 118761350267028) (lf 8486367067296275890234) (lf 118761350267028) (lf 118761350267028)) (node (lf 140204243271870) (lf 6124985642184786214924) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 84023517546408279781031942) (lf 1116992772475125814) (lf 7969903257133114802212) (lf 84023517546408279781031942)) (node (lf 1531963) (lf 139646433148956) (lf 1531963) (lf 1531963)) (node (lf 7181492323) (lf 128649974726732) (lf 7181492323) (lf 7181492323)) (node (lf 3244331) (lf 8781650055176219508748) (lf 3244331) (lf 3244331))) (node (node (lf 14966579351) (lf 128652189450326) (lf 8781559999676346351658) (lf 14966579351)) (node (lf 106115221553312) (lf 1144008871808548908) (lf 106115221553312) (lf 106115221553312)) (node (lf 109412288176133265261609034) (lf 9371981942711529554020) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391835) (lf 720660612841160726) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 83571944144920) (lf 6272631660065350516762) (lf 1105927)) (node (lf 8633913991695749628042) (lf 83569326587928) (lf 8781587036667273412678) (lf 8633913991695749628042)) (node (lf 42336231399437) (lf 8486340043499488362550) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 828752500516749320) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 102263909990452) (lf 909835987118014534) (lf 5435957261)) (node (lf 12282388643) (lf 9150638986443679940632) (lf 12282388643) (lf 12282388643)) (node (lf 1549291054346977304) (lf 102261024571450) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 3211529) (lf 7453160222693544607756) (lf 3211529) (lf 3211529))) (node (node (lf 101715094462613) (lf 1035930178205564986) (lf 8191147093527231856678) (lf 101715094462613)) (node (lf 855786745484361882) (lf 1144050653250650140) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 13134604253569890156580) (lf 1144042956669141068) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3424567) (lf 882793497827508244) (lf 3424567) (lf 3424567))) (node (node (lf 6644097059) (lf 128652189450330) (lf 7969885249331675054128) (lf 6644097059)) (node (lf 55530505150531) (lf 100062001020980) (lf 55530505150531) (lf 55530505150531)) (node (lf 7315742765) (lf 936831194120192022) (lf 7315742765) (lf 7315742765)) (node (lf 3424613) (lf 127554087469078) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1138699) (lf 100059182235659) (lf 8781505947684724785178) (lf 1138699)) (node (lf 96768634470540) (lf 9371765728147973521432) (lf 96768634470540) (lf 96768634470540)) (node (lf 7449731143) (lf 1144014369366573110) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 7453250292487068925960) (lf 16577781943) (lf 16577781943))) (node (node (lf 1543675923) (lf 126452897726516) (lf 7453232293481722200100) (lf 1543675923)) (node (lf 11437512784544503578646) (lf 126450682724380) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034767) (lf 105558888251456) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178773) (lf 972865489838211084) (lf 3178773) (lf 3178773))) (node (node (lf 7969822190145161576584) (lf 1026926274868150283) (lf 1044939578295173158) (lf 7969822190145161576584)) (node (lf 106115691405495) (lf 819749696624312364) (lf 106115691405495) (lf 106115691405495)) (node (lf 13208400238163494748198) (lf 1053968763756265558) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3440961) (lf 828753600833699860) (lf 3440961) (lf 3440961))) (node (node (lf 6778429477) (lf 139647037456480) (lf 972881985465417790) (lf 6778429477)) (node (lf 12027664488512300269574) (lf 105558888153140) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 69826438291535) (lf 15570763899) (lf 69826438291535) (lf 69826438291535)) (node (lf 3375473) (lf 7969741119849947774998) (lf 3375473) (lf 3375473)))))))
set_option maxRecDepth 524288 in
private def p37514 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30c167541d88de01841e384008df71bec05c541b84c20b2aa0cc0bf01a20b2aa0bc5bb0899505637880b88f231e44412878907c55036a0680b8a827034430b480f905a203c324541186860de2a07c3a7059d503637b87758ff21dd2a05c0d1059d502613082c6a80f040c0d1808506860bdc0c693e526ca1c62a02c3c308e24d2e00a80b926961b22a01c7cb0e854d3e046934ea80304149ff414780d6051a9ffc06b037e05129fcc06b020a4fe23c6c8150f194ff60f1827ea7f704149cc53f9836205123cdc7790f354fde1d882cea7eb1ddc3e5871ca6f34de405c53f380aa09dc9f8c1e3040d4fbe37980b8a7db4f041d7535983c24d629f5c16b06794fa603080db013601dc9f3c6e10dd54f960818136848b0d0c12253e3895213f427953e189fa36ba9e7c0d1279d4f7e0428244a7bb08d49edc737103d4ec632c93b0a7b30ad41d753d781ee0edc9e253d586ce0ea29e9c3ef0acd1d9e41687668e0f1c1c41286ff02454f463fc8740a79f02fc16753bf81da4efa9e6c0f7059d4f2e3d787790ddd4f263a187cb0dd94f1e0768279058d4f1614e82cea7870224076827926f94f0640d877ea77f09e416553bd853a088a9ddc68727731aa440c882d10554ede3aa8737900e1cda9b5c0bf01964daa9dac06b020a051a9d9d2fb0a594ec63308686a75f20ec3dfc82d0f7d4eb62d68568a7574d9439f47658eca20e43bd93a9857a0ea240dc81d10351be637c80b8a74f197416b82ea8d6719ac28286b2a74b0b5c17453a383720e929d0c2db06ee0d2299dc0eb267520de41c883726594e7e078816100f94e7624480d6a6ef03a49bb53898cba4e229cdc0c30c2d4e6603581bd061a050a9cbc171076603c40e4476382e21d8a9c4c2d727114e56123939381724d2c39e473b904a1cea9c8c0e900f94e3e0ed857704394e3640a872c8dc32054370538b80c602e49b1813ea7130ba498c8348a70f20e43b2538581f207429c1c65d05d24cac34346e9904e1ba2951c6490d524a8c40653818db61aca9bfd28f0fb54df602a80a2a6f7209c39e53798de2209437353778112012c05146d18f3602e436886faa6eb1bd405c53738172100437a9371902a1e52398c7310f961e629b7c3c7099e10129b6c10326c14dae026807ca6d3023c9b3c48301ad4d869b080b8a6cb205438553638e16205437a53618dee4b6c09b535f80aa081a99dc08926754d764128706a6b7053403e533d81724cf436e5359855201b41858222a6af1fe438d5355834604da9a9c5af04194d46034807c8e2f209c38b534f83c6097a9a6c8250f214d2e41386f2a6930ed41d041938116064a9a3c0bf058d4d1608281428e5f1c343fc872ea687209c38052cf811e4b3a367c6cf0e614d06025807ca67f20ec3f8c82d0fe1084639880b90d9e1be2104c209003a084299ec8250de14cee02980a2a67301b415481e10445201631286d58daa2012948d2910d094cde00f8031040d4a4e35886db906e1b6c414c8290d511d8e078807c832b022c0ca439f8cc24a4a1cec39f01a20e7236cc6d90ec54c6698c876483db07ac0f68656a66b086c7ff533389ca4cc62d88694a65f061c0cc532d8cc24c72995c8190ea320b43a846d390361b4c3bf83a8a6530abc1d4531f8d5214bc98f882aa64f19e41968698a64b19b435953238ef61d6e41c875aa6430af4954531f905a1f4298ec69f0d651d4e3a983ab0da61dfa98dc837263320e43a7531785d64b4e35492d30ea54c5616a821b05f9204640886488f7b1ef441c8720a62719d435f471581f20efa36bc6d70e291db63e287d90ed94c4641c87bc8f6320e43d8530f86b20d6c171825aa61b155c32b530b8e4a4c2640e87528aaf00b40178556a60f07c4153825aa60b19cc26c813109a54c0e151825aa6031a7c3578623106e20e43ff52ff8d0a4bf629592fb903620743e952f98cda0db417e52f783ca078c1ae52f586b20d7404681e3054a096a979c49125854bc61c28358a5df01a4079807ca5db07340e581b307714bae0848128a55f0f4495752e9811e122c1e88456a5cf056c972c10502514b8e094802d04194b8605f80c30a3d4b7e06180d303954b763cb92db8ff21c322c7c5850b1e195a96cc0c9019e00ca96bc5e10cb6158496ac6a90fbe4b4e40e882ea5a307940f38656a59f123422b52cd8cea1472965c16b02514b2603786950cee102a963c0f1036205840e452c5892a035a7d4c48725853d3e7db8f4f098a3ea2961c1b50a3d1a6e33b869aa583140429752bf81e206c40b081caa57b03c4034817100f9074e05e80cb039d07360e980bf03994aee33a8698a5730b3c95bc0d1039d4ad633b8698a56703dc1db82cea5630a8430c52af811e122c22852ab836a072a290c08f07964aaa28ec52101a61472956c1b5090e148a955c48308a14aa635483a9105620b43be46898cce137434452a78d46111c2ee92a589e21aa43de92a3907220a2950c1e904b14a7e35185dd088e170a94ec6590d0e157494dc8190fbb20b43ee529984da4a5e354874b100e20c294ac6a3088e13da949c6870d624a4640b928f907220da946c6590cca136c344528b822a0642944c6590cce1a22943c4ad095e00ca942c6a505b60d8c1a3528383d20a8c11552818d4613f425484f088cb178c232527f85721794136527d843608d2342c6590d09) (ReplayFast.packedGroup 6 0x51ac8355457a68a06c4145806b034a0d0c9e8948328ae050aa41c28b03b603f49c88231290338940cb8e12a7a302147888f8504ca04040cb824927a206329a2c1b100d6056c9a2546387f2518c8e490b500d606c40b1814328ff006c38d547da8e24542a3dc553006551de3858163234d51d63aa874b900e1d2aa31c07d28c651bea3490a4a8d708c4723546984623952a31c07d07f2518c385945782c6515aa31c3f90e1651860b1916a8e1706c40a4c06b029101f61fc807d20ea456c8cf8083034a0d0c14a81db04961d0c3e5871d0e163c7c8f490b528bf01ac0d88161028547a604180fd020a06340cb8f928e171c2c8e4407d87f247a403e93f521595176239847d281b46dc20c91b280fb4fd4a069055218a0a2c0ed945b00d6059c1168143017e4dac03e943d009e4e440808f74a8b703f40829391287b3bec0cb8f62a82302141a1824b0e861f2c37693910006026aa06c70b21894fd603581b102c250f29f2c26504c63c229c8c085034a0d0ca31818ca3d34afc852470b809601ac9c843f987f21c2c8bc91d121a21d8e116873da25e013c396d2bd23f51c2e396907522b6467c8078083034a0d0c0818065052a076c17b824b09321cfc39e8815104e1c2c3b8935f027e50441be814d074e143c85a91e901e206d40e4472da6764fd4396822d221242b402793e48e5b1cb480d8fd7288608b47f4472d8de6415417b81a903b60214145834304961cfc39e8815104e1c2c3b8935f282205341d3833321891bce05c822d08171d8c0279064817303c417b81a903b60214032828b00d20d0c081824b09321cfc39e8815104e1c2c39686f30ee24d7c09f821d28220df40a6822d0ae20e9c15d850f00fa072405c801f009e034c0da83fd081644e29fac28b00d245448358ffb1e2202140d283430206099412487430f961c740c68197214a3e14078804d02d201f29f2d2bd234d4d6e02580e900d24d6a9bec04b0ec701a43b19076a6bf069403282f727c94cee02580e9014b022405243f987f251aa3b9c0530e37022407580a48933020ca3443f987f212648ad91511ce641ac7fd808506860694081871b031e1dcc852518f86f61aac28e477381c20184042828b01d64ab439e88270de61dcc05c918f08da4b0a3b9c73d104e1dc437980e100c20a2c3b9814d28ed4ab60428089049609240ec826126fa43fa3b9c73f0e7a2054413870b0de651bc09c471b86860214145871b0ff21d04125824903aa0764130935f21fd1c3608181a501c201841a1808505164ab40c7870f231e1c3485280eb26751c360d280610686021414593e50e1a1c2c3fc88150e821dcc12482b528214cee0a692aa8e1f4cec9c5813f0a221c3c3bb837ca677143c286940d06f94ab603080850e321c6c40a87f90e161d049f28249029e0984852933b1f091266a2d84988a471aac2914499a8be0a540328083034a12641a181db04961cfc39e8743102a209c3e5870b0de61dc438e941106fa51641d3918b255a403c9f2814d06654ab635581a501060a540328231057651d28c5c1a50106063ca2e8103201d1266a38919e87f351ac9fa83f928aa516c8ad91511ce641ac788828b010a0d0c03080e1034a00dc13282490e7a1d0c41387cb0de61dc437680b92842026c0cb90a51f0a05aca3b918f28c20a2c1bd86ab09324ab48c5547781c2018414580b90a220deca30c3a703990fe6a30946b27ea020c0d283f922b645447398ffb1e220a2c1a1806104ca092439f873d102a209c385877127ca50440a683a7039a42921fcc1a50106019414a94771d0a467c8078f1f0686076c08180db006e092c39f873d102a209c365872d0de6005410e80b907820fe42b8846d23ba51e6037840aa8ef0a5403281a5010651c41a181db04961cf441386f30ee250441be823105761aaca3ace3901723954a36846d28e7519c7545471846239faa37c50d017151b614a85110a1e508aa35d17923a208c474d53f5a7ea5186835945f9c8e08c483a53f5a8c2020c0d2945f034a020c14a93f5233e403c1a181db020651a60c79463a7a2092a9fac29528c60e9c11893f4a8cf06d429253f5834a020c73f8e390686504408193f5031d51960a681cca8bb0a540d2808304620ad473f8e390686040ca2e546398ce0ae413f8b7ca8c3518483582f71f8d518604181a528b6517e8ad91511ff63c44145834302060994a2ec18f04924f469e8871aa8b70bdc80782311c711dde3e58776a8b34724a2bc2311d1d51568b5945385ee406a3d1c7790f45514602792eea8770134a1d544f8502513607682cea89707fc94e54498362035aa23c0bf0186149a9c9d393049513be27792a2a827034ca09544580964af237bc6f701714e460b39390a887013c95e540780ca501aa20c0fb090a035aa1fc0fb26f3121c06b4b17a6f2027a581cb0306da2c5aa1ec14300364e7aa1dc15d00f950e615082cea86f133426392a2a86b4d3436e46d180c2021c368941c9017202c3c38785075d50ce38b8792a8630f1ca0b542f81f650aaa16c7930f3f209c3cf542b811a0a6c06b4453811e114aa14c0ed01ad4d8e07b81ca8f2b1ab428d46f581724d8c09c46f181721bc437a8825102a1b743ca8077000a0ffa22bc08f08ad509e036829d01ad508e0d280832845509606180d50595508e08182f72715508601b809ea83f)) (q (ReplayFast.packedGroup 6 0xe6aa11cefb287a508c7b154319c2652047129423807e026aa10c20703ce1752a0ac5e10fb14fee3d584a2a7931aec29243cf879e4292416c03710594d56186928b837a05228c8c0551ff703bc0524f85904e4a2c09485630216195c187868f06713c4602081d91ce7026c9e482468e870c3419943cf850e01f41e78f1104ca03749fd8e73006e45ac8c88743029a058c0b58ffb1f0a040c0cb809b231b1bac38181228e870ecc7888037282a1d0c7fd833327d60bc4349918d02a64d54a0bd2db0dc601daa0ac3b31e2200dc7c2819701361bac9b2833305e20c347fd814f26a94fee9d08f85032e00fc04d86e70e76091c0ec93fb21fd50461868148a7f7510c8b552ad8f0a0eaa1e7d2ad046645aca228e72879b0f3c1e68656a7d3069c3ce52ad8e3643fa8e8c3b301d609260d981c881730bf43ad874e80fb01f412492ad017241d48cf8f1f23a242d29e8c6db0d5d47468e881db23163e4c148834305e2069412587410eea0de41d393a128b23a140b5822f222e4fac973c67900b24a2c9738328a74303c40b49391809a4d428c5c197064d02e605c918b21594e3e41592cb8fae14aa8c5c0b920aa092403e82f103b60a24956918b046208b43a08775017239548628efb21a2037413293e326820e9ca1e90eb213205b441385b30679462e123938f04ca3ba205cc249017208b41189109234e510c73f47638f5220aa379c105028902e612492ad00fa0bc405c86f3045a08c483290772886391a379c1db05124e3c3a08775045a08c43798e9b225e013c99946f3846208b40ed93e3074e0ad415d92c71c26398ca2c93412902041496540b984924ab403e82f1063e02e483e8fc70de651aa05cc1db05124e3c3a0937b26ae1dd411880b90ec63a6a05cc231045a02141448065068606949f1837d05761aac9f7846d017238e48c5946d28e502e6a2180b91fd14e3e12582470686099479852ad84924cec9569381a70242d29c4c10502be04a29c0ce85045e1c6c88b536f81de028a956c24926764ab4a34477184964dec3b852ad845a08c4731871b80aa1c6a8bcc05501450c9e08092e2863f0c7c32783268e1b1cc4200424980fa0bc4835917922a2456c1a18291034a1c3478893d104ca09243a0877527c60e9c852916b02d60732386d17922a2456c03e82f1267639cc852906b0e1a3feca30906b0e1a3fec0d881a5068603ac14881c9255a0e9c3a0877506f11c3e0d6870ea6830a44a084b1781022c5a992c69f27011b4623b86d0a5c70a449c84245810a091295cc0e3094520e60439416906b021ca18479589021e52419c295284520c6033938e905f11e49b7482d81024fa21cfc69f073d209e02c92e2904b03dc95c481d81e64d0240ac06f2881204e040942090231a949c448078d4a4e823fec69f264901de03080768b871a842e145c58d4217122e0c6a10b8116fe35085be89f31a8c27c44f58d4613d2278c6a309e1157e32d855e831b020c0c6409f8102027a123c085048d063e041818e8803019c200409b8102026a225c08708950ffe03383fe880b019c202440380ce100a10ec065043904fe031813e8273018c09c413b80c604ea09ec063027904de03181368893021c224409d81020272232c49d08c90bb632e82ec85d7197417542ef8cba0bba174c65d05d1092e042824a889b021c22646878cb21a1a357c69f0d5d0d1e352834689ef1a8c27b44f38d4613ca1a7c6a5069d0d36352834c86971a941a543498d4a0d22345c6590d151ac634f86b08493021412445618cb615822adc65b0ab5157632d855c8ff701aca1d47f9903a20423f4c81d0fd11ece40e87b28ebf20743af47df903a1f7a3ecc82d10251e9641687a48e8f20b43a34723905a1c8a365c8150d951ede40a87b68e072054381479d904a5052363c8250d8d1e1e412879c8f0b1e1c3c2476f8f0e1dba3acc7870eb11d363c3874c8e731e1c39c472b8f0e1caa3ebc7d90fad1f163ec87c48f531f643d447298fb21ca2073c80701cd1fd640387f48fd7201c3f547a7900e1e9a3f0c8070fc11b3641c86cc8fdf20e43f747e590721f923bcc7790ff91f363bc87cc8f771de43dd47af8ef21eba3c7c7790f1d1f2e3e587fa8f931fe43e447b98ff21ee2364c8270d911e2e413878a8d5320d4354482b90661aa2409c82b0d51203641886a88dfb20bc354464990261922366c80d0c91039e37e80e6802b1b3400a46cb8d960052364c6c900291b1e3638014a7c70d0c0d2829106f14d56081806326a94b2e02c92caa77b03a40259350a74b01b49de539f8cba4e929cbc6a327c51ace34f86b2a66701a49cf530783664e5a981c67726654bae0469306a5430234981528b80b24baa228c08f08a102a604480a8844701b41114455811e1152115c06d0455089e0368226844b01b4112422980da08a212fc08d04bd0966046825884b7023412d425d811a0972941c08d2541050e0358142829701ac0a540a38112028a053c089014d05160358144a3d3022c9454191811606423a1c15f27f50fe6036928280fb0fe403e874321a11c0636f88270e02048a3a1c70b02c647ea38ec06b00964e7a03ec3f900fa518ca2b907522b6467c78f8083034a0a541a181db04961d0c3e5871d23d24724a3790b4a907057c9da546f80d606c40b18142a8af515ca3754778a920f6aa2bd47728ae) (q (ReplayFast.packedGroup 6 0x1daa54d3c32131529e0d893c3224a52961db81630391528e9e18fe8a58f4c8c1d4440ba3163e6a0b0d0a500fa102c0b092c71c8d526e0799470a58f03cca3890548e7b03cc89e41618e7a05848ea8e8e9ea34b1c9f746ed9ea20b1a0b0c6ed02c1508e00d93508ddb51c40ed828f0dda4312983c5470acd1bb6048829f076244f41638261048e500c376942282c30584983541b837a0a7c1d8830d07354e66a4d90c4a27b013489e5341a836091a983d1d521893cee0d18fd682c33cec38e8f2502c24af400d93989e7706cc14f930720360a3c0ed806503463cec79252c7858e4dec7a8c261048d3cee034808501124ddc06b826108da4e52205c07d08161cf607980f71ca9102e852807d0e7a41f4723905526fa3ba42058fc7258e33b61db907688170bdc0d4840b27423d42205c28f03b603fc09b870926f6091c133840a8e7b429403e8ced0e7a3ab472a90d1051e3c440ed918b280e3cec3fd8f9b1eea059ca284f3b9e9a3fa4a28816d20353ab6048828f03b650f472a90d10686092c39f936526be1fec7eb473d851e076c042806528921cf474d8343034a462c9a09407049638941308e390e7e1d049bd9345271a1dd49f782f1043a52541be85ff1d5a0a84163473d851e3c4479d873ca9030a841654f3b83b6462ca038f3b02c251449d08f74a893024414781db032e1cb474d94810686092c39f874126ca1dd49af94951c7248860d8815b03911cb69108fa1009a1cb2910c28f03b60d0c125873f0e824d943ba935f1e764b1c1db94951f353cee9d08f4c99db33b479d8e55214a076ca2490a500fa488486854a181aa527e068851ea443076c971940702024884a4d87fb1f35526e0348167103948867a692212035512679892e3280e040476f87fb1d9940e68fd81db25c604047cd4ced80fa42946768f3b1caa0a3c0ed9039293e3cc281cd245051e076c042806526ee0984123937b27de40e4167522180d205b440e503983b60a3c9bb8261048e1d043ba873f26ca49141d393bd21a211b4147834326be0dec35591c90bf240e40b392209e7733b4852828f03b602140328f3b1d36384c1a181a50112092c39f937b26ca4fbc9af846d1c7240a603594489e77429414781db010a01940348f3b1e620d0c0d2824b0e7e4dec9b293ef26be11b476f81b102c2035c1ad88589e770a3c0ed808500ca4ddc0258261048e1cfc9bd93651e764b1c95e91fb26be406a79dc04b011201a49de9333038a035c23693ef034a068c8144ceda14a01f4a4d8e5519da10c48754ced85420a3c0ed806519da3cec79b4ceda48a0a8414781db010a01949bb8261048e0d6c2e9937b27de33b48735245834a4342676c475248a0d0c24d8ceca93f50f41a187fb04963b7c39f949da6ca4d7aa4dc07d01a2073c16183b71e4a4ddc7474f3b810a3cc479d8343034a11d49c95499853e4f32a4bc29326e952561d383b727c60bc49a29454a8e30a7ca08c3b5059d4296a0890a4a8d7014c052541180fa45ac1db8824a58b0ed414f93c6a3d70d0c0d2818ca3cb0e8c8eec2dd06b947561d8829f059d0e0e1c180d6a01f070480751c98c32185c8d9c54d0ba93aae1e183fe80fb01f475591c8a33f04140a550b587861b22755c07d1d56469a78fc4951e3d41d62489478a01f0ab49624f938a8e1752755c07d1d5641da78fc6bb23a10f3e3fd901a80fb01f48d983cf22b63c7c85a4f1184ce3c4278fd19f20ea3c7c9838e85201e3e4c0b5822f222e47ac7c2c0591f09403e0d9900f029a053c8f2500f851e076c080803701b6020c03291eb23ba058c80781a323a947760d991dd23cb504480751dd8202020c0d1803701b647568ee91d523c939ce01b80db1ce54e0616b8346a41f4e7c98c8346a0d7118c04e43cf879e01f48359055260e51aa835c3cf00fa3aac856930728e10f3e83583cf22a146ce90791b32702456aa49c2e923db1d443be83a8a3bb01dc36e879d0d8e11b42388475078247748f6947d8b1651e28f3c72f0439475620b842d084647748f391d5098a0f0c09c8015a5b600528d9d20f236651f2a48c1b3291f058ca085461a70e20a2a18c055015146cea18920f04623aac72346ff884a10648d791b3008e1314091813926ba1bfaa18c3cf20d5483e90793bd02e242d2a02c4cf027d483e90793e5a77a05c4856520f80963aac95e9054a3a30ab430c513d82da4d4286cc1c10a3d3ce6a30839a9d570f3c0ed828700fa08b411890d91d563bec72a9099218a43ac13280dd009e091ca0186ed284605b47c24eab846208b40ed8f392742398ca2c8eab00b205ac7c243c9879251e279cc2871e723c947cd826501ba065c01f8e729e730a1c8e8824728061bb490780e501ba44f470984311e71483e9839430a3a309949f294431c2544f675394432279436611881db00ca0a1c04291d11caa431487593bd02da059c218842b083e3d8c7eb90e721b2437c08081a3280947468e8920ea91b05340e4520f83b60194143808528b2487c02593a1266610c42158f9b2036107c90d92050202068c907940581ca011ca02548b82d607228e8c0eb046208b48e88171290a398aa44c33f0735521e2b89478a90b01540525473a1ce11d423990ed0d7643a2a37d2d1041d51b60279350a8d311c486f546387660742a30c2ad0d79515e1e18400a8831214a3c543b81aa) (ReplayFast.packedGroup 6 0x1bb6a0186ec8e0f0a3c0ed83b70ee247ea205c0f728d5072607b814d0e0e3a6c0d8840b076a0722205c7071d3606c407b814d23f607240ed8ea908153c467d08fb11f5e0694240809a9d373a6c80d4f0981ee0722754c1db051e0d0c12587410eea06941d3837905e2514c0d8947f02853a6e0a78f9a9c8f11cc7d74e25a06a11cc81b40ad815a3954852800300fa41540a680f327220534a28828f03b638940a6945101e601a440e943d1e1247547984e39829a4e42712d35b287a3c42056d0a5051e076c001814d00fa03dc05693a11c8e3d340e4828f03b6019404281a1036606c40da8e9b1c723aa41a1810305ee1c3c24c40ad815a1c1c74740ad9c4a053405690769e9b0ed474d877186861dc4a4a4f119e4a3c448924f3780fa000c3838e8f00fa000c383907700fa000c8528e258e0e053407b935b1c4a09261da82489e633cc4788912e9e134b8c78481011e223b321eac3d507a6195a774c07d00061c1e1db9464815b0edc0e6409b810a0a441a19392800701f48528003013602b473f80db1e2e08bc9e19108815b026c856809b000602b478b80df236e063621891bc815b026ca2291a68137000c852807d0136036c05691eb1dd102b6001809b01b6038c05680d9214a01f40c68efb1e6e3d343838f311e4a06cc1da948a8e0f076c1a1824b0e7e4d949af8edf0e0e3c927a6cf4d1e620ed414f90de9e9b076c1a1824b0e7e4d949af94a4879f51548fd418d8006026c03e818d01c60f3c8738eada18a1fee14f83b121bd0f3e06c9470831b026c852807d031a4f0c1179098831b026c8528003015a036403e822f2956528c0ed834304961cfc9b2935f27863dd47f4409b8006026c723818d1dd2037c8428431211506369be90548137000c03e818d01350c9e0298ffa831b0364a3890c5053e03649fb409b8006429403e8327013606348688e550e7a0f3a396c2f1028d0f3e06c9407079d0636193807d214a000c0c686ffa7423a3a0c6c0ad01b21cf47ba86fe813701f4852800301b202b41938119031a1c7474780ad01b204640c68ead0ff6026a38ec73d1ca90636a24872d031a3a3a193d0a503b6000c05680d900fa1c741938e739ec6040497190d0864f429403e800301b202b438e8327207138968fd81db08150c9e85281db00fa000c06c80ad0e3a0c9c73992bd02e206c400d8144864f3a6c1938e249ce702b437f94451ce6037c7a6923f0862490a7a6c1db280e3d32739cf31280e3b7a38ec1db0e3a50f4868834304961cfc9b2935f1fae4e6472a471da892063404d8f250e3a3a3a04dc1db01361bfa0c6c1db1eea1bfca228f31031a3b7a37fc1db1d3638e40c6c34326be4eac125409b9e4a4ddc13082470e7e47eca4e901a8007429403e80030136063437f91a68e770a7c07b83b5058d1bfe39d86ff1f1d1cee1179109237a0ec414f93c71e2e437c8db9071032e4fac8d78565105a098410446ff876242b407b81b32915063600191a7000641c48d690a5013601f4117910927863c5c0c686ff26be4e24803470782be4fe237fc037282d063688493c31e2e41c47c78101032e06349af90070dfe03dc85646ff9eea42b20c6c0370e0d048607b83b70362072204dc00300fa39fc090809a82c3065c7c793a121590486a4d90ac813701f40018e7f214a46b48d39071034a03cc157873d27ca3e3c78b8101007e065c37f873b0dd24d0c38b816101360274090818d0bd64e7ca3a826c8e77069414a80690106019438493ef26be11b4803816726a20064a2e80d7037e46ea37fd07127ca3c5c39e8f8f032e04040d282950106019415091bf0e764424a28816702ee401c8dc935f0dfe4b6c8db84750ded1cee78b873d1f1e01940b093ef08ea11fca064161807e1ba49a1809b03f60482001d0a500fa076c147816100060a7c73990651dd200dc83b83b100ee1b7439d90eaa1bf03ec16750659ce60a7c117906520ee0ec49e34e73853e39cc86280f7282139ce86f81a3045e4b1414f828f03b60ec4a478efb244239caa47c3b121be068c11792c503420a7c07b82c704c2523c0ed828f048e1cfc37094a8a58b524489292c5218952461d8829f278e3fa4a489098a1bf0a3c0ed806521be52c407b90c4a9630a7c16794af876a431286fd0df07620a7c04286f9295b500c875d0eb048d437e86f91d49ce739cc875c2610591437e07d80f701860a7c87590e728e611d423890ed21be162c30c54aba7864492001c161000601f485291eb20aa41dc7748037051e076c07b83b700ee1b7439d94ad048d47ae11793c320c9000e0b090a500fa47ac07680f7000643429f5c03708c601dc973d3e70139000e14781db0686092c39f87410dc24d949ab822f26be000a910d43d29563f5a8f5c161214a08bc14781db00fa47ac910912f23f63cc486883b7295e3e840b593eb25ce0ccaa57c1971ce652b613082d0a44301f48528161045e47ac14781db0686092c39f87410dc24d949ab935f2442000e00194a929574264862938980b24e22001d43d00054886852828f03b60d0c125873f26ca4d7c3a087750dc201f40b0822f23d65294a4a922129533b7ca53c03700ed52967a68f750817102c7924f7583625292784cf0923163dd27a6cedf23163d328f5d1eb29474f0c89751eb851e076c1a1824b0e7e4d949af94a3294e52a2001d1eb0006)))) (q (q (ReplayFast.packedGroup 6 0x515633394549deb3d740cb8ef4a8231d64a08545585fe1a14a29c6d9104551263b78348a87b023c04685df0bd250f449d544585ae4c5a9f3c03700ee4f9c409543d9f2624c2a16c0c701760b2aa14c6d51019505e3ee87d90c7a1572a08c8230d0d3bfe0cb8efea81f0a8c0f48224a81b0a749f2540b8bbe090c4149387068d07be0f781f10cad501e27e93f98f7e1f4429653f7810a0a1c37c53e583c208929e3c0bf09494eaea16844ca74703ec25242c781ee0edc163539988f60f1c2bb8404a727040c37a43d387a651e29c4c15302794df633486b0a6b703dc9a1c1b301ad4d061db82c8a5c703dc962c1b501ad491614d82caa4870a6c13a924183c6096291fc1b3053e0ed41cd522181e251b28fdc5e120f920de41b8816a3d715848dfd29b0d0d46f622e84591d9146ee15c92a8a37339542e051b78c4a46be36a881e815b02b41ff51ad9da2054c75b519ba75e13ca8c7c3330d310c0e07c80eb1d9d0bee17d863b0605462e22e809ca2a31f5c415512f808e048a884c2a9044543b607f81031d711bd603186f4a1d70174019454f8a9e43a633f8656a1a30a1c0ec8263048d43160db810d029542b60dc8353054a0e6a852c5c121170d84844c23d06ad0b463e288410f861fd42f885bf0c6e1aba164c2d101820b22843d3090efd42161bf82dd06ad420624e9300a0fb14dc2ae50778be6466a838c57d20cb1f943ed50558be21ac281cc5e1105140de15283a2a0370cc434c50078cba20327fdc80d0daa18aa7f4c2d50eb20ba27ebc5010a5939ce2ed8e7289f3143c27c45c38bb2170a1a5c36706953f1e2f186fc9f63141426b852c9f5f0b541b682fe9f4320343fa85c49f3709541ae45c38be2170a7c7c5470b9d3dd61b083589ec71f442954f518a0213d27a6c64706993cee33086849e6f1e2c3d64f31893a178c2334f178a9615240194f11810e02142ec85c29df70ae41374ee98fea20324cdc3610755227e44f85e313353ab612a85d09d531aa431a86849d3720a416b93870699276e12a8356913f227c04180871c4a1c84395931113b61a8c27b86310d513a3e16b834c9cff078c12d4e39810e020471c4e73810e02143a14e5590361fca723d3b90d0938e624e84669c4b020c040819a903b4e5c3b8c7c110361a123a1c5390b890d3e16d8377069d1d06152835327451cb604480eb01ad1c7600d82068c9315f43f586488e0f015c05246ff86860df22cdc05904190dee22e941d102609263748792839306d407c9378831b018c267882f25ba04fa0b0c54d0b9d048601e8401015b50d403b40a3821a517a03ec54d0c2d00d606f804308c6027a001c07d0006028c8a890ad234e03dc01a8f75200d00d601a8e7f015a054c25c91b8815b00d473f814d1f1e053c0909006806b42b40a68069031a46dc01a80df103a3c5a01ad071236e469c079806901060194a2292bd1e2e51c400c803500a205848d691af052a0694231809d0dce1e74236945d08ea46ec8df81b50e0d028e00180a300ea02b482a80ad01464294001807d03921c7474780a301b238e400141c983b63954862814d00d2036440e943d23aa39ca056cf371dd21bfa051c1c920aa072405690a5000601f41248ead0145070e0de8144814701f400190a5015a072412480a3029a166c1bd80d10386041407d828f03b643441a1824b0e821dd4396940f27c50dee0a686f3248a43441a1828f03b60194042837b1fad166e0e4924500fa000c85280ad04921bb486881db051e034486f834304961d043ba859a8e1f1554a3d46ed890e147a124c28f03b60194124870f017e06840e0829f010a1dc486286f907621bb2387c2490146053438786f31e760a7c14781db00ca02143b890c50df20ec4a56470f81460534a0082491e761c3c0ed828f010a019437c9403048e098414f90c507620b22387c46d28e6149a124c0a3051e076c0328085248a092406880bf0e8606fc387923f248211cc37c9403268133b62ba880e8e87028c1249245051e076c86881c30686092c3a08775279e166e1d3918e8b2b16542cd86568493053437982488e1f076c032877101350926922828f03b6019404290d10686026c1248e2506f7040c17b84990e1e43a2124c1db21a24914032809b03b60a3c1a1824b0e821dd42368fd705ee148c1be40a3851e076c032814d04924314051837b26aa076c032874301a2437a3a1d24521a2026c23680fb049201ac7b1918b1df6147c04490e901ae120415090ec86f701940ed828f01464314124814d0e86092492290d101360dec0df8771a1ce11cc874437b88da0924035837b2316439c77d8475011203b487687078542035a1bdc46d049201ac0a68fad0e0e11d47d893ff0542009ca14945a81474314124814d074e0ec492290d10686026c051824b01a206fc3a0877506f61dc4355846d23923c423b8c1010932144487447079c8e3eb2051c3a700d60d0c04d824b08da1d043ba93e305e2050c013801b28b603b406b82c3014509267eb814f1ec5072605690a50006053403e81c90e0e42146768f0901ee03440d981b1036a41f47e3908902a60924843847d082a4202383c14d19da1c1c83e81b31e111c1e676814d1e1203dc06881b5211211cc12481b11f8d092614781db00ca02140d48f50839301f400190a5015a072407b814d049203dc383940b2919) (q (ReplayFast.packedGroup 6 0x25411f8241088509a62d785668007000c13482c711220324062808b1356147c442400384d20b1c44e88af1356220434c808f0116023400184ed018a02ec04584e9102122be4d588c3011a022c1218891030e41ba451c5370cb64a8a44ec675135626c428089cc912b225477084591db9225622e845f206109a613482c70192031c062808b0a3e225433a83a5113641e4900837728e2061c457489b9136274428289ec913713f42878a02912b0b1c445c4e50d3122160c390789103031c43ec029044509a64928269110121de8a8852c84d3061c49588b5287a1a9406480c50116147c48f939709fa1f146f2882a81270b1c43b8093110224940c3808901163b9c04c89188127522c16388770126226c4e88659018e022404680290116061c16d86a520de3b9c7e282690d521dbc1a482f70446419a1bac243088e469a049c8770126196435283750d521d64442889d10fa08049cf4885912a1964352837510524c44047808d1f26228c4458891088e4a021bac08f011a177c2f488a31f262272049c8770cb21a94049943d10524c444928187272e247a049d48b058e21dc32c86a5012617a43ec88190d521dbc16d83750692061c94484d713550dd6a4582c710ee196435280930bd21f6440c866706ea061c4424375a9160b1c43b86590d4a024c2f487d91032199c1ba88859356216626b868486eb0ddc1b0948b058e21dc1ba86590d4a024c2f4882926220324062808f011a4e5c4e6851f0d82192c2ea46898c32175a1bac6590d4a024c2f4882926220dd44ef8859272e26fa1bac6a50bd220a43f782db019203141218539281637842e08361030e17b4a3883738a3e1b0a049c6670cb21a94047808900fe023404585e510561f643eb88190d121a1426b8093137e3e4c4db409385b6090ca05906f200a3c548d3837506e6024c9c9846f08f214ba43bc8b5058e522c06380290446231c16d86590d4a022c43b88bd030e23347e290670d520bdca24481183964132163c81120ba0b1c4428943116a199c35288bd10c62336047808d119939f617588cf8eb2208c34248cd8bce17744668f93119d250e352808f011a39ac15783b11cfa3c1c7c9893b0bb2250a783c6a5126217844a1c65910c61f6432f86611002250c3128ee58bda1afa73ec6670d4a26644314e6b8112023413f49918aba237e3f08754910b0b1c45c88df2916204482e890f110a199c0638089011a00a41118687103e1cdca4781f504fe0abc1d883b7046a516c4c882f71e8a065c76c495985aa047417548df902241744878959023239ac40c875111be390e16a82ea858f204482e82c71c86243a735d28909ae253a726c08f011a177c2f489611f262572721c66711be38b60fd876985aa4e0a221c443088a4d2a163c7690052098400c82071c8609847e080c7058e38b2721c0c70052088c13080bb011a07ec7218e4d1cd608cc165914c9c9b031c046822f1cfa0b1c7264e438176006495e913d1c8621f2771c65906ee0e7a3b4c0c704c202ec16587689323022ca46945a8ed3090c408905d018e00a413080c5011e00640468f07077a0d841d289911dca3b8c1058f931276199c16d876906912646121808f011a21642e986031e3a3d744c84f1d8cce198c49a4f0784c2022400c802907663d2c1a18f1d040e3c1a7a5c261003200a47a54e7d845e08b473e4f1d84ce098c78e4fc9a5a64e7a7e0c08d056e44124c8c88b030e26427aec5eb11dd3d5e40c8751273d3d2e77282071dc53b96044808b04ce098c7724f079e0e09948884f438cce218a3b4c7691ddf206c3434e458a721572721c08d2092390c0cb8f569c8702240468eee9c5b023484848ef8d4a218e32c93ba90b351744514857888e16fa427c44709e12046063802904460cc4a458f43109e204442b811d11b12046198801901764d4406288ef10a6216443181871c5a390c40881cb28f538b605d801926a200a40458fc31c5a086c117886d1f823f242d6820c90230bdc11788109c87022c72182f71c8a0ecc72048ef823a237c47a81871e9604c44774f4b81163f0c10d93031201213e440884f09ca22440988891112a0324062889b0a3e136427e903c9e87009c19880190252522c046808b1e962204442884f10fa0b6c175874f0eb6224416d8f429e973d740138331003204a40638029044602ec9a8948b018a072c7a54f5d921e236416b82eb0eae1ca40cc818712493d0e33981311e860bfa7a5cf551c323d1417b82311eba0ec47ac4f439e960d0c7a1505da916259482e88a9030e279a771c089011a022c771905f04ca418282ed05d28fe24140fd8810a0bb51fc49f80c70052022ca48822320ba07ec482549184c200640148206a8ff24fc16d86a5011e0064046802911a2241432e948f03ea08341748f930eb251fc510548f81120234140505da0ba0bdc7e0548da8f60bdc7df548b818a009c0a5547f8bb21aa22c1c5830cad51ee0459046a8c3203436a86229bc31a94046808b069a3784a304805900a2032a39c80d0fc2156a824c08d01164122512c93b06ee2892a38c9ed06ee2492a32c27f018e02ec167545f803200a41064ee99dd217024cfd4530d0d189e40686d50c4d2666047808d0bb2178c2f0899f1f262662a2ec18713bd4d1635287d882bf057c9a283baa8171a94a05545b8112022c77acef5209d) (ReplayFast.packedGroup 6 0x1314752407d89ca3f0406680cb1d1239dc03e82f51f8a217419783a31dce246a7e2c0cb017a01a40a681d11cb10bd6034832d12363b9c1d98e5880fb13947e08e891cee01bc06780cd00da0bd4196891b043626e433b85b100f90bd60358e8913923f0406680cb12de0bd47e2885d065e0e8c48d836d20593f1606580bd00d605340e88fdc85eb13944b78fc11d1239dc06580bd05ea074442e815321e10bd6197891b11d608c411782f705ea524a73bc06b13920334065806d00d2465c73b900102a62174198832f12de0e8c48d836d22f93a2603584e51f8201b403486750d823a248cb91951cee40043fd815322be21741988eaf857a25ba744c4e51f8219d43608e891d5e033405e8231045e0b3c33a84e50d2a005c011911d1f8716cc1064eaf80d60cc41d8885d046247c40a990129d1319d427286950d823f040348eaf0ff616c474489b9057a086c4b7832d12353f062728f4b00d601bc036922b242a40848b884c50d3219dc33c8f5d9372086c48d4f4b819e032c7a54f1d819e032c0358f1d1eba054c7a590209ebb033c065922b1e971a6433a85249e3b033c06580690d3219d42928e949e2b01ac78380691ca13c1e7ad814f1fa104fe10e872f027d3c160348e589dcf01ac0348e3d05ee3a72770d1991dbb4994745c57724f501f62d3807d0b5139362f986ae9beb4b2c4204de586da1ff46f1c3a91bc31e144214ddd845a3a2a512c0a5050527364e6930490d7086c4354a21819a02f41674a1d870a0ef250cc51f0d812856036806b07260b741944a0f80de430a503c06d00d239bc8ab823321f1280e118822f221d27ce037806d13db15142d349df802e008c10649cd8f621f3a4dfc06d00d60e2418f49b7803a088a4d8c6e30f2e0ffc00280769357097c4b5c2dd06b100ae00f8025005600c494384be92bf15342eb495d8b264f924a7c6050a9a16824a1c0c301821aec30d493f8796114249dc67d0d7d24d60f68222926313b40c7492b8346040c09f492587b2195a0adc15b0289247e147821c923304440a5490f87ea01642b64901901a1fd42df48d98fea1f0a468cf731ef213147a348cd80da089401480d6918f20643ee855a918713cc45ec7bd033522e633d86bc916b198c34248af8876510421f489d8c8a0bb244dc5390ab5224633e83890d81222e2ec85011116190c31c85bf267e1aba445c5010bb20b443b142698a8a09a2442c547049e1742235c5eb013220343d3846a8ec7140427844658ec61192436c5ef0a7e16fa1f9c3eb07e600ca408c36d0755110e02b80a886eb023c04691b280070dd449a80031262110c8fd81ff11b1110e163844306ea000c49885e1126a20443ee880110da19d4445486d858e031c06283a50d1b0ee4049c2af0c49000e00189351022024c352808f011202347c9893b04fe23642ec82af0cba20121bdc65d1f910dd6047948b058e02ec00c868d110a4d4443680c70052088c1ba84430126000c13080c9018a0224015808d011651e44dd8131200a3b6c7e28e37204640641a18075202e0dec1d2901d0cea10b434c48858886031c04982c7019203144dd80970cea0e9450e852513e60ddc28292008d1b086c16380030886221444580c9018e18541638093088600a4111948b018a00ac046867528f20e94448868d113a289444d85ef22a922767fb918122ee45ec2f784c5137d226e0458377068645bc4e68fc3098a41a2448c08d0116454c836834322fd1a2634487e2910b086c338808f011202342ea827f0502174c29a82af03ea17b42be87ed0d131ce411a4443818e024c00182c70192023c044808d088616d47c9861504fe0a0415781f50d1122068a7916b0b7645d2344c0c70052088c3448a19127e288410d85ef22e91a2678e86871032207c3a88737273e236493e890088871a2478e8003058e0324063808f011a110c8d5921f0d0e20643ee88810c2a28542dd92329103023c044808d1f26175450382810a6a17840fa855c8887031c014822300060b1c064808f011a110c44286151f2622042f08930910b031c01482230886204491948819022023c044808d1f2624c413f8281055e07d431291fb10971f7c4014811811e02342f685ef0ba624ea344c0c70052088c1638a19127e110e10d9172879f19dc34b4375a2d60f3ca5794588127000c044808d0502243c047808d06ea25747c989610d4217640498f4312c9024e163837512ba16cc049869686eb00640148559041908fe98482e8812f13a434c40038006025c4b282c7121e199ca45823f06c21a1c333865911723934046808b1032205c3ad87d90d4619043508df51bba378c17e828f03b6068c0818498847f000c163890f1172522c06380bb005208fa120c3ef087508fe15b8223059640248ab82f7238d062e27d852e812f000c48782c71102024c34b85b112be22e406480c70176023c04682cb012e0adc10d915b1f2645344b086150b76458a04bc95d1172031c05d801900520b2c10582b703fa086c87b40938192031c33b867501264b344a7895f12d6226c4b0861b0bfa48c204ac7b109a5024e06480c7011e023432586770cea1a22001c093058e023c046800311a2279c4d2809506ea288204ac09300060b1c4d289e711a2212c047808900fe0064046802901163e4c5078905041e08048318f05224a441c0c4818b012e))) (q (ReplayFast.packedGroup 6 0xe14a6354d38d3e534aa7ac8190d0d077e3ec86fd10324c240ef86868b4316b42a285a0a2ef16b48bb54f38fe253c640086229c9b19a472654ef8a7245eaa76d1fb0c4a08b42be45a18cee1682a75c74f05d116a62d48818a9d3143c6b854e79c86539684383aea9c7007c10654e1835e0ef28cfd19f02fd537e97d868aa6333a3c98c939e906f20dc34254dd8cca30a2a6dc2050ad9536640d93b0a9af17cc9be54d5835e035aa69c7d910324ec27d0c6a11f4153462f086a8a99f1a7ca66c66110c5532e14d82ce9cab141461245c39caa170aa61c65b298553260f482a304bd531e36186c10cf64f22a62c6750d81530e35085db29853a6e3528e9aa98714e47d054c18d3e19847234dc18bc23702a5fd3b90d1552f62ec85e1141152ee330866717d152e635286a117ed522e34f86a118a1517626b8e468137069404d418d8356063237fc2910dfd1b4607186d0a2f71784a454041808245ea445c5f1111524c60d3893085a31764168506b81be41aa9adc29f26b513e625484f89c73178c71c53eb81be4faa122c291048920e623d8838906b11dc41a4795835a1e52418c293106120be033882e873f19641cf41eb83d651728c0c46f230152de0dd8190a96b0a84959415b8362056a04bc331012d21b62ec886ca9670db43fe481381b6204a575c1bb15d54b2e2c392caa96306ec8f452eb8b924baa941c2a3250552be0b292dea95b190c27b54ab8106021474754a9892a3a1615380d69cc73a147318231222d3a16116822f1d09529624e852aa9471a7c35189eaa93b1a94406549b8c9e0d5aa4ac20104e115ae2d686970d2a168c2d082a90616103c2b5949383c2088aa48d29704dd523616e8320a91707fc2ae47718ee24a02a3fc3850d7d51ee1c4893aa8e307f42f4907ca8c70a7411446f183fa17a411b907d0fba1cd2056c02d00360832000c6f100020034056545d860e089aa2dc1e1044d516672a8684a893151c2b4519f8292467c0c0544181de029a9e4c48f054e172c30a505983824f2248fc1db123d35462ec85e30bc2354277fceff20b150f633786650cd63722a05c67f0a8a16829fbc0f3059d4e4e1ae827525e9212e4258624a543078c10551c78cc2471a8c0c3c508b2112282fc35d07492bf60f492a095d704540ca4ae5a0be08c48c046138c262b940ff8aea8c2707ec0fe8afc8c23184406a8612a5af095413d50718a6e47ec2f99070a597192c32881ed1e6f0a74112479188c6010c23883c31e6e1e447554f3788c6010c06f84d907c63cdc25152918bce156a463c6630a6e231c343527b85aa4a8a93cc4a5086d49962f08622a38f4a443575151a2a214ca8d9d3df28064fda8d3c64d0caa0ca28ccc1ab099e04e28c6c0cb017a518a8c0c22f222945ee135809ea2ef15142b3515f903e1a2a8adc5f306da4df28aac75905dd146638887cd0a31454e3328684a29b1a1c99582eaa24b133c4d6511191be1582883c83727613a9e33a86949c2b3a9c22f8e14942b19f450a48cf919e4e9a882c1ff11ed077e31d82ea83bb077c0ee86cca1fb1e5c9b892db26ea002409c50918a72176c2ae4e798a8a15a26eecddd1cf141be2a2856ca0db14dc2ad45a98ea20bba2d2c5a90c9616927a5c0cb017a3d2a829d053032e3be2824c6610d5d3d2e0ba81d09e3b2064757c75105d13a260ff939e9c833864706ce0d032e390273bc2010bd21582502d18d013926c63a993a6932f19d434b48778bc221da03ec4e500f921a6039934a90ab19e4196869680fb38f403e806d00d2005c0118e771d6101f6037806d00d6265c993807d06623d2c8b88699242a408433b906c80fb4c9c03e849700de01a44d88677087a1a3c4348f1d10a926c699386951d1221a24cbc07d092e032c05e806f00da01a400b8023136241240e88eaf087a265c0ff85b3041a281484750498cf240ee19786989d5f214447b84d911d5265e24b806f00d210f42d989ef093a265a502c1ff017a0334167849700de01a421b83dd140a37bc96b4a0580de01ac03482311c623abc73049b180fa125c0378069002e008c4d8843d0b6616c4106903b140a41240ff80bd019a0b3c037806b222a3f94836c4c51eb941a616a9492a0c71d44830c77d1fc70af41d74e6d898a3f8a090c3c30241281e47081ff12f926c603e84970d06033405e806f00da01ac0348017004610f42d9820d059e281c199814d20c226c47198e6d1d5f131475749b1a0c211c4036806b01c6418c7f184c509c21ee44d8506380da01ac119803b1fe601dc26286e30f721382830c06f00da01a4738905fa1fa08cc8ac505d83fe4012824d04904360af44c05049857a2442502c92d0436281281dc8d52063086c47f4e87845a08bc7435005a3f63fde46f82e89f8b0f0c1f14fc3846205547b64e5b9c6a054470f486980de01b40358017004616cc1068e5b1f86214443481ff1fc6131487e4fc3802e008c106806d00d6136449388f713de04c40ff8fe29cb7005c011820d00da01ac034885d11d626cc0ff8e5b1f83054c7f14e898b623a247ae407d80fa38f606780cb0a3d01f6272806d002e008c03e82f51c7a39de8cb822f24f23f0c8a34e3d80d639dc71e903a9dcf1b7c3c583e29d13215426c886b924e086c4f8485590d6215273bc06f00fa131492e8e3d819e02f425242f580de01ac0348eb11c7a) (q (ReplayFast.packedGroup 6 0x174a37515f8fc2457a8d9c2872365541632d9504ac9f395c0a78fda89a719cc269564dac1a1d3a269c13109a613ca93ec7e30e7249f2aa2c36d0be25512b25c7e30fba1e1440083a92c2e1892b24c66b0952143c8cd931cac8f323c1b68d92ac8b5314b14851eac871f7c8fd55f98be257e2b20c2012ac958fe16a86730ff158f60ff8b768d2f0cbc34b53f989b24fe49405151893a4542b1dc2bd0c4958563ec9614a023053c80856398cd619b45ed4aaf8a02141455756378a721702b1ac5f10b8139160ff8e44ac6717bc626549185725242722d53b11be39125ddc6a30d422eea7fbcff71c89202e405862aac631a8c3508d968de3086c378562f8756421c17547138ea21c4ab16c53f0ce217bcb15c21b0af958a698984952989554e20383da89a7554c2695627891a147ab12c8d90b7d588e4c882e8ac430f54a3c55178cb6545a103c56700ba081ab0fc5b31d4d2076332881c859b4e8c07d80d5059915ae2a2856aac3b03541538372ac37125428f56198222051a4e6c9cd0a55585e2f68361262558563be93d8a35f46bc31554c18cb25302b09c2b70c4958462f895a0ac1f0ae440246278572189ab06d31109e5582e35186a11a7d56c627595b0ac13141472648098fae2022b03c361298958161f98566ac0717c4a81552985a654a2b00cafd2bff0c2c1ab503786ba40dc1ac55fd85721892afdc57d0fff1f943ff55f98bde36d25cbc2bd172d57de2d785a2a61f0e1498755f58d3e1a846e555f38bda1af2af8c2ab04451cfe16a931683b30764365873f27bd57560f195c2aa6f13ec3604b73aa6e57545b955998d461a846c750e98a8a43a2754c6a12b31391e754875905d2190431d8e46abdf57bc2ee85df174157be6a485eb178957b632082e8a37346e434355eb8cda1ac2af4c2b704d9579e3318c4cabcb19f419a55e38a7e17bc2e055e18d461a8461855df8cce19945ed55ddabba30d427e8c28abbb14142808c1cabb7303c27e8c0cabb3576452f84db183d576626e84d714b5575e24e8f62a97f1964a5f55d58bd6305aae9c35906b60234ae755d1811602341ad50d7892a4b0a869d0d70a52434aae7c2e305ca00ca987c35b06b20234327930ea62f197498b5525aa4a56eaae6c3850775572e9cb8a72ab931a8c3508da2ab8f1a8c3508d1aab8b1a8c3508c949d53208c75455c38536096a987c385261e0d6cae0c2a70d7d56fe3328667190556f606a851ea5d70d5c9758656ab770e1436055b990524c4494a55b7893a4e3aadac6611cf956ce223888aab630cc434e4bd18bb22f427b1c4fd1ec64a02946d28d1b0d4db6031936cab5f141433585f10d5d42962f890488bfb14fc2fe90a526f92e9e2ec8ba6ab5b17945c155aba43a482c22f8f2aab5317cc98055a785a60ba2258c64d09621a526f1cde30d61558e1bf82dd2ac556960fd82e8ab47143c82455a1a36e4ec2acfc5f30c45567628284d7238d566e28786aeab331a7c3518da4ab2f0b741c98358ab2b0b741c983568d3713ac34d559383f654eaac8c7d90efa0eba233c49d0132119a5e8c5e517a1550e842837f2a8544d67f584cf2269563e282852cab1b1984ac4558b893a450a5d3c5e30bca2e9aaa9c7b30f81531ea639552ab134ec4757d29d1032191475755878c763fda2d4c5a90d1556163598d68ab071974392872b26121aa432082eaab03237c83e557f895213c2a86c5012a1955f608e94f6913b4c2444e557b8a1e14046ba557986ba0d64152825aaaef19843328d6caaeb198c3328d82aae7196472355718ca60d5aab7c1191c8555b633086631ab555ae16e838f06ad4cb62ee8d309eeb4cb40c18f749fd319747f4556986da4aa2ab3c2dd0cf2195aab2d3092a75558ea46832906560512aafc65d0fb11b4e3698686a5fb4bf479d553986da41a28dfc5db237e226a99fd539267e557aab0c1ff20d1555e3ac9556aabf17f433486aeaabb143c6b7555b83fa4a72aacd3092aaf18ec17455558132067a8f2c19123ca0d6aaa9c3852935554628286aeaa9f19e41968320aa9b1f9440b554b85aa19c436655498cc62f8a994c3612651551e46f82eeaa8b378ca814f1d9e3a4a22aa1cafd2919550633a86bcaa7f198c343553d840254ee16a82e8924b0f5c4925155a2aa1aa2a9cc53f0bfa16faa9bc5df0bba2d9aa9ac201013209c27f4cfe90d5154ce16e837f06b154c694b8270aa5f0b54a94552d86da4c82a7bc36d29ed0eb6395878506ba0d5c0c1836103360eb404882af04fd54ae2ee85db1a8954a60fa82e8aa4f07fc83e55258c9e4bc2a91c0910505231e2f388c6aa430e4c33e86c0aa3f4ab442151e583224792a4dd49b0d81547616e839106ad546e1ae951986ae06e40c855178d4214e42ed92d5a5aa157278ec2d51e39240635085390bb62402a8ac4d71ad1544e2d48684a6574cac34555118cd6143c992550f8a5a4bec342550d8a0a3592a85c6590cb63112a84c6590cba240aa83c76d06995176332945c9ec71efc7b155058bc252fa176c2d505d94fb69f686848e87176c3a155038cda0db435855018cf615142d554458d4a1974a224fa19f4218bc31885c5295b236427b4fa190523e8498894aca9ff19ec2d543d987b20f2c2b354598cc6516443654fd9c9a5366a6c883ca9f70c8ca7cc1b7021a0642a7bc7531c85539e15e94e6a98f) (ReplayFast.packedGroup 6 0x198c3438817251e207c36a87eb10321fc43a8806d00d639342f994d7035a0d8428b847906ee249c18f832b109323dc43293a7023a225a23cc8c900be255c23c89f50a773ab412a957088f317cc33185d910da14fc2e0959f2b4211e42be81db2029145e15b85e52b4104ce06780cd019602f4037806d00be005c01185a50b5e27bc2f0900b13fe4ec43308817251e1d6c73d85ab135a149433f8927214a27d48e795a102661ab41bb89571d5a0b2c10588c903fa4472099d00b13fe01b403785a50b5e27bc2f086612762205c947875b1cf626b42d5867f00be249c85289f5239e56842fc85fb103e1b5431588190ea2212406680bd00d601a498e85171d32255c75682cb2d2a456410a85e1045e038c94e91eb27de191429d803d05fe04cc3644e99924e0334065806f00d20cfc16d83a505fa0bfc2678e99045e4e7c47b51cf924e27fc06680cb00de01a415b88c90ba209541d2895705b60ddc17e931d05fe08c42678e98a14b4ec440b928f103e1b5440c87f10fba19842f085390be24154852955b212256842e086231dc606b428a81f7202b03948d94e7b8cc201b403785a50b5e27bc2f080690a6a153494e89f50be25684119822d1cf5402e036806f0b4a16bc4f785e11e9653fca3d8535124e199cb794f4b819a02f4037806d12f20b3c15e90150b4a16c42d789fb13de402c4ff94ff239e15348ab89f52df245747a590a0a01701b403785a50b5e27bc2f085b113f64ec440b95a1251e17c44fa900b0a9a249c33f85aaa39f01b403790152a0253fc2a694bd13ea27bc29a85a512f20af405e80cd059e01ac03485b113f65be48e7915f124e08bcb78969513595be606780bd00de01a426a89ad0cca12948df83dd086d40564bc80bd019a0b3c4f890152df227eab7dc51f0d89405615e806f00d601f427d954113fe17cc8f1912520295be633196f78d0e5bd641194b38f0a3f8a8e7c9790d16205c94782bd017a033416785590d0601b417896f513ea402c43585b522c1402e1788979019a032c037806d00d61534a7f89ad13fe0e8c1b694b3239e133c80556f58cce178429c96f3a89623dab78c06f00da01ac33f96f10b56194c2a6832913ea0d84b2a868b13fe208ca3d8785275225e2b78c5e10bda471c4ff860313ea14e4882915eaddf0fbc13456698b3e5a4a838c66920e11bfe0d286feac6f176cb34489b8bb658da06ec5db1135010606e8040ad831a7cb604cfb8d3e33eaa85c65d2a15056e082815aa4f7197493d44ef8d4613ba43bc65b10ed4d860319360a1fb018c87e4fc3845e3f0a2b5c6770ad55bb601e8076a9cb53949d354178cb6505ab75c2c50586035ab74c67b0c1e1afa8d7d1af0d0d5b9e254818709e54cbe99796e5a6164e9ab71c6bf054e57041ad811303215b8616b96df823a39f2b6ec3b92db70a8497156d9871a0e2c06b56d78bb2178c6ae56d585060a04161825eada714043fe539b81824e6a941c5d1250616aab68c30f0cad5b3e6c38db909fa3692b66c64d0c9e045ab65c6530c960c8a2cec59d0cad5b2633f85a6ad8f152c1018568acdf0b840ca543da87a59bab62c505271d5b0e121826c9e0f3c1c7284cfb8d4a1a8467d4fc98d4a3f22b60c6a30d4a33a2b5fc5eb0bbe3332b5ec08b011a0d72b58c08f2d615aee0e08358ad730a6c15085d0836f06dc0a256998a8e15a4b4c96b780ba159a9a3c0d1268d41ae021906a840f194c0f282068e3b00b438e56b59d62465cb59c23123e15ac61e58032ad5f593c7b356ad81fe04e272bc14f1cad5aae152825e848f16ec12343d787ae11420e1c32503860c82b54c6510ad95a9eabd8d6b0a0a36423a9c75305d13a4e74991cb046245bab52c2a904495a8e156861a9f5f19b47d756a186ce0eaa72fc67f2d2e195a501c5eb04e5042e0858e5f140643e2b4fc1fb04695a760fd939ead370c940888656ad33151c2ea93f10ad15a5e16f9696ad230304061861a82175a44085569785c200ca8acd159099e3fcab4ace83099e38d2b49c2ab04495a46119822d1cdd27a64ff89e909fa27228e6ce97239a5a3e11891729d37197474d568d86ce0db462b568b94ba143c52d568986ce0d1a557caaf157a143c5585687958e13f455d410ba2ae280c740400180ce0002084c1090216195ab30c6612cc15a1606180d303a15a0e2d686770b4d5a061708320acff0b5c16a8c5aab5713f4ad5567d9eae4ec2b3dc753273d59e62f193249bcb0af46f2567783b6026ab3ac36729ad59ce10d8db2ace3178c7fd55758d0e4ec4aba566f8cc6360aaf3c6872762579aa6cc21b17a942062f18862a093536482443838bc642021c0c381070559b62f89300acd7124421e5111a2220ba2ac4c2012b11452628790a4a27f030405f83a2a217442c89f85bb229159a629c85beaccf0a7c1d156658cca1b4ab31c5f1236e3ceaa78c7dd29e15836b068828acc319ac3368c8aacbf378435844d38952134a8cdc66b0a1e12a48cd86aeab830e54ae08356a52b2b2426d8d6e91b3236494a565d89ae1374559545d8cb25172b2dc4d7190159662df88d909e956e635095b8ab0f561c2ae4f758a1e3dd2b2bc4fb0d855956a6c90a4aca7191c2794f759032205c3df928f1eea13caaadc5390bb6556a41bc661106d457e8af855c812b025440b55f389f657cab28c1311fa1207626b881ca8df))))) (q (q (q (ReplayFast.packedGroup 6 0x254617d813311d613f447848c7918e26e2264c96f06da246a17dc951026504be17d84c90266254409748bf8882173a17dc2fb025e04cc26b84d509ba21744c689d913921a7c4d689b90cfe246c16a88bf023227ee2f19316917f193400b80bd014a263432f806b00d2008c25f817d02f60fbc1db89b3041a0a0c2f39589117d27d6036806b232e0bdc81e49f18b96115a4ecc12f02662234264895093a7061c9cb497980de01a475285771d69254632f950e911b19ec09984d7135a26e2407c7d70a59132617d8133025e25e41fe888d13e219ec27e89d90cbe135c3428819099213f444684fb0cb227d43a8865f0c9a254435282d7274e139c40781190a6e12fc1f789d293eb032c01081912a4927c633e867b0cbe19344dc891b135a1a1440c8751118f139c4c688c713df55bc25f49ad819e02f4037806909aa263493c88c787ba0fbc46389b2911b19f432f864f019600840c892f112a20b5c4d6885d132622324d6c4fd124226a627e813110bd25464a584fd12a1267e16b834893271374b6f497987fa0bec097865f0cf619f44bc891b05aa3d744cf830092f319ec09984fd13b204cc27e812f09ae0bec32f8685102e1d6c4bc82d504360c024bcc67d12410bee4758133135225e409784fb09ae197c342881f102e1fac3ad89ad132619f446a867b11fe197c18082fb0c8a0d8436185ed0af926b632f867b11fe19f446a84fb099e086c26b8685102e1d6c40f87eb135a0d841c288db13d30b6c17e49ad8d8617b42c049a992f219f446a812f026623ac26b806f00da01ac4c989a9230e3fe409884e710a126a6099812f12f2264c33e88d511d6135c32f8685102e1d6c4d4864709960c024d4c8eb0cbe04bc09984d712f219f446a8685102e1ec498288511326033c065806d09ce147c8cb49938cfa235433d903092f304cc4758907025e135c79d88210fae04cc475958f120d249e273833891ef15dc8e34095906e0bdc04a915290d701ac17b9020825f04cc097890311d601f433a8505120d21a632f931d0d5e0bdc2bb893d0cfe285a1fec13313d214141fe484990e6141442e412f826601bc036806b025e01f433a86790cee225c27288690a0a086450d821b10923ffa434c9c907fb14044d4421980de01b428284cf0986286c10d9186825f033c065806f00da01ac4e18869025e3fd48b4886b098a14948b7867d09ce24f4098886e825f21a432e813300da01ac034812f10de139c0be8119134208641fe893d137e0c7c51388c906c223da1fec21b05ee390c50b874f0cf64a3c51388c90ff9086643489c3019e032c037806b2032407c2609021124e1492097c9c3026601ac0348017004613640978e37203e25e4117893d20463f9c10d8427041a09a450b412f9386213409980cf019601bc034805f026204b4097893d0cfe26fc50b85251192085c10c8e9507fa4852434c9930266033c06680cb00de26b443489ef09ce0ce433f867d142e149451388c90c3217cc745926693df033c05e806f00d2129421e49ad938604cc06780bd00de01b44d6833909ce2684252849d230a13148c949ad8266033c06680cb00da19fc33e8a170a4a289c464861920ed21a64c989c3109a04cc06780cd019601bc034805f135a24f433f832b0cfa285c4378525144e232430c85f3042e0864096812f24ce3ad41fec3fb07fa01d443449ad8266033c06580bd002e008c10d8a170cf616bc29288c9141a08344d084a503fe562a4c9c133019e02f4037806d00d601a400b802312f20ce427389a1094a127421b8e3b1ffa0fbc117820d1fd525e609980cf019a032c037806d00d619fc33e8a170a4a232480090330aee1864820495790de032c05e806b0042005c4528129039604747a249278cfa24f433d8a170266033c05e806f00da01ac4d084a5093a48448b6901d05ee15dc8fe86b7245123de32f96789193289c28289c2912f246c282894090d701bc0369169099e45c2424c4c11ff1169e16d836305f9145e0fa823d04f511e6037806d00d619fcb648653065104ce06780cd026611e447b884913f6145c2d385af13de17840ff886b13ea185c29c909128961f8c3338759124e4e7c50a895690d723dc23c85170b4e16bc4f781ff0bc221244fd81330c0656344ff4517909227ec23c81330bda033c066864f0cfe19ec493861713fe3b8c1cf851712ae0d844ed88c88b4f21244fd88f708f201bc03685a713e614d42a689ef13ea52f40ff96f922bd212647b847900de01ac00b802300fa21242d889ef041a07fc7f89125227521262a2806f00da5a0a23cc133019e033430c847913f627c447b884913de14dc0ff917b0fc61d649cf8957142a54ec493484989ca587a23cc9f1026617b43318687103e1b5423c8979057a212431244798266033c06689f10cc61864343881f0fd617b440c875108f221ac2be863d0cb21f64424c5e3132511e64df8a15065621244ab41339e9604cc4fd807d09f655044ff847913e217cc037806b112e27bc2d99043224a49a244bc07d09f655044ff847913e219a42f9886529ae0d8444b886b220a41c244bc06d00d60cb418f48658a6e178441d883d107e1f743f486d529d911e6037806d0b621692099cf4b019e032c09989f10cc61a1c40b875b08f227fca3d892710d6219417e82db12ae0e141b94865819e032c1b0837288f3) (ReplayFast.packedGroup 6 0x12ae1fe8133019e032c2928015012a0bd448384e709aa454c40b928f0d8e13221fec01509ce12ac0978015012a0bd41fe84d50266454c41087d710321d4434180cb00da008419e83392ac6563c4b38a1b273e07fcb778a1089571b340978015012a0bd41fe81330cca1a0c06780cb0a4a01b401084e7067a0ce4ab184ab10e6259c16b8848895713548a988170f624a3c40c87510cca1964037806d00d61a7c28286b3238e0d842f682990bfe0ca416985730aee3b744bc903309a210b40d484ab24ba038c422814f05d5211642293608d9b04bc00a809505ea0ff427386c68ae701bc036806b231240042b984cb0d991b1e04a82f10d060ce21fec4d50266454c40b928f019e032c292806b0d8e1324273887302620ff481046c789aa04cc33280cf01961494036806b0d8e250419284e705a621cc424c99311551b1e8a98817251e01bc036806b0a0a1acc8e3921522e20d842f688f7063e24cc2d5854d0be224da264c06d0a0a21a435942f5812a005426a812f11d6132408c82f513921984065806d00423cec467881912961d44ab18e43123514f62a68eac85eb272426a806d00d625bcada8f3b05ea0b4c41183290f0a266a264c015019e032c29283fd09ce032c05e853d10b90bd648d82d512de1324b17409585ea02540a68015019e032c2928133017a1394464853d83960cde0358336888b053406580bd00d6074419bcf051ed2053c7ee42f58042005c04a814d0251025604a84e700290256099886f109201f200ac095019e032c292813300de01b403583370d3e005432c8661088a3cec40b928f0a7a141435982f524c2465c81e8f4f13ea0a5426588f701fe06a40a7813703ba479a29ec015066e111404a80cf019614941fe806f00da01ac0349261232e40f47588fb7238e20dc47b847f080603fc0d4814f0f2e4b6c09c4445866e00543308659026601bc03484d707fa11141f7898d1366179ca694445886e125c34392fb0a5d005609983370d3e025406780cb0a4a01bc035801510f2141426c807d05ea3d3ca8489e3088a0d8429e852f0fa21efc9cb81830d8e12fc4528655030e0d644b146c787de268450685e7263d14f6481806f00d601a400b8023092e10dc1f78a0d041a07fc89c84c51fdd111601c884d00de01a402f86b32c9220ec42081010fba1efc3eb92812582125c071843700ee0f741f786dd1342283422292910a7a1b1a00ac337012a033c0658525002a21e643c89c2802b04cc34f806f00da01ac02f85050cd601f417a9261232e40f47a78e07109a00e4265814f01fe278c29687d10f9e1efc94781dd25024e5c35983c7002a4d7a19bc337144e21e61fe807c866f272409984d722a620843eb83fd0a5902560978021002e0254483833710f204a2232c5e308c921e64e48879023201b4035888d144e199473e915305a60b5441189410f0a0cac194899b13112236099807d012e0cbc4c494e7112d21e6099806f00d6135c26c8a2710e601f40b5886b898613047ea4337812a2724097813300d601a419b84d709b2289c439809703a605fa19bc0951392033c06585250d22086204ac12f02660ff403e809511d60cdc4e1486990d645c219bc33712361984407c1192822390a19bc661023201b40358337220e0d8419482dd1296233c1b384dd12de0cac42e433780da01ac18f8361220d02561fe80cf0196149404a80cf0196149417a807d026602f40368219066e21bc26c919721e207441db96b2866f033c0658525066e0866037806b0432408219bc07d019e032c292816b066e43c210cd22b098a485204ac09505ea19ac099811900da135c8cb822f2a250256335807d026601b448188f109ae12a48cb809511aa21e447880cb00420644846818711b654cc0e990f0825f04bc03e867507f904be10c812f0266203c26b896f025e074c0998219101e137426b84d500d601a4475885d111a05ec4d689c9023253dc4dc867f1235203e097813304321354035806903a6270c26c886f02fe579419bc9c30266033c065806f00d623242928fdd098a439217dcde12d410866097865f05f6086403e95091206231c407867b0cfa285c49e82d5066e21a4099806d00d6139c0e98fdb0a5a429c6f484cb19da1f42434c93d019602f40358972866f086403e812f101e19f406580bd13b2074419b8a0e901f0bec10c880f09ce04bc10c80cf0196149403e80bd03a20cf4865480f819e032c292807d144e04cc037806d00d649848cb903d10d2203c42048c785f6086403e89c2843304bc17d88c7026603340658219138619d433c83a3112e27241b684e523fe1a3c925497390de074419b96508433086417d897293b301bc27381d321c525ce09984fd13c51a46037806b2426133c80f42198266141409786750cf219dc4a0869109d6141450d806d00d6086499a46918cf204cc28286751282032c05e806b03a221240988fd10d223f6a463c133130a01f433a89890a0a25ba17dc12f118e0bec4a8c13312e613f44b748c785f604cc32f864d12a21a1440c875113b227fc71b83fd0cf638ec27e88c7123538ee17d895113b2197c34288230f0a20643a88683025e2484a9d81f5066a01b403483af055e042a71bc85f09fa21724ffc2fb13b2197c34288230f0a1a0c09780cb017a01b4034814d03a20ebc19b8e510462428a4ecc67d07f9)) (q (ReplayFast.packedGroup 6 0x40ce94d91faa063059419150198bce217a09dc0ff02751da63338768a02b30dc0fe8b6c978307fc0fd8bc0a017191417447ed8db21fb2800d34d0f693ff62f0885e952b2a545654ff9a86a097271dc5e91c753f2612a9084887710ec7e487069fd706a4b564fe78a6e51ca7efc0e32dd93f762f085e31a613f56533820115ad3f2607780e908793ede0238fc49ebb2abcb438ad09e9719fc19446439e96111c94f864329593d2e2ee84472cb13cce2a685d09e2b095412b820a9e0b19c4b154ef7a2e6408c17b92029dbb14fc2f791b89d5f06bc9b14ea5a76e5a7a74cc1b5035e54926eec3852c5253146ee93129d2b0d54a5892ea9cd30b54338821b2b4a15f43f2874e9bbb5b74ae6484d8bde21344364ced8a9a180c2e84a9599da180c5668a9514ea5bbc5648ddd1c8a297a676c67b0d7e2a547348ced0665381e35292a899db3774b778ac90cb60e1452f8a8703fe3f2254ad6ef1592381c52f8e691d2a2b34301947b152a0cf415e931306c247b46764e95adde2b247348ddd0a7242443ed87e30fde1d649cf8a870726565411e85c10bda4c4ca3d833c99db0e4c6764e8b85ae483a734ce69159e16c44cb4e7d83fa424273dc109006539a652f96ef159237746f44e5986420c940de969b0289394e1c283b89c77080442f4e378bda51ea703c1ff14bd37a60ff885e9bbb5bbc2f08ac89a5b180ca3d4ceda73e2a1a65fc0f1039515ae2b5931298db1254b6d4c458c065502513c3770cce27a4a2993b0943712542468160942f06ecb5d49e9843627a2508ca111bba39a2508ca11046208bc88f4a11a20608cc8b04a0f85260a3c1439162940f199427e92fe93ff01549b749f5971607fc5b149d986ee0b6c1a3484f8952213a02dc05b025127263338686937309541ad8357022652da4b9c9731de526b66968cbf06ee31b24d4c6110c2a1254360498d854e097a2d3c6710436169a4bed6d90d8125e682881971ded25ce0cb904c92cf07ec0fe8c4492c7258c5f081fb1701258e0ff81fd16c121f643e80d692af08a4112831303d9252e01681288273040c09c4941821204a249bd2d10b3524ce246893e925b161c32b4921878e11dc200490b8132293a483c1bf0291083e02e803307da083a47fc47508fe3cca47bd16905ee47e2377c78f0ddd23c602785670419236e86990d491ab2c3410d8b4e919f15149d648c983d20a8c1114143820a4dac0a148c7a926013c0609350836f04340db48ab809a4b92452c48b07a251e244bd51f29ad2236150941f256121e6965940d0ad921ce240860090df018c032830090d717e428486ae90d30aac114485f90be18dcac3485f9d5e1a1a42ec4fd0a59083e02e820e90a3123422848498be641f442487dd0d1b0d84400868c909b11643114849a9ae4dfc8fd4847a9e616fa422c05d2d611ec627d960707551b3603595d3021a00ca363c577242d1a460d7808b01f24d9a2ffc1b3269115ce0f682268a6307aca3c962100620c4c11344d188fa3aaa265c471098a3aaa264c0f500d207049bc425d88ee0f1c1ff41f184ba09640f885ce895706aca024445803e114219bc5470ba10bd624e931e843313a495d41dd876a54dc296405f83ba017c42e80cb017a0bd40e58f1483bb077400a812f019e032c10c8a1907120ce217ac021002e04a210cc33d03bb1394099812f002a017c475807d03ba13ec360801700464aecb0f918d136608340ff909a83bb13ec35e85ed09aa14a4753961f0b6226cc4dc85370bc253c48bd405f802a04bc037806b03ba017c03e92bb09f61b048c6886b231a0bd403e405f8266017c222821902620cdc437444589ae1364437421983ba017c178806b0672407a0eec4e509aa086443781dd066f017c099915310421f5c4d4852c83bb005426a821910de017c42882d503b9086610c8133019e032c05e84b90a3e23c40e584fd066d0ff61b095368433017c10c813112ad086602f82d5002a04c426a81dd825e033c065945506c2286202fc0cf0196147c00a813300be13f40ee88911241077602f80bd019607440ee806f00d2008400b8219099e394c0a781291ec1086602f80bd0196074400a81dd043201ac7e8833d0d263f7a10cc13309b2032c05e83fd0432235444881d105e90ff609783fd2b76224448543fd8266136406580bd00d601a4010801703a204a4b5742f580de01ac1fe421982661364348812f019602f4037806b04320bd40e883fd9fb6133c87142f580d601a444886c1127a0ecc332964f119d086616b8ea7298a0d8410c82f5264e587c2d8892d20ba24ca17acea705ae587c2d8897d140e40144c0421985ae032c05e806b00d20e9cb1781d12c9d0776099805f09fa217a02fc13300fa017c437812d89ae025202fc015025e04cc06580bd09b2017c10c90f103a20ecc360405f80fa005406580bd00da01a402f812d127a224450a898503a211144b1811929ca396411890a8825b04cc26c8095a766454a02fc13309b201f4a8480cb017a01bc036806b00d2017c481884711aa454c3328891142a205c410882311c2074446d87d70f0a0cdc35293ed07563f742988e592152439425d828b01c20d94265812d08e243749f781dd007a42d200ac12f026601bc036806b002a135404a82f522a6205c94783fd120e141435991c706c217b425588d50652194c2d58e4d11fd) (q (ReplayFast.packedGroup 6 0x8bc3cf8ebd0896078c2dd8ec092570a5c2678577125552d623a847f08f63b3c7658ecd011e20529ebcec305563b542c693e523f14e7676381a91d6e069475c810d1d7606bc0b18144a70b558c24b8ecd1f5a11bc251534185424e722d2cebb0b4a3afc2c48731a4963b0a2d2c03d078611fc2b884010f361b949b8806709aa169476180e1046601dc75e91ad26b20c4476388c911fe0a4476045a5a7ae3aea2c4c57107ee17b409f8e0b01f606bc75f85a5052e08bc7628ebd0ff64d041db82751d8e3b040ed81d102c6108c75b8ec905ee131410e87310b114ace0b29384848f0a4c123518d853a463416550fd9d8a52d475d50eda1fa0ffa0d7d2b31d9e06bc239951e88075bb476441af9d764acc767956308063afc0d0813f036206bc0d98e0b1d6e3ae48768ec701060a5417b936104623b14a728ec3296a3b5aab1c0e329b5556e9fa8e0aaa6f3b242088ed4aa6b106c76a400580ee001420055259c1610cc76a52b39daa4acc2188e0aaa27105c76552b388063afc06882311d863b149598ebaaa1307bc12f54f381c2536e75d813f1c154d261858ec6a66b164c1124403817e03442018eb729b64d2499a8223003a47b68f69350a66b100c99a54db88063adc05f80d1029a536c7059351003a49a411154db88063adc06894e51dae3b14a6d83112925100e06894f305e250d4705934929ca3b5c75d94db035e06d40f093e521da3b4cb3485711d9612ac267847d0e221e6c20154f3817e0344111801d03c253cc0a693511c165394a6d8ed6a9e750d49a454ed88fe3b5aa1ac13f1d754d260d080d11c1653b49f2940f04523af4a6d8ec105e208cc9a48ed7010a0a4c7618eb72a12437c7678ebb286a038c0d790ed26c153b6a7994ed1d6d53ce76a858d1dae164c765847f2a2653cca8fced3036a3aeaa89ce0b017e034411181e11d7a08cc76182cf2a13382c76282331d8654061db8ebaa9e73b2c267857103420bc409e871129cf1e6ca7354db9d7a08cc76a94db1d8553c63e48796a9cb53948d694ed83623aeaa72cebb1daa539476254e7899e100aa72c0d125663b0c310842d1d9d536e05f858d2902503c14054d3801a3b042028571281d52de13a82caa95b0bc411154998b263b52999cecf01f64ccaa2ac1bd0295483e2628ed102ea3aea901c46f078a112a09fced5083e3b2c9018ed7241e3b14a5a8ec2801f15c41518ec100c60a449b88ed50b26100c765400b8a4a3b4a004c1a900c60bdc004937527164e34007821c80130024005813e92570874397892aa8a73adc18cc3191d8d512e2c68ed4a86b11bc23894339d9a2294765542f899e4a22051c1ab034e3adc75c8ebb01464ccc7055367a6ce3b3aa02cec526b23af29fac41f1da94fb62db825ea7cf15c430c53b38a3e3b4a148c08505224dd29d6c1631d894de6144828f1d8650bc760536f84623afa9b3c4171da94d7e1188ec2a69308bc875cec506223afa1e6c3cd21d54cd676283111d6d4cce1198ec2a5f71884761529f81e208cc705529187623b12944c14b1d6d132623e84c91da5483e9078ebf1d8a510c1168ebca41f480c76b82ab0b1a089400e9288a40717b49018eb72522483c7615291a52210ac764847f253e3aac3cc86cf28a23af497d829d26694bee75f82970aee075c10e8ec505ee0edca4c8ec6a407480c76b80f103624b94761933300324bec06a9335a79a4bfe1db8ec4a5f701a4a13942b1d7e1c3476052e58c423b5a960c6211d9d4a7e94f92bf1d6d4a7e07884c5099e3b44769929b82e64aaa948c1711d894a2695e8ec4a4d30c44762430b86163b12933c3c7078a3b2c2098ec8a4c310c476a524b84623b54705920f8c42480e2188ece899311dc2388ecd1d9e023c26451fd91fe3b128fcc2331d7923fe47f81631d7523fe0d081488e1b3b542158ec9083e10c476588ff0aee0f0c386883105e24fd475d51ed82ce3b122c4c577078611fc20245838b12160a672c6a119c947ae294909c9eb717a42f38baa92e725cc7ad49ad935a33dc1b18caea3cf32ac695836319e931ae8f38c6b06ee32f28f3c36d06ce317262fc9ad06da0d9c62f51dda19239440a98fd0a39f4a246554cbb98d20ddc65d51c982a605547a24ce58d461a946724fa7a37a3e9a7d6d1c91f5a117c76751c988c6116476650e5810a43928e3c0db27cd46e63d6879f0895464e2499478a31b503ca068280a3131bd487e918780220ffa8c2d12b22e608bc74b516386ba06e41ab4f97840e0822715c1f525ad316e1b3836d18b5344e7cb8e2b04623e3266eccdd191a0d8c68951618bd609c28afc5e72a691a5e33c86969c0f0d9c70351598bba56e289dc40d0acd449624e85329ecf20ac39481989dff3bfc7b3511da8f210d2882c6612525440e22385dd2c4a13c2872c29126c1438e33b86949203196c480476d8eda13da4afc08f011a257a86ec1f504f943568e485d29f33053c7cc4f599eb23bc40cb904a9dd73bac82281971ea513ce25484f2a0a71a94ac84eed832e3bb27b0d0531ec1434e046808b23b942d61bb9324905f20bca198930a1530b3c13e50a5806200bc173508d8d4217743ec4e458bb6391283bc547005e09547568f9320e3123c2285051811a023c7c943f587ea536a826c25525ae410e140903d81da02921aac3550cad0bae1b3965f2d410b6616c811b05d5) (ReplayFast.packedGroup 6 0x1d475d816315150bce00280d5005e51e20ebc10d1d7200140c78ec3053e3b1c14d8ec106860a7475f81db01aa00ec017937b049616dc2dd84571d99063e9258ebf005a043c0888ed51d8a0c441138591125902de31092611d9d02c600280d5021a3ae40108027034a3aec763813f26b60aa4705936f1d8500160138021031e001476380b71d7e3b540eb8ecb083e382c11880b083af009c010818f000a3b1c05b8ebf03ae3b5c92580b181623b0a0ebc18f1daa00147638111021e160c0eb8ec10c32043c088858329ca18520ebc02f021a043c088818f004e00840d780d7016e3afc76a858308f603640028ec700ca3ae4041803b01fa08f4179865705f21aec76981a70dee1bec9ab87c90f46075c76685c708ad0be60d7905f061a3b12179c6b7063a417a0ebc1a71b9a373c1e384ed126211341a285b70b7a16e4b5186ab286e146a0c7c0051d8e02dc75f8065021a3ae4041810f007603f46e68dcf08da0bcc0eb8ec1062a3b2c24c8ed7092a123c7698ecd034e13b41e386f726ea1bec9ab93710f4624c40c7825d089a0d142ba857905f112669258ec31d8a0d74a0d4315816e3afc17981d71d82076c23680051d8e01940868eb9010600ec07e84910916124c7698ecd1dae069c27685bb0df612643d1833f1072499c70582311d8a506c76142f9898e16e495142f3800a3b1c05b8ebf2ac6002c7678ed724963b0c122c7fb1d89075e0028ec703ae3b1418688fe83af11b406180051d8e02dc75f8065021a3ae4041803b0dee1bec9ab87a301363b5c9258ec325220b3a0c7c46d0801026e23680fd005a124c24a848f1d963b4c76684ed12620f1c3654005816e3afc032810d1d72020c087803b01fa00b41b081a5000a002c0eb9357013611b42498495091e1bec7658ed31d9a1e8c2768931078e0d0c18a844c81370014088810f0136160c76a409b800a002c0868eb9016e3afc088810f005e11ec3ca809b1d9a26ac967409b805e00143ca800b021a3ae4041803b034a02dc75f8065021e044423d86f92806075c3ba935706c203f40168dcd10e61c6430d8ec10d561ad40ed83430dfe091432b809b031e0be417985350bbe13ba439c065035e16dc78a86570b9221ca78ac6b50a4d1e56002800b021a3ae4041803b034a02dc75f8065005e043c088847b0df61e8c0eb935706c203f40168ed31e2a3b34276893106863b0438c85b7089a0f1c3ca4f159d72115c4d5c0650b6e172c439d6771d8111ee23d8ed308fa1e568c98eca88f7464c765847b08ee3b320ebc0050016043475c81a5016e3afc03280830222043c01d86f703ae11c42378ecb1d9a165445241d7800a043475c81a5010600ec05b8ebf00ca002c37b8027004206bc23680d703ae3b4c767943f01ea1c7e76184818462382a23dc6150c32171c35a865683af11cc23e93671d95002e0108027035e0364ab180d709123b3a002c10d1d7202dc75f8021004e06bc76b800501b2558c06b8ecf090a121c2418ecb1da63b34276800b0982075c76843158b6e1c6476041d7a95e3aea005d39929e21e52002ced70016043475c80830076069405b8ebf00ca082c37d87a30df21f2c36780051da6075c2bb8ecb1daa229420b8ecd08223b3c27691811d91075e3568361016e3afc087810d007600b40d788730b6e1c64760891f05e21c7c0a44005841600bc83a8ecb1d8a02dc75f857700ca043475c8083007606949ba86e126e2075c483814d02ce001470541d7816e3afc2bb8065021a3ae4041803b034a1be436783610222043c00d802d05e20c5448f821d0cae3b040eb924b13563af476185471e2a490a105c47f08f650ca005ced7016e3afc032810d035e082c33d867f02921c7c934846d0902002a934c5b70ae23b5c75c81a5010600ec37c87cb0c021ab47698a1b035e149a38fc10d1d7206941b080b71d7e0194087802d0e323b040ed871f048a3b1413081671c1608bc38e8ebc84173b5c0868eb9034a0d8405b8ebf00ca0444087803b005e006c01686570a9a151438c8ec106be076c1a1871f048a092c13085bb1d9a082c75e92cf03fa3b4c36286ad19e91c7e041803b26f64fbc23f847b1d964ba4766471986b2097a05bd269016d1b2e226833f27d917fe0168224816f00b4111403b80760a1401680b7044516764988ecc816f00ec05b8ed705324d2205bc03b050a00b4a2582248167165c2ce403b9d7e0a24761802700760a54763802101634d6c75d403b9d7e0a2476182951d8e0a14a8f803b0bfe3aea01dc2971dae123c76684931d960f1c24a8ed300424de4767828f1d820a2476182951d8e02dc05980b101fa00bc00d8027067e573c1a98eb909da24c438c871f0f4611348c085b71d924e4c75e81d70d9600ec705842b1da9547e14b8ed7091e3b342498ecb078e1254769828f1d820a2476182951d8e02cc058828501fa00b4304825b04be09d419f83531d7a3ae40eb89310e321b2c01d94daa6f30a5c76b81af09124de2a72c6b70b92195a9d6c1ad11fe0c3476353858356069c75b8eb91d7604340d793ad028946f6030852908e6558c3ce87ab255e4e128dcc03128f222948c9846d09223b3476b8ed329ca3afc0f48ec10b763b5420d841f08223b447058ec9237a14a41e291b9257153962488ed308da3b5420d841f08223b447058ec9237a14a41e292b90f5a)))) (q (q (ReplayFast.packedGroup 6 0x3adc0d580b11d96133c01d80fd035e0a84005809b0dea4e2c0a682f71d763b1c1da8f08813700bc04d40b78462536a04dc085010e3b04766848f13e101d60588ecb000a3adc031803b0106068c1798ec3043a53cc2b880751da611f4a7386fa80eb02dc76b80751d8e1aec01382f31d86075c01081af29e60be4a2380d680eb0bcc76180751d7e001475b82f701350bce05b8ed70042009c0d782a100160bcc17cc0b71dae001475b81a3010602c47658063007611b424784950df63b34769879b05f1087605b8ed7000a3adc0d1808301623b2c031803b1d8653cc18a86fb0f36087424784951d9a3b4c17cc3c7099e0ffa10ecec329e6001475b81a30076020c03183150df61f3403a8ebf043a0bdc76382f103ae02dc76b8183005e006c0108027035e4164769834505f202c476580051d6e133c0d1802f0d56146c276835f88a23b321a2c0b11d96001475b81af016e3b5c76181d7043a0bc403a8ebf05ee3b1c82c8ed3099e009c01080d729e6068c01d808300c60c5437d87cd27de1c5c07e802f068a1aac28d84ed13e23b321a2c1af2d220e942e5833f0b390c560028eb700ea3afc10e82f71d8e0bc476181d7016e3b5c0c180b11d9600bc00d8021004e06bc236847d08ee035c7698ecd0d76250c2e582f9874a573c82f421d9d86075c03a8ebf01623b2c04d8ec7043a1324240421d9d86026c76394f3016e3b5c0028eb70346020c0588ecb007603f49c584cf1e3e3b4a04dc1d729e602dc76b80751d7e001475b81a3010602c47658063007606bc10e93ef10660be438b879f099e3b04769809b0a3d08760588ecb0042009c0d7846d08e2035c76780f50901075ea7980b71dae01d475f80051d6e02c4765802f035e035415682a71d8e3b0417b82f908fa11dc7698ecd08ae182c29340b780ea3afc0028eb703ae0d1476194f3016e087470582f7062a3b1a1a2c1d701aa02c476580751d7e001475b81af05360a7c7608ec703b60bdc49593b283af02c476580751d7e15dc0028eb701fa008401381af03ae0d1406c956329e602d406b8ecf1d860bdc24384831d8e3b147698ecd07625224417434580ea3afc39880051d6e01d475f821d1d8a0bdc76380b11d9611fc0d1803b0106018c37d879b0df21f2c0eb8577005e06bc1d883a30d5618042db93f71c160b3c86f80c31d9e115ca0e8ecc843b02c4765847f000a3adc0d1803b0106018c37d879b0df21b3c03a8ebf0aee004a0ebc0b11d9611fc03a8ebf0aee001475b81a30106018c01d82f1016a063637c86fb0d9e1e6c009c21d0026100205ac0b11d96001475b80fd0042009c0d780d92ac6035c767848709063b4c0c68ecc80eb00b405a807529e63cdc7614075816a075c016834505460aa47608ec700ea0be21a2c0b50bfd075e0588ecb0042009c0d7846d08fe11f42388ed71da63b3c155943f01ae03d49eb8e0a816b00b405a82a90616088a05ac00503065b3401680b52ac653cc7678ec3274a0a7486f82e12a020c8a05ac0051d6e15c47638ed50b1a3b5c2c380b500c602c4765847f034600ec04186f901fa4e2c2678ed30f960be476081d7067e53242db8a1b0c0206bc29141d7800a3adc04181a301fa00ec9b0814d00c61be43bb81d706f10be60028eb70106068c07e803b26c2053403186f90eee4f8c0ebc3a7039a3aea05ac0b11d963b5c23f80051d6e068c0418063007603f4017802d035e0bc40c78ec329e6088c46493ef0df2035476087170f960d0c2e884571d9a16ec49886010a463b4a058d3f51c1602c40028eb70042009c17c8ebf05ee3b1c05a81ab1da63aec248935b26bd02d60028eb701620be475f8ec505ee3b1c9fa8e0b03ae02d42b882f100c600ec017801b0042009c0d78315068a3b0c40a83b11d9e0e8c1cd95630d5619ecae7822f1daa3af42c2858b0cae3b5c08a8eb901061be43e586010b6e4e4a1a2d3f509010c5614f935e85f3526405a41d7aab602d405880051d6e3b542c9858b1d7e3b5c17b823108ea3b1c76182451d9d02d60179479000a3adc01d80fd08da124424584851da63b3476781ab010e558c05a83150de902d62428ecf2ac6001475b806308da124476981ab0076122c76680870f3a1b74058813109863b44207841d1d925bb470540b1800a3adc01d80fd016211b4248848b090a3b4c7668ecf0356021cab1938b098654d476840b1800a02d496d86e327ea382c1a28ebf01623b0c17c94f32dda54da058c02d035e02c414e81d6868b4fd470580b525b61b8c11883451d8602bc0584345800a3b5420d8411235a100a05ac0051d6e0d1405a81a31d72044c08a936701623b0c01794790b2a4b921a2c0051d6e03f409b8315a86a382c17cd535235902c60028eb700c600ec01782f9053a0a7c14d8ebf1d8e3b040d4808501624dd4ab19366861b1cbc48f42f98042009c0d782f381ae082e07b8eba83af52d476b859f0449063e14e802d295902c69c69487123d01d61788226800b006c00280c100ea3b5c1508ec305563afc11891ed1c1501d60588005021a3ae40418111021e00ec0c78ec3053a075c03a8ec51daa082c2c78eca84173afc03281af08fe4fbcab18ecf1d760edc2c492b31da101d60eb8005031e3b0c14e8ebf00ca043475c829f1d8e0a6c7608343021e0d7c05880830076082c9f782f31d9615dc3868ec51c16) (q (ReplayFast.packedGroup 6 0x7440429375271a247c1788189004201bc00281af01623b3404780d7053e087476340b19d8607a409f8ec1051e009c7679563286a382c03081d1010a4dd49c6891f0df2500c37d877903b602c42dd829f0c02092c1bb8ec683a33b1476191d52739062609f8ec103b60a3ca1a8e0b1d8a009c76795631d86008403080d508da124424584931da63b3476b80b1275a06ac75b40b1810a1be4a0180b0827f50d4705822f027d009e7618ed5082e008601082871d763b2c013800b1dae11fc76a81e9286a382c0d782451d8a3b1c0e8842d0846058c7688ec91d6e13141e182f70352101496e9388804f084476581e9035e3b3c1158ecd004e3b04046942b284e3afc10b806b1d6e50d470581890da20a540f64189835207b2013cecb03d250d47058ecf04563b34a0e87990d9e091c0138ebf051e247c10a86d105e247f475b4027848e08f476581e9286a382c767822b1d9a50743c9879f04223b540d7806d25960a7443e8027284e175c8428ed701160a4c2dd88351d721b440c48960848f08ac7668ecb1d9e091c143d3c51d7d091e0f494351c1650743c9937b03b60a3c36894391d8a3b5c9ce8247053e5022115cecb1d9e11c4a1a8e0b2ac608440308005035e023ca138ebf0042085c76082cf28723b1414f8ed71d8e4e74148938d10620bc410ec2f72511085e0d78a212855085623894351c16558c0308ec507623b1c9ce82f705224e3448f421181aa008416741eda5223b1a0f4c02128723b5c0f48ebf0aee3b2c0f48ebf1daa0084a1c8ed7052e105c2088ecf1d9207b40d7806f28563b042b888a51d9e11d4ab194351c1606bc7668fad078a16ec2258ebb0f420744370814d2dd907b6248848b1da63b3404384111d92106c76894351c164e148de41e98ae246320ebc1ed0449063e0289350831b013c9f8413f9d863af4089c29b296d02c61658261048d028e238945680cf0abc76b848f1d9a125476983c7010e0754033956308da00140d78dcd1b9e084c0f081e91d7a3b04143826301461be49ba91b328064dc486883ff080216f4a1784cd098e133c3248eb706820c62051c0a3035606b4a29409b9daa46e499a4075835e124403a829d0416233203ac4911d8651e4018969325c901ce23f828d29e601d4760808500e63b449ac945b1d8e0c4475b91ad098a06a48c44075a81e01ca01dc5470ad9002e01d80f51c1643f4005403b9daa43f47618489035e009c75f823124c2382a013c2ab0b1a2332010d2ff1d75004e07d9340801f003c05e846d0949003e00981af001e0a84a1f4013811e3b3476a84772a25003e705800b9d8608c49eb8ebe800b00bc0588ecb000a11b423b835e80130c0c75d4005800a3b5c0898ebf00163b4c01080271d7604fc636871e800b3aec0c7800b1da601d47618013000a3adc0898ebf001e00ec0588ecb0aee002203ac11300e7492c75f401380163b4c0d780132b7a003a009c0b11d96001475b81131d7e002c7698021004e004c0d48ebb1d8e04fc705807304623b0c97183b52d0a483c762407381aa4b0a009c1131d7e01cc7638013053e0ab4761924b1dad004e009809b04223b5a009c0051d6e044c75f80131d8a0bc40398ec701623b2c2628ed100ea3ae4031803b035e4fbc9bd8215031a3b0c1d890ad07363b0419f93df04c20b220c6c2312a49004e0398ec700163b4c0eb818d1dae026c24a86bb27ce004a039c0b11d96001475b84c51da2044c75f8063007603f417b818d1dae026c9f7936100260fec0898ebf000a3adc03180fd042e1b2403995248027001475b803b00c64dd49c6937102263afc05880131d9506360eb81131d7e02c476580051d6e018c01d8577031a08460588ecb02263afc2bb85ed00163b4c0178021004e06bc0428087113e3b04766848d08ae035ca2385cd29fd075e0898ebf00163b4c0588ecb005e06bc06a81d7010a021c7608ecd054e115c76b85270b9a15dca7f889e83af075c76180c102263afc0028eb7007603f400d9361029a08c49a88e0a83af044c75f80b11d96001475b806300760a8414d8ed71d8215dc0428211123d063e005818f1da5044e0058ed30226063e06a81af0a3d044e03a8eb9022a00bc00d8021004e00b411182251cbe161c76a40b5891a4b0a007c021004e06bc06c956301ae121c767400b805a002c75f800f055252b40058ebf001e0aa40028eb7035602c476584cf00ea3ae408a8113007603f401684ab0e221e6c05a938b010a021c0068ec11d9a10141a98571299208ac2e6831b0cad02d601680b4801f002c75f802d1d8e003c0c794f31d860a7405ac0b50ae208920c7cec7031e02c476580fd000a3adc00784ab0e221e6c9b2800b1d7e06ac26780751d72044c031803b005a4e2c148800d1d8210141518571013608ac76b83230cfa1ab44e5418f81623b2c07e80051d6e003c25587110f364d940058ebf0356133c031803b031e4e2c14894d2831f01d475c811529e63b0c14e89570ae202d2007c00b1d7e063c76194f305e2001475b81ab01623b2c267802d044e003c111400b9d7602dc76180b11d96002c76b857703ae02c476580051d6e03f414d829f1d823b1c17b830d0955075e0028eb703ae558c05a8ecf05ee091476341d781623b2c0058ed70aee02dc76180051d6e133c01d800980123b1c76283b12799002e05b8ec3000a) (ReplayFast.packedGroup 6 0xbc414293608b970a9c2e58e7e8fdb0aa411447cf89ba1e66a6f852c8ef31f3c61d8c17093a178c3bc8c0909ca57843f686951d4e19e43cc47ed8ef230242d98c43057a196c7fd47d58a0a37923d9c4e920751de661d8c250f66135c26c8c4f0ef229923d9c7b30f9f1fb462747b38f6631446128c3b0a0a305c24e852b0f9e4a3cb04930318911de661287b318a219ac61d8505066256c41e787788f67309461d8c170f6613f461847b38fda313c3fd8c3b093a205429587d50daa1f4c3d987d10bc61fb46278675184a0c342f6947b0d7e2f941c2930517ee18c49a248158fda313c33a8c251876135426c901b14c91fee2cf8a648fdb305c61d849d1876309426b8a0718611f362ac85b48f9717cca3047c98ce227a23d1c6590fb11e7628290b48f331e646288e5518751e665f28de518a1168633b85a113da39e415594928f2b10fc1e4843c879f16c41e747798b6631243978c428eef049c1f884be861b178c18641f3843e07ca398c64505f91cbe2f988651c991c7e15c87198cd60d9c9ea8de126391c5e0c3960c8e2746dc343470d8be60e7a37fc5371e091bee2f286fc8d3716c434d46f98b5a2152377c5e52bd11b462ec96628d9f54fc365d34510311b2610090048d7717c42f98dc48d6737242f78dca8c93026494b8272862b0adc18a46018c0605822ffc5d50b9e175e15386188b8f02149ca45bda14a0f520abc13102ad16eeaa3907c8b73551c8fd432583fe551c8bd41d786460c9415481d68b4b111c46c85be8b3f19d404b44cd899a1b022ced32305f916561c284cd2b75164624e96708b1f0ddc5c7458983fe15d20c5c5ed0c42062c3624587900616163f48f04813b010c1f186ef013915d632e880d0d521f843ac85748af317a410087dd0ea215d6805855c8ab7135c8a9452786ce1aca291c32b077d146e16b911089df163443444cd87760ee463686be869320ec3b387bf2ca60d22264cea108ba3a7a263c895205d12ae07580a6893317c444d418d84ea0632240c67b0d810ffe79c86c0815f1e4c36f83ff015e01da23dd2af086e114e2418450889b034c9e344238dfa18f42ad440584aa41dca8d440393d21fb478243fb8bce17746e1439b820e06421bcc39b06f213946c4437987360de425c84d50a3a0fec6a18d611a9a12a427484fd155a100c63f93050f661f4c42e4403955a306c08e8f69039a0cb47cf43fb87f60e6c200844709ca36ec273821d15c510062728da682af04740ab87131c850fee1cd84e51b950e6e1cd8db91b4a139c57083fb0fa6206c94643fb89aa21746c3439b9d52176426a94be86f32d7459a8b4b088e2d5426a95d7167d0d7eb468c64868b17541a0c48f127d0c6e18d83411c9e08bc8504341846608b4725431ba1263924118908e86330d4c57543158bca17cc425947086270954140430d893a188a185c5e3299d0c0e32e92a885f330b45b59471185d0bcea99908506fe0434a078328855b1a1c9ed8236854718f494e42978cca358a146c5e11bd10a1e57e8f4a84c719943318d66849700bc00f8128848f2f1c24e8ba8848b120c229422b811e1234962421d89fa4fe2005c00b1e423c341318f18842f40747ce814f1d2108566b385051b1908460dd962684170b74b3741edad2617420f4d0411d6a053c7de41d18cf206dc19141af85aa5b7a0c4c5eb013254c209fd47505d103ee2ec95e2816f192c9e940b18bda0cda04dc4a91ee9024e969959280eb3ccc13d85ed012501ce12a85d480cf194c3258320804f11cc0d6879c801f0ab49a1400b8016468c133911e801709ac132910c8013184430c848f0ba9001675d800b01ee3b0c002828b1d8e0a2475f929f28090016002800f1d96002c06180091d7e009c23a846f1dae3b341e8947d1da9009e00594351c163b3c07d935e8013002ca1a8e0b00123af4999800f1d9611cc23a8ed31dae167c03a400fa86a11c423f847d1d9e3b5c0078ed28013078400580c1044a3b544ae858d29da3b2a002c00500e63afc185800b286a382c99c8ebd04660022002c00b00120014a1a8e0b046608c40138ebd03c23afa013c00b018250d4705823104463afa002cec700e63afc00580050013082c7614005800a0214760800b00123b54033940e800b026c75b81a90016036406094351c1601849ba93710162009c0028ec31d9208cc76a8ebd12ba4f947658571014502c6004800a800b50d4705800b017a02ec00280271d863b14183831323f207841e6409b800a06bc0a590eb00e7009c05b8ec2804f082c005402182ca0512005c021001602dc75f400b8042002c1558ed72582002c1558ed7004250d470582331d7a3b547628417085a108c7658ed11d921694039400b80da0084a7994351c1601840d780271d9e4da4766808701363b2c23b83c70466002c75e8ec51dae4f949ac949306220a342b88ec71d6e06a49b9409ba6ce009e76a8021004e019e2c692e4804f026c7658021055e06bc97d822500ce2332010cec31daa00840138ecf01623afc14e809b8b26026a058c0271d9e3b0c010806f035e0624058847508de3b5c76682a1011e035a058c1d1031204fc760828f010a50d47058ec5004e3b3cab18ec3004201bc0f48061035e4dd49c6891f05e202c476b82a12872035c16383b12ba102c676181e9027e3b0414780271d9e558ca1a8e0b00c2))) (q (ReplayFast.packedGroup 6 0x5bc9d08ef503c23cdca2d82252d260bc4068812b08fe11cc25084cf001a04f40728711217205dc85844a18942039485944a188e606ac23a84a1210511fe0a69229242206ac267813d0e2243bc3cd847e801b462400690ec89431884825447581064db2105c657032b12341eb4103855a10c409b858d02da07840278475032a040c2cb969324510656156804f03c24d4ca2d410388ea1284156841f026e16349d088f1009e07842cb940f044a5a94b4980d1217e0bc40b6814d020604ae083820b06ae0652081c0e502563b1c265810308e24862081d3610206416a265c085010641ca250c2ad009e07849a9940c88eb0ab402781e126a60784a2d96a5044a035406885ed08ea19f4b7d4475826e16340b682ad03c2089406a80d11e6e10c49d0847488ff11fc2628eab21b511d629292250c4242ea156c1370b1a05b4478812b1dea0784463945b2d4a3c7a0bbc79b09a105be09b8ef5009e0784219816f26a2030444a93e4826f23c40958ef503c2013c7ab945b044a5a940609351026e10cc0bb8f1e826f07847ab945b2d4a5a4c49d8f57009e078410684750b6604dcb49940f066e01c41564475826e07847ab9693281e516c027822501824d44106833703ea084c0388474855b1acc41a81f504260ab223ac6971e4104de25081e11eae5a4ca07945b009e08940609351041a0cdc2ac814d050a035417896a51e6e23c477a87fb0862107c265925f23c63eac91e91b524a2039407f81a91dba04dc23a87090f163c541e084568997131478c84cb246a476c8d8925303520394042847123113c6609d813d03523e8a265c3c30e121c443c5879b1e2a132c7da47fb83c23bd479c44a183c23d5cb49940f28b6013c11280c126a2083419b96a511e204ac77a81f500e2128434b8f1f288643cc1098f20894307847ab945b009e08940609351041a15640a682f11e6e23c477a8431083e1284b4996a5281e49cc8f9924d1f76470c931847101ca06a407f80850ff51286b52940f1e323da423f81a909423ecc8f791c101fe021415f87fa894311fca07862123423e548eb808501fe011c1e187fb026e1284384878b07c93da6923862123a53c6678c925a94431994510409f88de117425193cb013d130e26284c323c13d5e0f0804f26a6231a78cc62123bd3b7e76f84cf098648da76fd239098a4922478cef503c2163476f8f19112a0784027806928b608940a0820d018e3c5c4784f199dbe163477a81e11e32516cb528f5702da3c7a7abcedf0b1a3c64a2d81e12d4a3bd478f81771e7323c432884be9e431acc41a82ac9e3f5b2c4784f199dbe231a786c9f1097d3b7e0f08edf044a031ca2d858d08663bd402780691e1a3c640a0802b00653c6676f81e12d263cdc2188ec328863f647e786211fc13b0e80e8ec320113c5602383e69e1b16349d0815d02da3f4276fc04f0b2d3b0e3109024918f3bd40f08895809e08342a288f08b331994431459783c24d4a263c895098e3c3476f458d809e4d4406093e51dea07842cc858d0b2e23c22ccc8c7083e1662463c8c7009e4d4406093e503c23b0a786c46320693b0e761820c8b33013c9a880c127ca3bd40f0859911e13c26257865688eb11c423a846f24b13be601f819723153bd602781e107de083276ec1a921c93b5e2f18dc4984b151c61285fe9dab1a843ec4ed38cc63b72768c073091e3ab2767c055041938ae1578e2a9d9b1a7c3528cfc9d97155412985d09d93054c8534ec79d8e068c0d4904e9d8f3efc0d28fd29d1b3e647464ec584aa09fa761c5af28150926498824900692c7e04694a8960b020c9f44b0396062c1458f400f87720efc0e3800e8abf14dc0ff855e9d8330fc2878c1e9d7f55746d7446188c211642df4ebd9eae1a1275dc38506ad3ae6194832b27fd3ade34f8fe89d6b2b8477a4e7b80d2013473d4ea183fa58f2363d2330d8e45ca74fd6972da131b635f8c6d0d811aee262825c8d671aec3594e9181b63be2742d3b7047539e612a83369caf130426190269cab39546a985eb179139562f485e71751393e0ff8e47ab023a22705c1f5273d37862f188288b3b16741d54dcf8d461a945f74dcd8cb617849a245a786c64b1c2d34dcb8376064a6e4c2bd2ac1371624e862a9b0f024486e41df8cb2077a6b1c5af1cf131ae89391cb045a45ba628c3ab27824ec2627c5e30bc23552624c5d90ef1310e98d8e4c987717842f18cc8986317842c44c258c0e0582594c41722752c560c3964d274d2c0e5818b05962a2ca41bb8b04982f061c08e96e503312c561b38363162930262f9830c97ef194c0eb4be585ae07fc47f4b5d8ca60b84b024b358bb6357a57ec56d082215a2575c5e115492b8663591e694cb043ca2a47fd86ee1ff2510c6670cc2323250dd6610ce632ca4f8c125024e00ca4f6c5e52bf90bce17082f293d319acaa849ab8bb258d24b0c5df2d85212e068884a92871164901477789ce1dda498c4711d5500860d8802091570574455492d81b6529a0a1c15d0285134626084d0906b1a0c41a40ef81de1c1a495c69f2a590e561ca96e2923f1a8c7d048ff8bb63fda46cc65d1c8d189e2f2862690fb1974b1f48738bd25252425c38b2c3920e60a88e56906b1984a1e48338b9e17542498e84906308249fe820c905f03ac38348158cb219746194139834604e23fdc227044a) (q (ReplayFast.packedGroup 6 0x1c569d1871509493e8e5f88367180507b6a0781ec9f43030c3ca4f9d8a9608940334f99818202927cad48504fd081e32982070ad13df606180d3039d3dd61b395109ed3137426b8ab487fb14b41fe83aa9ecb503c9f2827a99e71a946794f579d7e362a0f8c1f10ba50a1e16e837f2a664214a7c82869e9747a497a4ecf84f63b3c13f41c18382035a79cc891092a51ea79bc2dd06fe53eca9946498bd61922793c37f07753c969cf908727a93c8e2f182409e4306dc194421f843e5b2278fc60f0c1a035a78cc5e322a13c5e34f92929e2b1a7c3508dc299e71a846794f0d931a195a77ac5f106190d261bb96d30a02061c1a44edf8a023792403c187100d3b762f094ce900f20a49c388069d8f181430380d6929f18144a7848b02c13b0616e81bb06b13a7ea7c83289d27196ca394e89a4fa51c272fd48501d60ef2724c4470952061ca8384f6812b135c04a46cf8cb21b3a45ec8bd09ed055e26c81569c7b0e2433e832b0999387e4d486be9c2b1f6c3f7889a9c27418c7444ddd893a51826edc0c1256d31b6724909b02a63f2a504c3b514112d765ae8c6d08ba11647914c6da40a118c79240238046385422c84631c252d76793921b08be481a5aac6c121ae1afa58fc4fd263d287ea27827a94330e14add961b0d7d2856a58819105ca4baa076c0ed014d005600a8b1e827b005409e4595802a1652506c0151e19003e00a800e9413005463649f1802a27c2503c0151d3d20ce00a883293e700545ae49e3802a3772266c015099908ae00a822a93bf00549b443cd802a0f32422c0151089004e00a80129387005472f49bf802a3c5a4bec01512f9083e00a820e93670054b7549b1802a5b62348c0150d21268600a96b0870300541c0498d802a5a5a4a2c0152ba50fce00a83f28e5b005439641c9802a072249ec015201d035e00a80d680670054019491b802a4a1a478c1831ecd23ae3f887e691c30af476b409589fa0252463c1f52a2d22e608e89b0854b07fc29b82d52a9653aa12fc25f131a0a9435f48578a9a4a0a095d09102561f8a407c2552ae201ca387c0a90886015401d44c98132376a0eed17b057a592a099c80113d904be32b80cf802a1c3a065c6030a7902c611e80b0817b180c45c40978d464a92037c353032501b6267824880bf03dca6540238992384200ac05f00460054097809680d70fbc01d40698bb252fa012c5dd10ad005ea5295f30619005602f8015002e04bc06780bd00de01a42738945097a49e200bc1330046033c06580bd004a005c02f8015137e01ac4e1893d03ba01b426a88c7097a02944d0851f08a256ac4f141dd804626fc065806909ce467a036c4e711c101ae0118015137e017c097813311e2203c34288210fae139c011806d00d601a40bf81dd1d25203e0118015137e23c402f813309aa135c46388eb101e246a4c4c4d7140d26168a38eb1045e465a4a2c023019e032c035806902f60ecc50c449f893e4d2a481cf7d1c3e08bc7b648e1804601b403580691d26407c1da88e091ef40447ca44799c6608b471841d3845e3fca066c6150d79008e011805e80fb04c47ed40238046005c47b81d308f2083403e832f019a02f40368069059e16d450848fb8cc62512369c5ef0ef111e606780bd00de01a427383ef24f101f60e9867f00fa16bc4f9407d91ee074c23c832f00fa23ec50682bd0da619944d948fb80fa0af447b81d308f20cbc03e88fb120607fc1d4877d13031f743a8900b22f523ee03e84790bc237a4b3288ea88f301f415e806d03a619fc037806b06c23d2c32985ab0bda11e42d788f7065e261448188fb11d617844c0498580da074c33f806f00d60d847a586530b5617b447b84790b5e0cbc4c28b5500292616a5e8985143e37a450449858c4a20043ee94ef141a26cc4c0c6650e2525162ec85ef0e25090635186fc83a7074c47b89450481074e4ef81d292df3b7c816424180de01a42738240928b16cc19a41d383a6033405e82cf00da01a418d40ab815601da47bc05f019602f4035806909ce073c0bf48e191c201bc03688f705ee13148b748e180d6238480b84c523fd24464b7912291c301bc036806b11ee409a03ec07d019a02f40368069002e008c47089851d8e16cc167820d021523864708e3d130201f406680bd00da01ac03482cf2a7e042c40c881703ea1d44947939f128a3b04488831f142a0d84a6b89889d8354ec4704e3d9c7a3b02763c99700293b0603e80cd017a01b403482cf239938f606680bd002e008c2d782cf041a01f40368069021525be2bb912c92a317642f7862280fb254406680bd059e01f44c2896f1c7a04cc26b8ec109ce0cf2760c06d00d25ad203ec95100f92d56037806d0a9a180ca7f4b37846639d249dcedf205516561c295d10b2923c633286671235231e034806b02f9225616d82d717bd1ffea07948c8ff7585c1d447b3a21e1a4c88d47098c0615aa2cbc5b309ca1a522c6c6790f651496b1687ff0c49118623086228997152c0f0856889431174409447f97824052156cefd032e3d920bbcb41166e143c5aa416f830e3a6a09ec08b29a904deaee8ec1185504ae3a689608207013c0f082ad02060a149a993e482070ab40f0804f02064d4cb524103855a0784027810326a6503a081c2ad009e07849a9858d055a107c4788103035610c409b816d029a) (ReplayFast.packedGroup 6 0x43b67da83cb1f253d7e4bc8f5ea1d7214435e50e5920e1b0286ec193037206ec36045038a06331286dc44f0c12173a86bd46b064e030c85a4fe78c6a3fea739ce7306b13d6e7ad8fe6819b147c06650d18cca198c6bb4cdd8c6e42ea65dc5e70d51316e66e8c5b1975432eb238d149fcf35542f58bca9f4b196c7f3435d86ba458c1cd44c781a2096c8b143a386ae458c1d140239f4a008c0a784c698c717942f08a4898ab31541bb836d1969315662a836718c534961ea92d92c4133c610a85ef29ae5b3a1edc64d0c960f6a66eccf11a4a0d8c6514cb78182030c30c435f99ba0d7c1bb968d196d407e34f93d0842b085480f50c78d3e1a8c64c4407abf236e21e8c3d1080e17fa821d04304f543067a18caaa17f178c2f08d5295d7178c57550bb8cb64b5285ad479086d42b635186a519cd41b635186a519c141669f08d9aa09f0964004500b8bde402a813c6a519e940862f285e30bc22e8a10ac2151b4213f46c1501f842a36d280bc48d0d793a3674690169f733ee48138eb2940702645014a3194623ffe1bb8a3e9d633ac47204fad843628ea7d3c93f0bfd3e967d68fa71f49386e70d822d1c390aa615489569faf15140de4f2989261af208bd355022d3ac6775822f1dd93a1e0fe86489ce706dc18f4e65919213bc19b4d3fa2de054c7fa40098012174264ac5d10ba6023c0674c8984363bb2632d3a522120ef259bcb371d0e3994118911a966f457459b9100960f451c8f882331d6123de583823111ed2c1e7c4814f1ffd057ea2a815e84cf43e47878267229d2a56900902105ee45c20bfc17f0775288606080d10395245e80f922b1e52484c911806d2411245613a95d490df00e401b800490bb195425f4775899e4862391c13119411bde07c84a48b530a8430a45878b0e0c32281ccc309fa331a24fc6630cca343a1beca9515a10aee2f18c7a8517179ca6740458516011464f8c89012a3252145c0450d420a2c82c94bf093e0aea145c04505160aec1be8c7509ae31c21bec6a10bba127a15dcc6909ae3192145c261008a1a84a5f868b0bba2c1c40c88211046318c63a8917122a2f6439187d70f0a14b41d583af0a6611cc0d6828b05761bdc01387750dce140c08f8b17033631cc0c38fd706f9140e34588190e4616a4020819e893f218c51086590dfa206c34386650cbe203436a882b0fae56fc638849d061a4c847fd83610315108e1bb94d683f31a1c40c881b0fba108a0acc08d01125192022c15906761de43b481f50cce1a1c40c87511c860464022813589ce0bfa022c33b1ce63544333868710421f5c0228d491a6a135c42e8d3e808b199c343881b0cb209043bc8b470cce1a1c40c875105b23d0c40d86590482390c3b48045102e1d6c16a886f10461e1441087d70fba35a4acc8d9713ba135c09a83ab0a5a108c0fc853306d2140c1ef849e9ce70cec3338d050bc6571c431474383ea1da2149c82f0505076673996370e860a4c0ec50478bba2e1a17fc3ef2d5212fa09ac36b026a0bfa637c6a1209d2c462ec87d882b32c446378159156e135c5664c6f82b2137426d8d7316230cec58886a114e21994592c5d910c52c460ac833b09ba136c64146d78bbe1774522433b8d4217647a14159a0e60cec53d8c6f0d16208c3c288210dae20643a88b11075e05643bc433ba0e6199c34288190ea22c9419d90ad14990cee333868510321d44341833b20e62c9454d87792a7607d44118785039a41b2592cb250cce5bd43424b258cce1a1440c875120e6411c59250adab261de2853c23d13b142860ff953a82b30474177823302b1423e32c86fca1072b2c24e8aa697270adc5c950738d4201a2836c3af055e08b413d88c92145418e10d8c06a0bf1a84a5f505b83fe07f45b24fa39f4630fa82cc5df0bba2de2827c5df0fb1412e2ee8ae6971b5afc5c6504792b21de281fc65d21193b061c88ec09df3037c77c4a1b8cca286a397c6690e5d0a8e31a82a29da71764769503b8bb2533a037c1b900dd40d62f0906c94cb16cc05b4317862e2992817c65d26893a561a98e948e2f1a9438b4ee98d423ba21a2c3450ba1074619681d08847196c21144038ce2100a423c5d9108d0e560688394a05b178494e45a18b5a16822d2c5dd0b490a8e35382a2835f199c0d746cdaba21b321bdc6a506f5119e2f58466a0574f645b35027829e40fa80eccfb297d406e1c28e1ea02b597494a45a38cf6168a7e8c149251606c41dd460f8952143c38b417f82fe3f44a2a45a38c1e168a808c44708c912061c28480a01f19943338c84a01717c46df4fd1830204140bf4ef3a196431c77990c1218601b47e84f57aa1a3d5a802c6670cc632927fbd52b1b55317e32a8a16935b317c4d64eed9eaa3bb48234ff38cce55227ecc6631fb1085610a850129d13f866da84dd15b92c1e58385dd1621335666a84db150d3f6e0c1819a99631a7c3508cb09fb319943338c869f2b3e5413d4fd381d609fa50ac1bb14293f3e0fd8f1c9f7b19943318c229f77464c83a86bc9f6b0cdc7c9860908a10a76a07829c9d7319f41908eb911213ece0df8328855719f470f86bf05560ca236dc6db13d12e962f285e317493e7616e85fc9aaf17642f18d5683af0fbc2b741bd8c96194c32881d7020a051406881bd1f390a76112829d04f50b2e1dd80f705953eae06080d50949)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x582ca5f429d90461e1441087d71a920ff468241bd80d60a7441a80891d52218a044c4d500ce06bc3418ba707de15b404486510a96152450684bf067a06f214ec06b0d16206436291ed07de019c341868b102e4a3c0d78ba70ada022432886530c96152c2a48a0d067a3f5c25f829d06f20c841b0883719e20e7a362c06b106a178c7549572870f178ca6041c38cfa0e4c3ff9594832b178c69941358bb2178c69a41278d4a2012092c5cf032a1b1205dcae51ce23982033cd6301760fbc0d7806706fe0e1c03581250762049c2b6856f10f21944329864b2a12070a093c125055e01ac0d7806706fe0e24598412580d60fbc0d7806706fe0e243688124817706bc19580ba824b20d45e894f48177139c1f781350ada049c09286530c96152c2a48329137e4b64692815d017649e2368cb8d04f50ca63288bf680cf01ac0d783ef20de15bc194806716a20ca415783ef0da21354837806b035e264c598856d058a19442a584bf28d65b52598cba717a2200440c868727622dca4c9c2dd2a66293464f4329835e0fbc837806b0dae0fbc36881af132641bc19488190d0e4ec43318fe093270fbc2b7906f065631ba368c3ef20de01ac0d786d10daf224479c91d50a3d1b4663d83ef20de1a2c40c81af06521b44033856e8da301ac63d83ef20de1a2c40c8329055e06bc36b856d058a15bc43c86510ca6192c2a58e9f2daa51ac25f883506f2264c41a8c49178a1b4453985e32dc22cc236bcc7b0d162064194806b035e506436b82dd2a66476c016819086530fbc83781af19f60ca46354cfb87de01ac5e8827b0ada19443259509199b28841de4bd199f619645e8432987de41bc16e9533149a06dc1944c9fa9f20ca6194864b0ad931ee1f7906f035e0cac2b78c6f8772019e033856c863f4214a99940f063d31ae16e9085281e39ca5e8cba70fb12f162ec85e31551070e0e1801b20852e862b684270ad12e362b6854b2d552dce3318b732ad91b5e80e8bd10cc24cac36b431fa9f20c7a5b9cdc51b69019e43c806696a319f4a3d82a113511b5e5a886d6948b19f470f41f385be07ca36bcb73148a2e34b7086d696a32dccb4e8b8c964b5a049ff831e95db19648824a7b871219f42664a738bb229ca16dc2db0699276677180b113b129ce2f18ccc948b412c57649efabbe218a15dc5d90575211e2ec85e316611dde2f285e316f106be1f7906f007606bc4f78c9f09ba29142b686510a6a15242a5877714e629e4537884714f529161f7803b13de41bcae28ba71fb2218a4f7c66707de06bc26a868710321d444f7866707de00ec3bc95e1164927be2b6865113dd06be1f7906f00761a0c522856d0ade194432585490a9615cc3bb8c6b055e1a2c40c881f0ea21b540d78b51174241cc63d91f91b892e869118c7496a32f8c47d8778835f1a2c40f86d510321d445c18b51174217648c08dc5154e06bc5974ba19dae47ba5a8ce83035e2d3c8c08b50970741cc3bc4ae7a30230e23bbc77723ae2832522c3ef007629145d386590d1620645739207170640fc5bc4ae796c231bc3bc4a459ac60fbc2b686510c9615cc2a585490ade00ec3418c6b055e50b450686670d0a207c36a8819174e2e845e29207148928362738a0c948b18ac24e8ae7035e2912635d05f166e31ac25f816d0671417e27384330672042a5e2cba720be1de25d0c6592412481c5e2903f17414826608908d0ef1327e32c8c752412327c90d8686a44740fc64f521b8bba3b52909c66724231a1c40f86d51b89483e34388190ea256943208862a413198c3338c9ca40f07ec46c52058bc617945b351ff8bc630428fecc1d030e2bda8fcc5d90bc647ba8f9d4bb10c53b5676a8818a3df1de45988c7b12b22aa28f6c6590fb253043508d5e932755cca6086a30c822d2c61a8d9313262b1a8f3c1c5038e472a1a2c2550689478e8268057062547860c0817d0362052a777c6351ddd477e22085ed1f1d3a7e74f8358949b503caff46d78dae29328edd5c307620d5a823c5d92b592e365c696bf208d42a626c958e919b031405d80c7019223349a88a108113023404480bb018e42a28ebc08d2085475633e80d10732387a8e9c603066d472e8289188a3874ef4a28827ea3833eac86f51bd958a111c55551b98912121c36151b78422531a741cacd1596460453a4e7195ca39c41168e828f9f1f3c55251a3857a468a22dc98908b64a02893c5e5224d385670a9090a313182c30480d6a1b319ec30180bd0d7e462486c51a18bc635122d5c54d0cf6180c8d08601255e16aa832d07d20ca1bfa8dac1ef04bd46c61c596e8908f17bc223849d108d46b622388eaa3470adc5cd51a18c0646364648f32a31708f489dc4411f25076633d86030c0202f435f848d071a147a0c2c18503b1335689d8cd49dcb3b9418648058cb220128c4c48d0c0116960c384a90b4923ae43688eb2c5946064e4954d2c59457615e880aa2a312744c4513b89ba135c5414cada276322c3378caca27719c43398d809ccb089c73284caa25b0eccb2b852ca24f0adc389512389fa025a88dc5e50bc62ea226dcd7309b62b32404c84b248118a62f2960e8a5714ac4048628a2231a8c3528a8486bb09541ae4dc18bb23702886c5d90bde3ba2884d6430df943f6b358794923f111c48f50f38baa173c3059240a1df19f419193ff0d81) (ReplayFast.packedGroup 6 0x23a691d857722fd0e8e12a83a291cb17b429e48798ab221e2303c2550a7a181c1d148cd84aa0eb243cc28d030a07d440288788ec711043b1418586f2202c0c28d451a62025469d480b86f206142f18015101618e47f1480b9a1a3484a2e86a31a2d136e41187852d410f86a6790c087bf1a7c813428b8a1e136a0c2c28b1bd20a2c1f08015030a2ff4608863910161de435083de9017264c81546398cb21df43bf8eef0fb10a2e1bc8d5107c20de414543e1830a17846f48beb18221a941efd45d18190a2e4c9902083f3276c99492d6830b179c6f485e703f20f7c1f0887905160cfc32c880b0ef21a844318829105618e433287ef0f522bdc60e88e9183e111c8ac84670309202e00a85e710f20a2c4c988cd10161a8c477480b98562dac15c880a919b2ffc600915118050d3624e8fe7235d0a2e1a6828b0ef252e42f3865910c618e43328bed183a47f48ac428b869a0a2a44dc54d13850d362f38de885170a2c2f3865911361a9443186a90c7619943b78fbd19da08f48fe834c9137373c431866517d90a2e2f3889b0d4a533c145480b893a202a44dd4cf17f51bfe2f986fe83f319640fc86370c6a51ca426c69f0df921264c98778900b1784402481d856e3a1a0efc1df0c6a19048a648058bc6304a0f9c55103e51f3e2a990da8b2f29942cb479d8bc656da365c6551e95160e3528806893719ac3ce44758bc22122230c3891d710a9632e82a487f7068c23a41f781aa30920c5c2df13e5049e00c88cc81672244a3d867d07123f24869908505ba54cc71e824d296226a403ac0b3035d005623085e11bd201d40c5947b08c2049c00a85e103ee1de4a5c853928f617b479c8891071219644028ee9055e08f473583bd04fa38f40da8a210e5907de2f085ed0cb2180c0fb866318722fd41fd8c1488c301d40c5947b0bda049c1bc801508c2126c31a94bf100a0abc7358e3d2029126e3438863103e1a9436a8ceb061a3322230c89109f646844cc85e31c7a1f3a00acf39112251ec33e83891f92434c84282dd2a663b044d9824d002a52c41de89a901e2160c0598a10831701d409386cb051a062c03a81270d96577c0fbc5e11b9e218a0c5c37900ea049c1c2849f1aa21b2c6f4837900ea049c1c2849f1aa21b2c3bc81f717be2f64aef849d0d0e46fc8d78819103e20843f886d50fae21341868be30cf6062a0fbc539070a0cfc1308667139246048df929d1032207c0fb87f10daa11844728c11182a19ec24086bf0bda1834389862311360afc24d91b30342147a230c9c910421f5c40f86d510321fc48c08539070a11842f686bf0d8619ec27d8ae7137e308a365c3790d9641b440e900f10c520761bc86cb234230ec2f18b2d1a76061c40e8d308d970e1424f8d51070a196436586a110c63d0c3ec865f193631dc4008ee48d97329cb188f42893f09544dc949a824f01d41bc81270d9651ec2f6902113ea37a4810887908fe408443c8659093e07f431a8ddd16cd27d603a8b510d9523be0fe859916d11b2e093807506f240846f488ef10f207f436548ef91de0e145b08b6d16ce199c4e4849d103e20848d786d50fae0abc1868e53077a17b489684d716d123be0fe88788d9719645b08b630d96272224fc86310f21a940fe89f4824f01d459a947b16a2049a1fdc6a51bb9049e1bc90210bda196409383fb0c6a127c406837b0daa11fc0fd830d17450fee1bc86830bda408409383fb0b6a180c679886287f70de481088ef07f5049e5b78bf3056e049a5a8c89128f619f48428e952a652cd61bc8659166a18d43338c77161e2e044b182b70c912cd659a902110c6483c3518bb6966b40845b78c13186e2f8415b921287f70de41fd44db8952440a24fcb8b056e20121fdcb8b03f637cc4314075893e136c03a837916a237a41fd8b3496a3355478a8daf07f62d4224fc49f051a01d224fc4db093e0de46d78c4f132633d43528b51a8ba35f24dfc4d72949136e1bc84db1dba4ec440c87bf299e46842f18b2d199234ec4e98d3093270954826801b003e142c32995191f35136e24f8edd09b5142e0398ed108a1136e330869f10c60de48d08d512a1a441c5a8904880eb01d41bc8c471836127c61f85e70a162fec26d948b132654cc0c18c29103a30d24c9c5e723e5142e352945d1851136e7e492d729760abc908428ba9ba218a06ec4db09ae137455b4075893e264c9d88817251e207c36a88190fe21f74330826100ea1de484885db01ba239460881f71b9a595424c961110d6142a06ec7dd0ef203742ed8539137d01d614593b1103e1b5440c86611b9a17845f592d704aa0abc03a4b5186c22cc62f6853a8a17142c15f91b2937f1fc42f8846080eb01d438985f31829264e1bc88378616304a24fc379106e127c7ad8ea110f30a8c66e8862906b18ec41a8800906f0de424f8bcb188e07ec7ad8daf11b2135c6be48358ea2569224fc379093d1ffe55290a91a611b4615b8dc48d8b237c73b4273856e09ca24fd021299d0ff6852892486f3358c03343218bc62eaa0ded2e1002906be16e8f2106b1027e06f809e811317942f18b9080cf01ac0d7829d00ce02240de429d8d461a84a8a9598837b196435488630f0a3f8c24f41af8d1602240358659064220843eb881b1daa09048928d8e811301ac044806b0d1606bc0de867d00ce178c2ec829c8643)) (q (ReplayFast.packedGroup 6 0x1e448b4409d88c6027204fc14f1b3d00de970910d22da45c404f852922de00dc158d16904d7106c8b94037a21a45b48b8849d056245ac05f80c1018644348b690a30e5a3c3c07b9157006e0984135826521f2453c2e591ae806f02fc06080c3221a45b4851872d1e1e03c4737803700c203dc8ab852922de11cc06c88130dd64dc4b4782b3162e141c498842722cd0ac6886916d214603dc8ab80bf0182030c3968f0f01e239bc23983c708ba0adc25086eb0dce4dc43c3825d09fa112204fd10d22da45c48c38f0f214603c407b8e6f22ae00dc3d6916b160a0ac404f47ad81e239bc07b9157232e44348b6847301b246fc25187ad02161ba4409826104ca45428dfd10d22da030c23191bea36710ac8b95197a2ea46cc8cb51bf927e459a8d9d10d0c4245b28d7c62122e9465e8ab80f7214545fe8bf9166a30f03ac851517f882245ca582ce6f006e01848ab8081221a45b423980d90182117404f84a304c209943d5810b229e2c14013924120ce0d4c8b2517d883e45ca8aad2a1229d45462e5914ea21b03e48515039885a45ca6d9d2af22d5367e25d8f7e8997132caf84d818cb640e26acc2b703fa3a22344c68928e104ae15b81fd0255312e29f910c93735ae47ca480f9ab236cc6cf8c4b0cba178c24e8b1f1b0114ee12a853b101e26e4a63848f196e4ac47ca514d93b609543298008a27707d40354c7b895221f24acc11d18f62562139c5e504e5207634f865b103909ceac981fb0eaa1d2c13951318cba1bf2896c23d227613da893c69f2ad131be26c8c6e8d370cc434d50258cd617c4acd496f8bb259b23bad2310eea40920e9c1d3166d24ee4b7893aa22b30640fd8ba8a21314146e24df58a0a37d44f45107955a127456841c1890e0702882cc0305722db26d7c4a91b5d252e00e894aa2070214a4b50db8d0e206c32c88630df60c82726cd591c9a358218fd0db12ce07fc5ba42f386fe54cc7e490ef05ba5af45a8819123d2006c017889b05e6192c18f942522050c7e1bf95331f9243bc0c882dd2d7a47a400d802f11360bcc325831f06562d441de92df220711442ff50efa832538286dc967179142ce32c90b2a18311042f68f8f0ef142de2f29612a1671aa4aab8862974719e40e8832d17464c9a1a2c547068a00ea858c2fb0a4d3a9615b821b1d4a564a82fc5e3203d416e16e8a4d035d41662ec8ee89e4b07fc79250578af204ca825ce57273d20d62f29127106a584a818c2b72061024e32e8092a06b07fc377874926121f7cad2864522f540ce15e9538a06307ec4b0c96128ea5a725ccc2bd173140aea09939b039d2e6615b8b98a04f09548f2501d840a080c019501390de01da38cc5050e3140365898b852aaa31f22c7c58f170928c65188a2e8f9b1bac3c693710786028c1f285710f993f9e82d8c0503f62e627f2c28105060a6c9fb4fe18292051c05f94229eaf367c10d8c9695cb2b947ab8d7c95db1a7c576477189ae1dc27ebc5e122113f561c2849e96e72dcc7264fb99f36194c0394f25857a3c92793cf9303ee4902255cde70956374a738c1f506f539b632e91549cc314dc2bf4e5783ea0de2718c46f08b24ae223ed35d269a133c23e918723312b967ab90588987130c8f84a43856e0af452144c38986404c260900c83a7074c5728e31045a39c42628e329c6339842628e3095cb2b9411982311cd938be0d981b5298938660aa8fc302a63d2241cd6af2392386441c8e2e9c33472470c4e35a28e47c4116919683a73c9c2628fe503a638d24b7ce5712dd3bc685b8ef121621e448594b93857a2e4a7d6c0d5283d3a767d68a2e9c7f44c474e822f22f9344e6898fb902a2055471f4fd39192518c13e4f5b924a11427a5c4bf0c9a1a52263c4c7032255e27a1c3d70bfd3cde48d84be853f0a7c9894f279ce24452790c7ed10d24c4a244c4890c310b86170930c9ddf19f41c48b2511213b96a0882ee9dc74bb41df4edd9faa293a2e3d16908fa45c20f9c25103e50f462d788a507a2464c7c741db83b60a3c2e34ed589ca4c9a156c2ad20ad3b06b52969326253ae6a0796a506ad0a4e4128292984b30941dd4e958b6621522a5c54b040615b2743c65107ea246a741c24b005539de704901e9ce73f4c7ca4de98dee10da6e2c69f28ba567426b861d25f907be96881ee963f1a8c58f4daf89fa440a6aac6a309fa1e721f9c71d07e535162a380089a4b14fc7744d218cca3082682c4412afd33eea3086230c7a18d4afd4cf18bca17cc6784cf38bca33c6a1496129067122c4194cdd8d3e1a8c6cd41ed83c207b2653c5f31b85327e254809698f74c2c0cf4c6fa80e4e5a635c37f063f0c7c33f8f36984b4d8c1dc4b358bd22cd25fec1ff03fa2daa5fbc1fd03fe290216fc02d05be43ba4cfc187133d074616e837f03a254ca5e8cf390a3e2242227c44f07d2554a5d5c65b0bc22dba5d1c2dd06fe40c47934b8d8d3e5b125c5c2dd13b52e0616e8b632b820e4c70f47cb8d3e1f2a5b9d37f20692dbe34f85f30db5227633e889c96cf122421b41ef83de410a5b1c2dd0726276a1e9c4bf07a610da5b0d1eb22852cd634f82010813196c2044ae78bda18a2532c5ed02c127d62f8877893e7545c3bc489d87265232204c6fd113a42ea1e8c40907a1124e24884930d85270ea1292b0937f00c4a71499984120052477d0331169) (q (ReplayFast.packedGroup 6 0xdc7fa809d00c2133c2629171253645ba030c0611fea001c8b5916904ba00f47bf80ff000e45ac1e38477008200dc3c987970f3e4b6c225813b233204e47f585b705e245c48339165011624f444083190e820d4c35c91b4813b3fd48b4800722d600f47bf80411cde00e404e809f04b9027673780611fea45a42679171214606d401e8f7f0072001c8b59169078e11dc02080b522da038c03b86dd269a1e1c490809d089502d67d490a281573ea48b640a3a14606d4003916b08ee01047ef80e30dba04843c38943013b17bcb0d917480c300f47bf8ff501fe001c8b5916908ee010401b809d22da01848b38123084d027e3cb879b25b61b9405596ac80c33fd404e916d22d2018478783e3000e45ac0208421054e45ba030c061013b001c8b590a308ba1164787882f22cd018e20b917280c303bc8b64007800e428a025c01b0321001e01b840d009645b41588041013a459c0038e6f1fbe1b749a686e101c6018402580370146018c7fa816501c206c40a490670106027c0d381a522e24594246822b072e519a04fc471011e00dc9ba8285013e035a031c4710096018c020809d22ce001c7378fdf0dba4d7437080e300c200dc8cc9171042208ac83382850106068c9ba4063807a3dfc07e80ff0891001e0038f0f009605cc9de4007807a012c04e8f7f00c6419c0cb8007085e1092031c081009600f47bf804101c23fd407f80b522e206ac0318691050a05748b485c7099e1bd406d8e6f086645ca0aec4150095018e02580e11fea02d48b881ab007a3dfc07f8063010202748b38041006e45b406f826708e645a4245813d083a106c142933d02b9099e2388123a332133c388879b1d550276025803d1efe010404e8f0f081e45a4243916d000e037c0cb90a320ce10a473790130dba03847fa847d04d503860868020813b00dc383404b82463c3c04e804b061502761e5917102463c3c8b784411cde027413380e122da455c95793c322d2130402080ef030a459c1f284d08797123422281231e1e0c2e01b80a484cf39bc071809c8247428c2208267024609ae05a917084cf4abc133843122e5099e8b4916f007a3dfc020916d01be4afc7fa80b522e214a42628471035611f420587ab0f6a128c18584e2824739bc06d809da2de45ac01e8f7f1cde00e4020848722da01dc36e86e3269a1ee404e893f22ce134420c409d8a5245ac020848b22d2130426f405b9ff201da003c4a1000e47340039157094239bc04e826700ba01042b2882d04c209948aa40078942104c1308e6f013a099c02e803d1efe048c0809067011603fc7fa800701fa45b406f803f008200dc135892d08ba1b848b583cb134221440f19171229e11cc851805b0e7645d48b281ad220512868d9809c84cf45cc133842b0139099e13384139cde01044164123807a3dfc01f8041024639bc380892c84cf09840488037021649141334123813a104c8b6809d094245bc25d803d1efe00fc020916902461c143dd893322e2130429484de897745b406f803d1efe00fc020916b08ba2812250c4a11cde45b406f803d1efe00fc04880410e02404a250c429013b45b48b38041007a3dfc008d06b0dd61c0c06f912f00220272212c03d1efe419c0cb8e6f008200dc8b393eb081a45b220cd2af22d1102e07f84cf0a3246621f1c4251cdd09ae49680db25cd05767378041125a47348c293c31e1d056e24a80d6807b00f48b783e322da45cc0ad916704d645a421b840b098a10640ae8ff484d7010420f8e6f1fbe1b943d7826b1c6236ca205c03d02b6459c8b9916f07c645b4020840b22d2107c7378fdf0dc61ee413584de8817056c8b3803d22de0f8c8b6804107ee24c421b87970f72137c29490a322e205a40da8cbe82b745cc01e916f07c645b401b83e9085610447379169081612842628ff502b6428a250c041125a1b8c3dc825b09be45ac294885122e1106626084c522e250047fa426b8a52428c9799170807b12ec8b383e322da01041359169078610642508e6f007a3b9c7ef44a189ce00dc9c844198976459c01b8463081751ac78743c59fbe11641e28ee687c7102c8b3848722d60f140208037097245bca358f0f0086117c1f187890f1e4d34372892d1cde106445591690d763fd2243c0370819102e01b840b081b120c252440b884a39bc01b840d22d212ec8b7916b0816109e8b884870949102e02084c104b6428c3b98f0e87cb400427042a7898a096e7fc892c8083428c1538e6f04b6010481c916c854f01048b6842f21460a9c9d08f7e854f45bc8518151257e3fd2020c14d00820a9c9de8e6e854f428c0a6803703960104851814d036606c47fa81cd029e0ee42058f7e813f123c2fb917480b70a842479028808300dc0a6804122ce063c737805b054e027c7fa42a7a146053401b81b10395016e01b814d031e39bc8b78d3f02aa3dfc082805a84b745bc69f815502b63dfa020c4270082428c737814d26c606c47fa8d3f029e12e47bf4041884e39bc787915700821e3421383e51e1d010623186eb0f42204c020862104c2099487c9175229e078c2e582a704b645ac2db920287cb455c73784630086428cb47810b07ca3dfc7e2916902b6106c69f43e5a14605540a7916f1fea0f9420d916887cb0f0c1f28559015a0082213cf0f084e45ca224c0211fe9109e219841f22de) (ReplayFast.packedGroup 6 0x178c15e862510021fc42df8471888e30aa145c7790bb230fc145862f0c6e04dc80f428b987e30443bc8c1f051630aa230d3031871112e2d38418889317848d044458cba1794415442f8bd21974b0a4429845618020d7d601035d0d56a588354884f07d41a244259d0a4e7a210cf052c2e1f2220ccbf1083233bc2cb8ceb19be10763518c3088332fc432e8cc7030a337c2f181f50d460904aac8862882b1d0c1bc4413866a001a036c21b000e011ea3187ed077100fe437803f000a38847148e171c4e01b4711403f807e011c708440f8e7e3282206c11d16a50fee2db865d158a0a3c1c3c4a922450df61be84e509ce2b3c55c84d5158a1a8c27e81d10cba1e74555437d89ce13541c383fb159a10341be945909ce2a8c2238abc881b139c1c383fb159a13545589153102e4a3c8a48abc87f7139c1c384d507f62b24206837d0d3e5412206c5e11562454c40c88ef03ea07442bc86cf148e264c54343fb89aa139c27283871562454c40c875106f2151c1cb81f503da2b2c1fd8ad1155e53f21fdc547082a074419e87690832104c53a438789ca139c26a83fb081a0e1c18c8185081e151c0f6868b10321d4420a833d0832104c0e887690d16208c3c28fe314d910660e8939f0ed20ba453582d30cfa396220ac1d1273e151c20a876905d229ac169867d1e12118220ac413070a0ce424f8c2528320ee2209c2f3067a2272207c68b081e20643a881d1273e3ff4544876905d229dc3208b6318c65172207cab511de2aca1c3c40d070e139c26a8add116a20643ee840f15b214dc8bd81d0881f13541c384e706f207d40e88aad0bc62362206c3fb072e135420686650d0a207c36a88190a9a0e1c27381d1081e2b642f08e3b14a2104c5478ead0bda441c93244138cb24d12207c3fb072e103427384d510f2199434288190f7e18042209281157d10361c384e709aa2aec33d8aa10d16207c41086d50fae005a205c6a3297d0fee27384d507f641cc55b43fb89aa139c1fd8bc528ba1a8455443fb8cca1a1424e898903a22b0c81f8818870f139c26a8661070e1a1440b928f07f6102cad78aa887f70fec1f784d50cc21a1440b928f070e139c98385af08165824553440b89ce2a821fdc879070e139c552438789aa0e1a1cbc3ef072d0f962488f2887c70dec54442f1a5760ecca6241d187c60bc40e88a6085e30bc42cb8a6687c70f8c1788a6687c70f8c2cb8a6087c729a49818a632d161cba1e5c2bd1c0d0e5e2d79306848716b487141d183a221e453386750486463c43c84e514cd07462ac81d114b1090e121877914ae196c1cb8a410bd20f2c8dd836115ce4c4a1e5c6a314b90e5e5b18a550d4a295c32d85e106a71f6483042438cb616dc35085db06a6090c2f6947b2626295c1b093208487295429c85db0cb60f2c52b8ee90cb61a842ed86a90e56090c520823d0a7228b48299321055e0d0c85d8d8703350d4e3bc85390bb6196c16e839306a64c4c2f690891dd10c660fa818486175ae4a2641d194c20d4c185838514c2179c0e8931314a617b418c809f26064194531430b94c20e5c1e58a5314be4c0c53185370cea161c2f686bf06c20c2a1e5c853065a29ea1cbca6106a721e4533431986322d8caca947b03a21de411e85ed14ce38540fa880a86330e14529887914ce4c4c2f6930314c614dc2c38a5e861729546e6875d0f910c2610d862319f6200c317858485e3296c52c8a5f093a262452e42b18e164a2c1de42a78612051a06dce9101b63c042678ed8851f46f456f4285ad6e15a2135c2dd1d3d099e334866f1b1109762a4856c8423031c064861a83fb2aac4858a3c83973a845e581fb188d027e5fb809e83670c7c89541b19cc643fa0d3d28b21c90696763853c8347127463f413b8c0646c433d813a82e7143c25495a323be13c20aec21b000d05062a28567081e168209dc54523a6215c9208afc82733dec7c5822f1c51048e34f8c308223178415e8c312c9618f48bd40ff836632fa07ec5e50cba07ec67980b12531038e2f081ff015d03862f782bd0a4902d67648e4a815f41f43f1875905d219042ba40ab8de6051408884be814707f45b4409f949207ec530407780ee0276104818480ef0b2410491a3063e37bc72a950b0d5201dc04e878527b22f2204ec2c90412468c18f8def1caa542c354857500ee1e149ec8b74811715d44f94077981630c46944063845219ec49a4061a3264294b10405b80b6489c90f8f2d235641ec811846f01be0a3c1fd4041a4ae3d0422f926e807b319cb168d1a806f211c57a837b1631001e01b917f007a3dfc020805b1cde001c8b5803700720f14031916c80b745f401bc07700c245a4851800722d600f47bf8041006e45b495f8e6f0072038c02d403780ee428c03081b1000e45ac8b483c7007a3dfc0208037257e072c7378165007245bc12d8f0f04ba02bc07787970f16459c3dc8fb709c252144054077a14645a4045916f098245c40559169011645bc03090a3257e39bc01e8f7f007213048b8800722d6010405180e322ce01dc36f86e9013e43148338ef90139027e8b4808b22de018485192bf1cde010401e8f7f0072038c03b86df0dd213048b880a322ce00dc0d881cb0282027485180610362001c8b5803d1efe3be40c89066813b20bc787408ba14601840d8803702ca072a030d1692146)))) (q (q (ReplayFast.packedGroup 6 0x516c7e94329895a113a0afc64b06510416082815e88fb0bccaa142a7821e0a9a10fc551043d099e331826688e33f646564461942a372a092c64d0249112e351860e88471a7c36d44218bc61b42183c30714990f662f28efa82bf057c9da428785e60a1a1e5c11d03310e8619b823d24fd0d0616e8404867712747fd432d815a0642175c2d51d6e0ad611692f88517151c039907710890a16b398ca0804b14fc012421384260a2c3bc8285187207641968c3f05d62f7c336812b05161de41428c39056a20fc29e85ed026e1aba196cc3f05d62f7c336828518720a2c3bc854d056a20fc3b5841906ee1ac42f690a70ba10bae61f869f04260a1461c832d056a1be461b865b0bc22032142c2b505161de4109812b050a30dc32d85e105d63f24a4e841885d7084c095828b0ef20ad43b08bdf05d63f5420c833b06c21f2219dc285186e23e4095821305161de425d8bdf05d619d47ea84190ce20ad444a821b0ec21334198830103a204c460f42eb850a15c415a883f02560a2c3bc8213187e17cc211937d08320d8412a89db229a0b8c1618ece850b0a1428c42b5856a30f41758bdf0cce0cec20c86a52102304219dc2b5187a0cb461c821305d621e461b8bdf0cce1fac1458779025639e42f6821b2a7e3c1440b86450eb60bf41b0853a865b0a2c3bc8c3d05d621e461b854717be04ac4e488190ece0cb429e8073068209a2196c213065a076461f432d883221e461b89d917bd0bae61e828b0ef2084c0958fc909a230e469684a2856b149460885e302560a2c3bc87eb0fc2196c15a8bdf05d615740fa9303187230ac57d89930d4610644039345187e1d7421042eb8a6e118215aced504250a2e109828b056a3b5461e42b58cb2176435093b9090d0a2e1458c3d06762f7a145c52517be21e461e8c11260630e423888ea8427084c15a8779187e17c414542d185a2213a109c213065a1182109c32d187219ec15a87791822178c6018c3d08fa30dc2a28379090e07d440f82bd0e6e1b5411a8625042617b4afb42b59822178c15a841905d630f432c93451032121a175c2eb056a1064601832d18721c242458c371b9a1df2175cc3f07422f7c33682b508323e8c601832d1872112c942823d1e6617b417543a1856a3e8c2258c3f08321a946018c110bc60cb461c83cb2d1218cc169863b0742299494943cb856a3e8c61f8419180630442f1832d187208f479982bd079617b43168de2874311041968c390cfe0ad461f841915f615346018657094e0e842f685d1047a30ac0c3876d06950e8615a8fa308322bec1968c3907ae035406986050742064c615818720fd0ad61968c390a9a30442f1812b01963ab40398ed1187e17b415a8aed187a0f641eb956687b30cb461c854d02563ab42f68c031822178c0658c3f056a2bb461e869f00e623e45ef860709be0b949478d81186e264c2d683d920390ad661f8c0306da0ad45ef44dfac06540c472877888971d94601432d8ae2300c0978c3f065a30f4af3881710464a3c3c2844b17be540c2f684df2d42106226fc12b008a39e426f444b8ae20cb40978c3d2bce205c94788190fe230fc601967529ae106415a82dd0ef217642fe432d825e30fc601832d17be456c41e87e90b2e1bfc61b432d8a4a04bc61f85f30cd2300c2f082bd112e21943128fa3056a200416e87790fe217f215ac12b06c22e2c7d1412f825e30f4142d53f1036304432c8f23185504be2928c03025e13ac95d832f17be0af4142812b057a178432d85712c9647ec0fa8675132657841ca92a906c2387a142c44b180504be2f0865b1806139495d8333057a04bcac841418cea2e02097c12b0d4a57845b1841882570cb45ef812f187204ac1428547186e192c32882b50ae60504601432d825e30e409582850a8e30dc2aa865316da17942718c3d056e0c54a388c3f1d820cb4b258c02865b0e24aa74285850a04bc61c8c3f09c630f45b683150a490a161428c03220a2db42f2812f1872138c61e964b28e21492142c12f02560504a07828510d21742142c141042604bc61c8b6d056e138c61e8e95186e11fc344414189c630f40a0812f18720a145ef88551d2a4c9c0038433083611fc10484eb0216244477789c2850b0504097815d187105060978c3909c630f40958b6d065a0cc45ef81d10436356461b85b31cca512460f871d0262051c801412f89c630f40a0812f0b624414164847f0412447a097c12b09c630f42d6867711f2253c2a6828528925a6438e8f9707ae04ba0a0c4e3187a14a419681408a53138c1e78c3c8283138c61e83310cee4cc45ef81d1183e04c45b684e3187a0adc349814108fe08247f8911f283205220a0c693028104ae2718c3d02562db415b87790bbe189440087dd1cfa14962cb8c368a33165c61e412b8ef2138c61e8b6d0bda17c42f78c3f187219ec2b586bf186e0d8409584191cfa0e143f192ad18050ad65b682b50ab22db423f8e8889c7138c61c86630cb22db4343881b18561a8c37d45078d0e206440f87470daa13c693f80b113d9138eb7784df8d0612ec61b413b8c0619eca3f813a890f121c34343eb87d609a2251d1ff094513468ff86cf083112ee43c8c3c8947533c61f448b8c06266c989447d9822122c23e44a19202518422c8e92891717bc61c9303187a3044463880a890f199460f447d8a72) (q (ReplayFast.packedGroup 6 0x17cc34c865f06b910262f083838bc631da1aec69f1e2e1f643464215877209d41ab406d80da077e34e85b30706077c95a92bb264e0854130820906ba32bc6df81cb05aa17a4290435d8d3e2cd42928ca4842b0e0c0ef92b525764c9c10a8caf194a07fc34f85e1081108561c185c703fe077c17687550fc2424427586990c9e193495a92bb0baa2f346e384bf16b608542df8da106ba2c5467b45d58b8e1a7c61883828b9741c42ea45c787060b540ef92b5257636fc34f89fb1a9d14866f8931689d74ad40ef92bb0a3a085425e8f9e88d70adc5014383a56a0e0c2cb8c4087074ad460a821307064aec62685050d32197c32585e715fe207424e83c716e24c045fa85ed1d5a27d21c1d2b51845077e1c192b52576046434c864d042a147425f866f03be197c325846b189a084c6178c1515fe56cc24e85e30b961de498081d10bda173c27585211c0911ae08c86990c9a12fc1ee8383256a4aec10a866f03be192c32e86890b8e04745608add15962a9c35183492b66420c5458adb08d63e9c7688a4a8b8f2d3c5978b451476127425485c68d1319741c192b525761a4c5ad8b2f0bc61a22349c65d07064ad495d82150d2636d46ad8da1093a178c351931e8d271974275c6990c9a046425f866f0706192c95a92bb0d122e946ab85e31f4e3b446a384eb19951a2634f8383256a4aec08c86990c9a085425f81df0d3a197c993932506c20ddc1dc82af08563fec8f0817d005a006c01786cd1996127420c466f87064ad495d8d8318461a7c32e8d711a66085414ec49d05390e0e0ef806da56a4c9c03641df8706197495a932703be321c63c8c9d1926178c271c49d163d077e34c864d02324c9c25f83830cba138c32f869d03be320c6478c750a1e17cc82f41df87ba4aec3378c7103be2dcc2d98c768cdf19742f1849d0f950e0e27186990cbe4ad495d932717c617cc1098bd9026e0e0a271d2bb264e2fa432e8c8d194631fc0d190c703be0a762f1931e83bf141427e8c98825f2aac60c8d41182e333a06ec879053a135c06e8dab0d421994337886281bb0de40fa80dd03be0a7426b812f0ed2084a14ec66f03be1a4c14e84e313dd131e01584bf0caa12bcb5e901d098e1b2c0f191628cdf19bc26b81348cdf077c06e8213025e1da40fa83790d35077e33781190d9e1de40ef83190d11077e08c813503bd1b3e36783192a2d1b3e36786a10cde04642ec886303be3482367c6a106f207d42ec86d08d13135c3328ee5042519be18c866f0db6084c14e869b216519be36d821309aa03743678689053a0de40fa90b32bde0814101866e8db70a7436d4693853a06140fa86928d9f0a7436786db89ae06140fa86db0d271b7485986932a2e4cb236ec7792a2e308236dc1350da3218c85996ef1f791b3e14e8213083206140fa90b3273e1d6441186870cca04d235dc1fb175d1a6e7fb952b0bce3522349cd790bce34d2348c4af095a40741bc4689865631aa337c3ef02b23cda06ec0dd0d4221e480a837903ea176485995d8837b19f4acb83932b2a54840dd81bd0d7d18fe27e8b4a8c671a9478c4305860a0ce2311c2bd152d11e63168e190c46054423c462d9206386c11982311ed5188e70c8e5a853f0a8414f461b8b66265a307cef1217102d605a8fcc8c0f12748ae407d89b201f22fccda9169a322464d45f795a628e46448a7688ef427c855822d217911be23b846f28d111de870847721cd11d62cb84751935167e9cf841888eb084c0978a7510f2328498181ff193a2c3408e85b8825f17dc6508597193604bc2cf869b0662084c6518c9d03fe11d2097c5f7194204bc9818c9c825f31a415e85f71942165c64d85e10bf21f7440086250be6328c071812e8bf314dc8bd82128bef21e464d8379191e07d435182132166149e2f18c74878f141434f84eb0bc6127498f86ab0a3a13ac2f1849d0a4e17e42f9866b0a0a59b47028deb0a5e1bdc3e8848509061efc7008e0313a60f1c9d589208a4f1414335930089d7183c2fb85050d3e181c29384eb0ffa20ec42085a10fae353c34d87fe89d7141434f84eb09b221dc6a78c770b622152275c61b18f22a9c27593268c3716c434d885514dd149e30385f7067e1414335869f0c364c742938c551a02340c2d085b10fa21a5c8548a908c371a7c41d88430b421e14b508d008c1f165c2fbc5f72212354c85f865b089635022fbc6070c1e061c4e9919b0f8217c440d85f7101e0e5c6ae460f8a0a37146a04607ac1220ec41e87bf1036274c2fb8d411756582441d87bf13a6165c69d45f78cd621622efc5470ba2351465b89b88b97084c26c849d0b8e18c42f1863f271d171e26c89cc8b7f36842548d8281730b5405c8e428a33116c28c85971511169e33b93308a33074428c8123151d168632d94148a33116c28c837d1d4d146622d85190b662a2228cc45b0cb616c454591110a323f5a1a6c6590699161632c8f2306f215c6984952e88b72a0c2b88a8903a22a341bc81f50832156c40c87bf0ea20ba43208a81150a116ca2e457190f22a322b5c537214207fc4c845518d422c42070c5d901c114a6984881b05d218ec34345258bca024a28cc1ff03a1138e72b90b289bf1764a6644d186ee57aa266c69f09971bf43af82eb224d12ee2f4837a894706fc0bd842b18be12fa245c4ef0995121e3328770889f) (ReplayFast.packedGroup 6 0x6c20a8c60f02a208b4776861282a3054405ace351fda133c89b406187ca162c0304071a64e147405a80710b4e3c8205ad2cd0d2a01b419892e12556528428e9327120e07d4a3680b50762591498981a903761134a40811306b6070441389bf107208e40e8851915d610dc1f183dd0a35070634a82430aca080c1028e1f1e6e092c7da40b580da0cc4a36948503ea4aac9938907143a0ef41b08f851072074428c82d7273e1d3c9c38347047a09fcb0f820880e301b4198800d25c24aaca50851d259a4c9c4838071143a0ef416390dd127a07044d8827d092212349de913d031e4d441ae85a70b2e00740f882590baa02d40e8809f0a3217dc77584bb145502d618080b9016a05460a88fca816b02d47f643018ef2084c26c8eff0c26442a038c06d06624b849559327076206a40388031003e092c1928f3680e301b4970851d07625914226823900e244f425e843680e3003411c851d00da0ec498985ed2c8a11340dd9327035258a4157833125c24aac27d8325097e194432a856d060210dc03893bd0b4e0e0422783f90426136477f8aff15ea2bc429b858687f307fc775842508322c6426c83f8889f17e426c8eff165a0fe624e852a8703074428c85f703fe1092192d2cd0d2a01b4970851d076259140dd82af06624c9c483842b0e0e102475881d1146e28d4519865d0d461642180c38106b10bde11480d50a610bb6006806d0662074410984d9076e0bc409b8b0685330034036833103a2084c26c9327076e28841789443257a04dc4db8e3482a7054c53a40b98c26027c05c896284fb00341de81d307ca26c211cc49120ea16c496441b186f614620cfcad309b236a20a9cacb1d4a291a05cc157178102d60988963213501be362953c80af58c45528ac9157e404456a400d8b4e01bc993806d0662165c00681f50172086c02b80b5015a051ca2d882702a6067c41c857d076e171a0cfc06d0b2e0cc4993869a82a701bc993806d0662165c00681f50172086c02b80b5015a051ca2d88271c3a3e247a481530d3502e65ed8a710a4231c464285e70b7501be0368597001a0cc402b806f016b013ca28883080df01b41988597001a209c55a8c23167604746bb9327190e359c0568147041220e41d9932f19b214ec7228d7e801b01b4993806f190e308c00681191676390c3ab87290eaa1f842cb8d7703fe34cc2f389bb0662252c113824b00ae1a6c33785610aba0f7429a80a308f631b40cf83b708be06c2051d13d1cf6030c07a868f223901be00681190b2e4c9c03780a318e232142f381ff0b75028e037806d001a0464338821b01464e8439e83bd06c202e2051c21b00de01b49938331001a252c11380570b2e1a6c33780b5076e0bb402b828280df01b49938331001a252c11380570b2e1a6c3378bdb043601bc05180b5076e0a0a051c06d00ae4c9c2cb866f06621a6c006894b044e2f6c10d806f0e7a0a0a037cc21014611e47e09100801b4c9c036833100ae165c34d866f00de0ecc1db8239001a2f6c6068c21043609f414180a308f213ac0a78fec84fb2bdc002809916d2113c3168f8d085610c420f8298801b4c9c03680570b2e19bc198869b00de0ecc11c83b7001a2ce4698811d000a02641418bae801b09f40068b0884fb14dc08e832484732cec6118c871a6635dc08e81ff000a3d1c7b7809905ee2ec42278f6a80df4c9c03683310b2e1a6c0378b3b184635dc08e81ff1ea501be036830115ee015c9938bdb0436165c198869b0cde20e40388479089e3bb461083f904720abc13e806f07790fe69938bdb0e661f9437f962d18521de433a8fd521b90c06993806d0662015c2cb869b0602148408e800d16710c067a9830103fe113c1fc8c848cdf0cc49aa90c52906051c38589071fc200b400d802f298a089c4a28eb116362bdc5848b3b16722cfc10d81ff06ee43ea23ccbdb18462da43788c2080af01b41989327277a11e402b82270d1208a223cc5b30d2a10ec325856916523e84a42405780da0cc49de932700ae209c05681470e361b2a204c839076e102202bc06d06624c9c35d806d06624ef423c882f00ae40f418d447980da0cc49de93270cde1b341db8b3708f21a6a366c66f0d9720e434d46bb828e0ac400d903c8d3707445388ab5001a2aca337c24b21ad17d60e881ff1549175600285d50bea19ba349d4d917e918b6316868d844e08a42278689803a3e62337c2090c2628ec7bc8f731ee21e447bb45f584123d847758eff1ebe0ab43c8809e8bab001410485d51ed63de47bb8eeb1ee23dcc3c88e9c8bab258c1fcc21b1ea907ae1fc81eb0fda0d5a2e3c15511ed16fe7ff8a2e8afb39d40a88e4b0e1638ca290cbdb023a2c22275c15302aa3d1a204c479166d0c5618080a318410c060ff86ba85db0bb47528c85062a40d482e8c8d047a0b4c16b8ebb18ad0bf634f8cf085db2dec0068bae85333e1c0028f8304923e020d4d5d1058d003610d82d50ce214dc0ff917b0fb61f8c3ad87e50e721d6417e83010afa398411a823705da06a414c85f5057e053c006435da77a51b414141df8506013c418406d86ba1a74993806d03be16cc5f041df86ba01b4109835d25764c9c5f481df0be62f6c34c865f10ca58221aec65d03be4aec993806d06ba102465581ff218e3f5a204c5b30d390d7634e85b3264e01b432e840903be))) (q (ReplayFast.packedGroup 6 0x3894390872926221e0c3d884f4833f020c043808111e623b425488bc82ab055450081550106273c043819f09f226ba0cfc15504261974a5193111bc226520aac1210106021c0aa8887115a224c7a8819f0f8e21fc3c2876f03620b740f388a11336276a0f3c1e7112505560418087010205544f588bd0952272a0aad4a30106021c71287210e564c447a888f30cba1aa40aa85d913b9055604180870242389439093111ea223cc0aa872526121caca51865d0d52263c4c985e703ea2754a9d83411245063e3e187a7031d079e043888a83cb196c65d41c18cb653420d8c12101060214441834b110d069e040808507b2069c988874482a3229c4f28e250106021c390931102a1069e3518083010e069c31884f6834f020404285e52921067e1b68083010e3d449d796d2833319e4197905a831f38e44b641778be617bc511415b928e52ac4714155810602149c3815512ea27ac1a5895282ab4e1c9888083010e02147a884f71e9a25a20a9cf131e7e15dc79a415189ee12a44e24121824204e44f2808702a24a044e24151824204e404380810f861e9c79889a282731394006412f89d20032090c9fd139e26bc254800d09aa01fc041808709ee084c3e3876f295610645d18121125219d44f195bb066213ec2698866824328045d18929135e003426a80830a1e134c274886681ff14f444f40c783321ef4279408f9f2240240a78e80811b023404780c701924352014c40f0425006600c802881eb4ff414140f3a4d63cf422e927081b70bbc6244031806203ca014c02920a2036a079c55504a602e206dc20d291d02e62e585d0816b04bc59940a385d2084a03ed4bf0c8201c61748b8280db0174027843680c30ee407f83be80af06d40ad4051acc2286c6c440399d46460c11891d8801b01b41988039001a4ef402794510b2e20c2006c03900da003402e80510d1e159410681e503ce12cc32b405180720034036833100e24c9c34a8ea70cee516c25e8597015a051c0288f5d00ae0f2496f90f480af4c9c03683310d2a19dca2d80ad028e01447538f5d00ba10ec41883b721e901460368839076e344a006d32700da0cc401c800d1d06169c2cb8827015a051c41c92df28f237a2006c06d06623a0c01c81f500e2003499381d10b4e165c23d88af28b6209c056868f097e051c575865100a23d740aa80570b9e3aa4030843728f2030c06992df290a47a42ba85f680c312fc8c8841700c212949d186f7017e130c8f48e4104623bb2030cf4f097e034c23692df23d238344bc90f11ec23bb406d84c5024215dc82040578ca218448c98b671e850146036833115d60744aa095bb0bda14641f182d7273e588c3aa85370daa2b2c1868aa6807301b41988071001a4c9c030805100ae3d7401c80b500fa42742cb81d103fe3d7405184a9157d02d64a581d1277a44f439e93a1018203d42d385970446077c71a809f16c2054a01ccf5d1e9612fc25386512c3215b40518fef228e00e4262841f2271028e0e8865d013e17d40ff8a77159228e455f8ad906921464953899315a900e67bd8e671fde451c8998039098a44e4957841722820f148a1405780a20184036833100e24c9c0518f4b097e1944b0c856d00ae102441c8a210b4e08a202bc057001a01b41989327277a10c420f80b503fe02e457282831e9e0edc08e90f109b22d3205ac8d1023a04e48a19139228e3c2c3c8913281470184036833100e2003499394830496252c02b80a3277a44f439e93a10182030c2d38597044651e414180b9016a425c260909c8147165c03e806d001a4c9ca41807100c2015c63680a303fe046466e8ae5130a136423a84490e7d028e036833112964c9c632407d80da0cc44a5824b001a4c9ca4183b714424b7c11185a728f2074a02bc00d042604dc26c90f105320bb2028c4bd264e01b4198800d00e20184028807d076e0ec405185a707e240f407985970812074402b8a7f15b22b1c56e86a302a1015e028932700da01f405183b707e240f4198800d00e201842d38597076203cc20481d102aa3ac40c18f5d1c7e0f740bb87c1031e015c3aa87e109e62afc2af8ac0831f01b4198800d264e572c23a417783a24c243ef805714ee157c53c405783a219741bb959321421464524831300ad055651c8a3f146a28ec517869f02a312a415240f3a18a520c15383591d6204e471f80f3146104e60bb85050c7d03ce4c2813909b2055446a857c8147169ca31407d80a201840368071014601f40a8868f0b4e4c9c036800d01e60cc42b982290fda07ac25b80c101a2288449d819310721c1c7ae8519098616fc72082331dd505460368331264e1a5425886770552333411440f385ee19dc2c9869480fb028c028800d00fa2842051c06d06624c9c158407d8822074a028c06d06624c9c2158051031e169c95e80c101e608a423b406180e200340368331264e3a9c33a94c52a8256ec0d383b109de01840e9842b00da0cc47538071298a0ec400693270cea069caa084ef2b7601840e98431277a437416382f10506169c2cb902102a2092c4a580a30a6a067c23f809f00fa258a0cfc06d06623a9ca6283b1001a4c9c33a81a72a8213bcadd806103a610c42f6836105e202d40cf8b6123d644d20cfc00d00da0cc499382132cfe106423a96230806067a0a8c1d3277a17540a881d1013e) (q (ReplayFast.packedGroup 6 0x21627d822b258612547c780dd2a1d020e0428adf159e2aac2ee808303a1021604381f503a2021428c82d7047e2aac2f181d1010a14643529130810f2b3c0438ad703a2021428c86a50cba00ec5554121a612382a01dc49d0bc600ec1ee846523be5182042c08715ae021454e81d105e629f40ad8fd5149e04ec090415b95c6021c56b8aab0bc607440428a9d05e629f416a865d109a4c24ac982e9084e293a043c085153a07442ac808715c605dc53e815b08b60e1424f8edd2aca1c943a48a4f010a2a741c28a3d03a22aac0fe915f047a3f6c1ad415b810e2b8c0ad80bd155613ec0e88acf0d4a178432e82f482b707440bb8a7d05aa056a0bbc08715c6021454e81d11a5a0bcc407851905ae41720add05d101d0486752880e810f1a7c043408582b6048404281d082b7048456f8ac50d46074432e8aab051e37843f7886d02a35bbc407412182a2203c0e8865d158a1a8c090845b02b62b5c7eb81f513263b720adc1d10cba2b143518aab0bc61f6440086a90f0a048422d82bd275203f431283611662293a0a8c15115ae16bc090845b03a2197456286a31556178c354874d02a22b5c0ad8f23261221c4a24930703ea0ba4a9d82d314fa101410f83f282b715342d792af28923e4c03981f5047a49fc527415183a210745624121955607440908ad70bce07fc1bd41219556074403581f501ff178c1bd408798620742042cad715be176c5678adf01070fec55c408198322c0404c8b7480ff03fc040877d075e03fc15c812101022064343866500fe230409080811032056c343866502a2020c042808716c625344da817711d9021e09080811032021a03fc1210102206434386652762272c0a88121010220640ad86870cc6227c32f807f0c0216bc0c5894f1eb5056e04088190242272404088190242063c3434087a7621a1c33289ca8103067c0f38767295604843df875102a201fc04180871292020445b81b105d254ec169890d203225340ad854706f20fd4101891b0cae19f44b484f912a506c63b381e7024207d41bc81ff02b502063b387470242020404288730362395c0ad41e78f7e1d443a38083010e079c0f581f505d2191c11081b109ee263a110c083010e13dc46241eb830a04820f3c121063205443a8812103e21efc17486450c8e18ec8168083010e13dc4ea41b1810202148b041a787ba11a20a8c151024227dc0d8868b034e20620d8c0dd0241054609081b10fe6206c0a841b18d42048432c8087010a17642e28637277505562a282210b5e168a07fc12102aa1a1c0908663113e1984332815501fe06c434580dd1a5a272a0d8c1210cce063e332891c82ef07fc98c415b91fa52ac4ad415590321d9c07f812102aa21e40ad818f02ee06c40f58fd50ece020c04281e711ae0b6c46e41eb8f7e2774041808709ee12a44de41b1941623f4a558fd512b505de090887902ee24bc40c8751024223f418c953a82ef056c40c818f102e4a3c03f81770bda06c43bc88d71212134446e81eb068a41dc1f5901c8363056c40c818f10321d44090822d036224e2116c81903ce088e3a881f1868a07d4ad3840483d7066c30841e78ece52ac3a88121121a06c672b953a833709542ef417782ee056c40c818f0ece066c0d841779032063c40f87eb0a6a151c2a28939113e05dc782419b9032066c3b394ab0bc62524756899c8363020c042877911ae242473c834f11b9066e40c87a50ece206c0908659010e0204a55819b1e6221344d3419b93ee39e420c418f8d4217643d1812082b7048443c815b119622cc1bc88190ea207d4a9d88b082b71794090887910321d1c040808504e207d40ad812106f227520adc1211032196435187d882ab03fc0aa881902b6063c0cd8819033f1e94043808104263cc4473419b9032056c3b394ab0336067c17989f705e6069e3d2808701023cc44ce419f8ece52ac3df8083010e10647a88952833720643df8083010e066c4b4889109f613d44a9419b85ba4214a99837f05e6288ca3d867d112257044d4854506a9063e3f887670ea2048403f8087010a1764769818f0b8a3c4444f86450bda51ec48494ab2b4a25a446982dd210a09440ce415b8fe21d9c47e94ab12b60bcc505818f1e2238dc50940ff91c603fc45d85e5010202140cd88190e8e07ec13840ff833e03fc0ad419f8242260c35085d90b3225c20c7c121010e02142e193b081ff063c0908b631716262c1b0839f0bda17cc07f415b833620643b3815a833b3a1c874419b82421a1c3328970831f238c489812102aa25fc4b6858512e9055643c812082a3037434541218242063c0cf815110b6055408e88e282ab063c0418081033a1c9c3a58121033e055445d8081010a179415b826e82a3067c09088e302a2244c0aa88bb010209ca0a8c18f010602040cd8121033e054419781a70432262a0d3c121033e1a7c4718729024205540cf84451175067e0c78e250e521e0c7f1418f912604844438155034e21d20aac08702aa063c449889910f6223c32e84fd250212a43e087c726121dbca558883037a21fc444953b254e07d44c988a0831f05540a881210102067c0c789751c4a1c94390872926124e1c3c194ab12a606f449189591c860eac430811906c213a4a6296292c8a3a9c96184a2831f048404381b112f625c40c79280836305540a88083010e) (ReplayFast.packedGroup 6 0xde40d68bbd19ce347415c81fb12c201ac6d141ad83ea06b45de8ce71a3a4e7c15c875512c21d2c36a84f11b4506b60d681b18bc617945cf41ad83ea06b41bd8b88835b07d47388cb9035a141c3328cd2835b3394859418b825a018c0a08177825a05dc0c581ad036207ec2f28769191e596c46c41b1882a2df20d6c89107123ce45e892c328320ef20c5cbbd031651ec2f68b5119ce5a743aa86d5216d062e5de8c9704e6350404c8b4882ef04b40bb8bbd1b320adc81a823d0af21cd4b4f818b192e3d5c7228ced1b45062e81a823d210a339c16b903120ba368c696880e82ef05dc2f08bfd10bd05de5db81fb106a1da42f6947b1921018e0a08c3300c6303c10985e31802059615e834c80c730cc40a8c0f02ca053410984dd0d16207c41086d50fae005c33e867b00c62f7419c815d185d059660785e311ea07441be8e3d17ba21e44e48c2d002a206440f83ef0daa4d145f78213061a3b5c21085ed055e2dac73c8a1d1ca605ac263415b8cea1b0416f8ec1164905060b2817709ca003460082bd0b2e30b42f0814117de196c8294141a60630bc2cb8c2d09ca17840068c01057a056cb2591fb03ea05045ee80e1109105de0bb85970bc2178c69d417789ca00349818597031605dc0c7419f823a51120bbc2bd1a32345c82e82d705aa05da0c7c2b7057a2e520c5c4e51d4e0034981859703160824164818f1a323f9c5ca8d170b721ecc75285790232319c39a858d2d3e08ec7e18a92831f165c981818f022236520c7c4e51d4e592c2cb800d03160b241049527176e07ec75287b31922163455f84d91b15062e272800d2606165c0c58d95022234620c5c4e5001a4c0c2cb818b1a2e34ec3038d8a83174174a9382d705aa592c0bbccb90282319a0b2cc1d0b2e13949818d65001a359c2f0853703ba342a0adc2f92c9630020a7cd8b067634ea096c15b177e04b46d385971b36178461a814f001a347c09e8c9905aa07fc8508dc90eaa0d841b188ff0daa33a46d28b312c75056e0968da7029e165c6cd8c35027a326416a86c90b4e36820a7c12d080104f60968da7027a3b5468f413d825a369c09e85971b3504f661a8fe30bc207fca0b877c825b30d409e8b4b025a2efc0a7811d06fa364c6b6957706f2350ca1884d70992436a0a7c15b05de1d64411814e82b704b40fd8bbe825b04b46cd8d931ada55dc2ad84d71032350c1bc81f51d7a33a43a8903f03e236920a7d5770d0d04f66cd8c35025b07fc80c8d4282571794b0a40ff8eea483479792290492486206fc38d058a00644d891890ba2174c325901680c719f433d87ed00c502e62da8565086d018e33e867b0c9a518c0318869077a035496186c2812b2c4c7528aee810f03fc6a040859d7a29cc46c4047842659fc051403f901e32a45f38e4f18c1001633d867d008e001c1dc82af0cea197c04284fb0d8617b40958879000a084c01f80870a4e1c4a043c15d0e2617643b4913b1b6100fe6d4821b19350016096867d0cf619d40238007010a04ac43c84fb0d860eec1dc80f7010e00140e2918901ba00fc2da809502ca48b201fc4fb0d8619ec33e8087038a26cc247849300260534327817d042a080c13a82790326016c9168165007d016e3268565031d00fe77b9023242e016c90f8f2d099e096c74b40058cfa19ec33a8007025621e438580950cfa1c2c13084fb0d8619ec32f864b0d0e20843eb93d306f209d413c92210aca02e426a842d06fa106c25c85331d1a00fc23992df035a0a542d485b701be001476d814f1c1d037e03280df162e076c23191a4817313ec361867b0c963a0c05c92df0b5102562da8ef719220254642412d810a0ee427d86c305420b2a095c80f1eae0a1427e813a810b19ec33e8675008e001c09683bb0772021409e812b04362f9c5c281fb02b6082489492c30d6a124c488415b8cea04b433e83bb077219ec0238085170a04f40038f57095203dc63e8b13014e026479588c325861ad42468183030e3e3c9878c60825b0eec1dc867b0cfa011c0428675027a04b41dd83b90cf619f402380850cea04f409580070436323c1098b7f0d4607ec63a85eb216504ae33a867d0cf6203c0bb815b025602546174177993a0254649415b8cf619d4407865f02b638b45e1415b812a135c7e78bb8827b011c0bb813d101e2ec46118c8703f61da209ec00702761a8c10d8b7b17b607ec3bb90b282770574645408581ee19ec161813b10f204f4042815b1aed021633d865f031635c4042950f0d863da48f380dc8317001c33e865f0c9e1a1c1bc881903ea08543a8818b04362f6a0c5d39f02ba315a0bbcd6702ba320209ec67d027619ec09e812d191e05746c6413d827621e433d8095027a056c6d4413d82760254109865f0c9e0de40fa821504ea10649cf8ebd0e9e03749888d051f2504ee33a867b101e056c09d82c304c203dc33e808702ee05f41018275278615940c5813d20524b0c54a9201235241e41a18c60831719ec33e80870cea19348dc92df0926062c115818f87b628320c5d20b1e56485491280350086118c3e6413b8316124c09d418ba58648ba0adc6750cf616d40ad922f09264b0a0bec64b07de15b20bbc2c301ee19f4325864f06b2085474c90c507363abc09e849302b615b42b4842b174205f20adc6750cf616d409dd22f0d6a1b1a043d5d10005))))) (q (q (q (ReplayFast.packedGroup 6 0x19f40998683000a0ef48f3833885e304cc12c864f070a4bc4035871d21de064212cc67d01ba197c09982f12ae6395c12c42f18cfa19ec35186a12bc22eecae28ea51b390bb61db800485b71b0424a86be82670b6c0b2881902661aac03182eb8d460b7e0c281f50ea219643ec8805273e30ea16dc18503ea0b2c86c88790d56018c351900510c620143b48382859703746a886ab0816018a099c999070a127c165867b0902286409981bb06b624540c242cb870a127c165864f25e23aec0c2891502660cb2165c39520350b1e18c8768856b178c03f425998923c7482340679276019c474924e835706ac12c4025825a36e46da80251a990aa63838282851b167c10942198cfa0e647d986c08423086c5f341e5a0a208420eec68308e21a1c40b875b10321d449cf81dd1312019c98a8c5683bb316498a8ce283b7076c27e81dc83b7019c5f687c917b5070e1bc81f51f7a141a0ccc0dd297d04460c38c6e80cf019c6bb8c230222203c1bc81f502b61da4643415b80ce35dc088880f06f207d4611865d1a66076c0b288190ea24e7c66c8341211a35fa088c0670b2e35da033c067101e0a3461140678222019c197821902b5019e033815b9b061a7c6188c2280cf04440ad806719b20e4c0cc406780ce343c7098c2282b7019c6878c2303fe04440e1815b19b20d84b3d411180ce343c61181e51b0621e4088880e85430db416a87850eb21b641d482b52a7507960338d0f190e0db434f8c231a6607942f383030db20baa0edcc23054235dc5d880671a1e076c6c1869f085d076e1508d771762019c6878e3b101e0ae40ed42a19762165c150880e80cf04e46b8880f058e35dc1548c8708e2308ca0880672a750aa640782cb1b06059440f86d51032308c69985e31dea40bc15442cb82ca207c36a947b0bda0c3469942a18542308a163c879101d0aa666c82f31afd0a96ac9908727b10a8669983790bd607d403f420183ea233a0fec20103f90a662f281fb06f50a5e8bd88df04750a568318bd6851f2f6c10d8c2284fb0fb412e426f895a51da0aac5e504dd049609281551cfe56520d7c1af08f907ce10181f2835f0b7419582f306fe06ba092c6030a8a0b741c9812521d109e62f2832082e705cc13742718a1e568c81290c12afd09be0b288190cb21f64a6786a3027905ce62485e3181a303c0b98c1a832b143c5c941658d0e1994331827902ca308c1378c2082cb1a1c13c86630cca18d40b290d106f207d40ca90b282cb09e4343866504de35bc13c86870cca09c434580dd1a5a34347ee81651a6109e60c286870c6e17840fa855d0fbe18d48474271a7621a1c3328c2904e20a346be42718d0e198c9d886651b0609be345839701b909b6102837880ff42cc31a86412705009e03f802684c701fc9a5425980fe1bd20bccf0702f2020a05acb5d0169094e15b82bd173909261098e8b0831090e2f1865d1bb908fe9c39311030e44b4747423b986207fcaf64233976608cc6bd82b901f908ce2178bb2845b12742f28627101a00ec2f6874b03ea0e82111c6fd0ae200ea110cf33101d04be09785b4843f1b5476b421583f611aa0fec5e90ae907ae355806283cf06e40dd94c483bb2f7461787c917dd076e2bc90570efa1fea0a7c00d066504ce74c8a1c81c7564468e408790321d44023406783ea019a031c12d00c604cc04380e3029e076c1bc81f50ed206f46398c8f18ce178c0b241db80c6038c1bc81f503ba1a1c40c881f0ea21b549cf841919722384662414f825a04cc043814101c6018c40a88791a2e362c0ed8d3b0bc6079cb1882bd029d079e2f18b6319220d34715876883b7362c8368d651a76178ca2e40e380c6038c0f381eb03b64e7c3ac88230d0e0a5c3b4868b09ba3ff44eb8c911c7a2afa0f5c87919c1079e071806303ce255420c837903ea14a43b487d31006316433e8e3d198a335400b41e780c60de40fa939f0eb2208c34381ddadde098a0edc1f50029038e0a083851faa038c327867b1d76062c8dc849303b6394c50e92df02ea05c421e85b502fb02e40be41db8cfa21e433d827502fa365464891811b2d062e3278ebb109619ec1c286150d86285c1b940e3870a5744add86bf092a062c4d980e303760d6a0c5c38516aa2872071c2750309021e099812d00c60504071813f19ce021c6d185d92b9220543ec86a90fce1d640de8c9705aa4284b1682e91b32203c0fa8d62827f050403180872b92368c2ec88150dfa1f7c16b837b262e07d409f94ef1b31021e0438d991faa42b4618408780d63f5467381f5010d038e09681410266018c68e818b03b607d40718d991b22350404388e119ce088c40041db80d63664071c0e31862203c06590ac835b00ec6c8418b825a05040318da30316366468e94ef29661f8a0c5cda31a3a2054b77880f189608f40c58ce72b2a038464b418b9b461764ae482d706f64c5c0fa813f82322d2408e837d05fd04ce0968063028220540c581ad1a3a076c09981dd177a0ae419b823d027e03f2099cbbd1a3a17942f68133102a1d443ec86412b4904fe32081fb027e49fa0eed5c902562ef20edc14100ed06b6096818b03b6018c0d6814100ee063c2f2837903ea4cdc0ee8635216507761bc81f50bca1a1c40c874704da08f47da95950089076e0c5818f173e178c1a68bb4835b05040318077035a) (q (ReplayFast.packedGroup 6 0x2fac60696e7181d018632c87d900fe373a02ecc49273e29ca02dc003008900160028a1c808f192c327804680af0014ae6404793b61adc75640378bc6088a002c3852ba200dc0e38e990272011c3278ebb1096035c24991b9000a05d40b8843d0cf605f40974047870a5744add86bf072a015a01bd2df001600da01fc2dd00e900de1c2818b16a9002e005867b0c061afc1d983cf001600fc0e38003006e020a01fc0bd236210a201bc00b0cf6180c35f83b3070a257c50480bd2362072427d8d2d000600dc1098c1917f212742f186a51bfa4c7a01bc037007e34da01bc14d0bc61c2c0238ec3006e1c8a023ccdb033e2cf201bc65d09b200dc3198c60806f136432e80371e3100fe63e8d4b02ae2cca01bc131093a377a00bc40d0425002e00b8139001600dc023838507121fb400190bf101e057401f404780060ee402382ed00322822023c209036500de09c80170b69002e09c80170b6a0ecc09c800b28f61b0c19c817102ea3ea487e400b8766002c19581c5038e06a48c4400b8c121bdc305860902720ce444881b50e5a19f41db801700160824a2f89bf015a510c07a803300ba3eec21c400b8c16182409c8339112206d43968017076e000c1418127063e46248a280f1048e2844a07800a802f000c00b81c7006e51ec7c78e650882011c4078339000e0a14001833901061aac031821d0275011e98983b30c3500de00b80f901d603dc0e380bf006e3f5413f93c9008e30942cb8bd10671011e00183b30c360fbc05a4037802e030c2a38037070a01ac99b845121e500de2a380370b66531433a820704165a6201bc017038e4b84001911b0106203c4488e65067204ec00382850422025408e81572b06403200bd051002e182430591cb23ce26c402b8e2f11221b0419c8004802f005c7c79051110a3b2c11586bd0d8619344d887cf25be0fbc50640179f1e0cdc425822b298e20240354003826606641bc8203002e018402d80a32dde0fbc0018e87008e097c8e184e7141a152401b404787de151c9838433006f1a4404740178266021400b8199058a01c408980df07164efc10281f5076a0ec4157806100b6028c86e80dd0d16206440f87510daa011c76b8037219a25cc2b18941097205fa038c3790265005e0998379026601c42a386830146066400b83bf067205341018e6b010a018402d8e870cae429418b89f106fa05ea038c1990266080c0fa8e6b010a0e341c58061010e3a1c06680dd0a8a1a2c32b881905a61d440384087833204cc042805b04065aac0618f94802f016c04281990266080c00b96ab1ce5005e05b805b03ea028c043806100b602141b080a303b23f643428819103e205c41087510daa1d6c3eb804703b6005c9cf8502816f04cc0cc82031cd6018402d80a309aa03742a38e87011f195c173810907de12fa042c061010a2d541de40878f32021c3454085810a1a0c051806116aa249c1dd408580c21b0416d80a30d062d5428f83bb037e0ce40bd84bd00c22d5434180a3026606641dd83390d820b6c28f81bf02f6031435f854b010a09a42d4408583320b14030805b014604cc2a3806b04da0424089803307fa3e4a030c13303321934325867b06f201841628113010a023c26a80dd0ba2037c8e581dd000a02dc2268436816f135407f408f8146021432680b7011e041425f408f814604cc0cc805b0cf6000c03082c506f2044c042808f016e02e4355806301e60ec4094817b01b61b0c0ee8437089a004a0eec8a509263e4c2d440db8d16206408c87510d46192c1bc81f50d6a174406d94be8253193407fc73d097d03ce05181330332016c030864b06f20b0c9df80850ace023c05b80b904c200140bf86b90862107c48b40b98d060ce486440b78146016c030808f02661a0c32580850ace10cc27383391fa20df425c8f06811f48fc176408587de04ca030c1990266018413f83791cbe192c03086b70ba203745c181330c96018435b85d101ba016c1bc81f50cbe0212030c6ab02660664051805b0c9619ec1bc884b269e02dc03186a30aca0bd42e788a5088208f410181f5000609b432f864d0cb203cc01987cf00c2139c25f808f02da05ac21b83bd092e0d8412481dd090e1a1c606881b1f8d023e05b867b0266016c325837910964d3c17a85cf114a028c0018683000a1c541df89b101e202e2030c1330332016c325867b06f2212c9a782f50b9e080c13680f30146000c01987cf0d0602dc2b288a504ee098419c82b102523a0c002871500c20df435c8217011e188407f40f382660664325867b06f202dc2b286830146016c425934f05ea173c10180030c9a00bc50684510672030c77140b7816e04ca02dc0a3026606641308683070a57447ea80dd041e193c0c580051d764bc48dc8493067209448db814d06f209d413b8a1d02e205d402d8f3d01e6471c759420f82660e14add8b5514324b841de81bb06b6044c1bc40a38266028cb7786d68147066409990511c7a34b42a3837903da07d40b288210fae20643a8889109f60e2433e868317a22d54970844d04320ef4a3682d304ea43b47c98567255e02e426a852d01450666107813306f2202499b8fb519ca2e9c0cc420f82660de412c83850d7e56ec2ca95d116a21a0c23092f125ee1954172820f06724cdc506425985e204cc12c806b266e20247da42f58d6e) (ReplayFast.packedGroup 6 0x18c022808f007e00f465c8b21078e342a047c045007a023c57c8bef183a0f1c031408f807a011404780630cba1a7c04880d901ae037a06cc12919cd035e2f1836718a23502048c0910bc6331485882d706ce036c3a981f51aca233c69e40918cba1a7c1a9408f83d65b046184045807a00fc68a8213083201146c58f2500c50116109803f007a106468a8b4100c60114647836701b6136c45c8d8d02ca2af46c885ad0d2d01161b184151b220af404790690402363201ec0d7008a044c01e8213007e34540488d8b03d6432c6e44091807e345410980912a76564c0fa8bb5068a233c6c780e11b19024601f8d150ea21df49d48141219500f603186ab0d3e038c089804501ae00fc093865d012230c42928d17172a036468c819b007a346c2a887e681b300fc2d688cf22ee5b1c0fa8d0b051654ec68d874f251e56ba048c2d50cba19b434f803f06da55f4a7b812b0faa204405c8de5112e16743a9811b0efe1e043bd85e10a1207d43af928f1f5e540c2fd861f0c3a06ac06c822f01ce0244096828105060934167412d976e233c5dc41278d5600fc60081371bc9044e02280d7007e2f746338fe30efa04bc2cb8c90808b035c01f804502262f746338c971fc621e43be863919221d442f281f116f9044e09389c910461e1401f81131fc63002089c03f0225049e022803f1a3a30cc7f182a50efa2ef43a8812f03e23662022c03f102a035c0228da3192e34742ec892b00c5044e20a810481c700fc59080d716162be45a080e300c61a7c1b69033024e37240fa8ae9068a2d0a071c03f16420af45858b472a8a018a06bc0d701c6044a093caf90cba00fc5908c31168608b45954113969200fc5908af9057a0ebc3be812f0b2e2d0a071c1bd025a1a7c01f80d705ba044c093865d01c634744bb8b9502620d841c783910272346c7cd8405204e47a468b801b005e168444d883b29ae346209cc65d007e17642f88f170cd6342a098c2dd007e2e2c1ab813b1a3608f468b85d90be214e477440e381ae06f4089812d05ba038c5da81311b1604e45c583571b1e08f424c94b30fed04e607181311b1606f4093812d06c2178432e869f264104c606b81bd0226038c5da89d11b22049c32e812d05ba04ec20283611b1e17642f881311b1a04ce0f9819c826319a478b40e3824e197406b81bd022604b434f803f05ba04c4099840502720d841b8836f06b20d5c0c1823d027627846d185d90be215447748f6701c620ec31b85410a86047c08d82c110d6098a09dc2dd06ae09441ac94f921a619e41358323060e233c8749177022a0f3209cc69f07564c843bd85d9251e5612099c69f02660ebc3be81b10fb104ce01f818e826304b434f813118622eda098c65d025a1a7c16e8131026617846c081c126421fbc395836106b20d5c0c194f9047a0f2c24c8da3158619e41978322826719746cb855120c104c6869812d0d3e0b7401f8b8b1f3609541b0838f07220eb48f2889723d2070400d802f11363652093c0d7037a044c096869f007e0b745b58c01024e101412a8c2d075a0702093c03f180206f4096869f0ef217642f88353042600fc28e95dd1bd640ac7044113825a1a7c01f811318663004095865b0b2e30b2089c03f0d3e19740938c310225049e0958d1c8227179432e87d90efa00fc9ec85971a2d035e0f581651036206432c812d0d3e035c08985a10df62eda089c165103204b434f80d70226208c32c82dd007e16842a88d17119a365a089c5a11685035e0b288190cb20b7406b8405022615446c7411381ae0b74202812d02ca206432c91090aa235a206bc12d02aa2ed48848bac807f044c06b8127007e0594001812d0d3e206c40a8fc71a7104be0ff89808227035c08982f3024e00fc001812d0d3e059440c88150fb244242ec8d688227044c093803f000604b409783192cf904be093803f000604b4094d10919a5044e093803f0006044c09641279daa035a01fcd91007e339c0938b49027e04b41e38d6a807f049c4f380d705ba0dfca998b8b29f204a409e889128f619f471e82ab296200fa094c12701ae0dfc5c58da30bb20b741ab823d102a17c482c86370261049e6198177177a1794619881501ae213498482fd2d3a203c1438ce681af04e440a81271866325c0948d990bc2018c06b8bbd2c82213206bc139024e04bc06b8da282635a9c80f412f824e04e46b58c9700c619b40948d990bc22d2440a8d912d4e2dbc1e3901f101e239467340d78272049c031869f025236642f885e1102a035c6a0412980c604e40938d410bc630cc64b82d5102a1a7c42693090fd20ba40fa8129035a368a094d62d02a1049e001812d0cc21a7c0c281f510c6178c607876918e5044e8848c1c821316042bf86ad0e61041643c8105030a301468081f50cb254ec9848f231a2d02dea9d8759016d041633396f681ff0b248d183351e3503e667e85f119f103de07b81ce81e717bc65340f1a01636f2075c24f2d7209fa06fc3672641036e17d967481af14e425040cd813209ca05ec6690be221949be40b1a16e02c437740b98cba133205bc5e30d51028e32e80a2816b08f42f78d248147178c738803a812b1974a9e93090481023e33893a926464c52043c769070601fa042cfe316c901d61098419089240ba038c21327021062030c18503ea1efc03085e315ea))) (q (ReplayFast.packedGroup 6 0x2f9a0bbc001178d05ce0008b9a82cb00045e9415b800232820aac0011a5d04de0008d60826b000467e412d80023622084c0011b7504160008cb281e7000466740f180022e3a06ec00118c1036e000896481b30004629409d80022e1204dc001164d02460008b5e811f00045d9408980022dd2043c001160102160008b3c80ff0004589407580025b5a034c0011b6e00046c287790cba00f4ae48d5d00c713f414e40618cba04aa02dc001179e17c45e94025800227d4629401581e603c2001c2dd0cad000602d8001004a01a400a807510321d440f8818503ea016c00080150cb201840018529007a1dfc791806320961d64411807582ca3f6434340639fc632d2030c18503ea000400a957510321d449cf841900c20ad46684061800206140fa80152aea20643a8939f1036196434f91091f8e330a02dc05b02ca207c36a88190ea20094030806916c6000c0008879030a07d4146939f01350186000887900c2018c1638c8480c701840008879030a07d403a84d700c501d643c8061012220643a8818503ea0004a9d808e80c30184012887902ca0bcc06c881880c3016c0b288190ea221e4000806100fe021403a8cbc810b059404284db0831021641087d710f2136c7d88cd680ff000443c8cf500eb0c649cf406180b60594411878510f200940348b8b06c201849d48d2a80c3009402d806917160d8412a816510461e1443c8015073e17b47658ecf055e0ea43868d2680b721e4000818503ea021a000c87900b6000441b8c468003000402d8165102e4a3c40c87bf02e5016e000816510321d4440d802500d219645b1805b06f207d401e8061051a3c8caed405b804a00040348b6310f22fcc3528165103619647e38c12800321e4000805b17c2311c001810480b7000400a818528b63fcc03f80750d4a016c8408c1a80b700540c2945b000201fc03a86a503ea3fcc3418003066a001c14a9081057a305402d8bd880ff00942a38069002a01cc01e8441033600540c2945b0d06000c19a80070426121c1474075802a1a0c5fd86930006104a000c015030a516c01281f51fe601a434186ab00ea00f403f819b0d262fd45ea80072a7e016c19c8819103e205c0a687bf0e6e1fac947875b04e208dca7e82bf0566000203fc69f002a3fcc03f9081182901fe34f8a2721022f6203ac6ab004a06140fa8069002a21e46208be1015a016c51382af17e63b1412a948500aa32dc64a4069804a1a0c03a800300ee01ac0fa80850a521dfc03480250d0601d4001807700d607d403f80858d0601d40018077002a00940428c0703862dc2042c68300ea000c03b802500d607d4a9f8819103e208c3a386d50f0a02c40424075811201d490294ce80eb06140fa80892cfa009404e8075002a55d440f86d510321d1c0588769056a2e1c1798b7881130054aba881f0daa20643a38025030a027413c81f5016201fc5bb4075802a55d440f86d510321d443a380250d0601dc03581f5016201d45bb8bcd05d2198c32090da80eb0054aba88230f0a533c034cfe30111000628881090a26000202dc21b27ba54fa00ac069004a016c2a68255002a5bbc4df850a802b009400a817480b75bbc03a887900b60f7c06d8c4f07c1036e43c96ef00b6403c01e80250a9a036c06e850f0d0e412440c85ed0f7e055206ec8790cb2335c59c8fdd0b05036e43c96ef00b6196462e8c77190a178c2258b0e80eb00942d5805b80b60b740b288192dde21e403a80d987be0b7a03ac05b05ba059440c96ef10f201d440f86d50006026c35282de813733244708cbc80d35bbc04e405badde016c04e405d8cae3b441eb807280b70094b77854d0cfe195c0b28819095a00f428582ea804b01a4b77805d00b63aa406c816510421f5c40c87f101ba06140fa812d004a178c06d94a480bb00f406c809b00b63aa406c816510321d44034805d29990366034805b06f207d409b813501ba036209bd6ef00d104d6aba881f0daa084c3bc8135182a40ec8c081a312a104d61868ef52c65026e16e8165102e4a3c40f86d510321fc404d813502b63e7469a8c091ae501761bc81f500b904b60b288190fe21d446af8c1b1ab64e7c47d80fb19a20af411e90851a1101f634083fc80d3016c03e80dd10f2370c78a806880fb01f443c8dab10f244246bc407d80b621e478a84de80b7016c09680dd05965bbc1bc81f5026e016c0b288190ea2017403e413784060b7475c8136825b016c0b2881b0cb22e9c096417584f60c2c14041578a9e226a0aac8bf2afd054639e93bd050500962038024828312a44f4919b1076060c3df87631f7104fe24e813a827b354c6d6849d217e542c6bd813b963e00f209cc65d105104de33e839304d504ceab58a1e8263434c16e8132825b090401e412982f620e4521411397fe044c68681290c7a0a5a094cbff022630c468641138b2e34440898bff1a220de467f803d03ea178c35190b2824f533c688411b8d4600f2089cd0d0bc206140fa82a321662ffa033c39d00ce0d7c62d89ad09fa3b82073c21316022fe44e98c2681c72c4c3398b3c81c3427482284ed2131037e613811d1679036e859813681b31a2c40c87511e3a036465882bb10c5036631d86610cce0ba45f440d7832a094a048cf3b239d023e6558c9b22123212031c76919350116245918c807f17b42f98220807b) (q (ReplayFast.packedGroup 6 0x47a4968804a803703ec0048ec504aa03acab593f704f6006c9e68178803703ec004831303ea03ac16e8b8b0172000418e822f00ba15342da8dff0ae9002607d800901420962004c0fb01d6006c16e8f9b04aa55ac0468055022a04340ab815f0011015616e8f9b04aa55aca8e808d019e00248f48156803703ec07582552ad6023402a801b005e029406182f080ab0b7412a8b8b061e01740678055026503ae05c80fb04aa049c172819706b603ac12c80bf032103ae32982e306263b1407582cf009702fc025820c832f095409386530ba23b4489f91d1034a09649e78ec4824f09541d189db22c60304b338f9481f701a405c8205041602e400085390cb620343f0917b04f502e601f80fb0cba1a7c093806900ea02e43ec882905ba04c441d87ef0bfa093a093c397033503ee13d81f100d21764105809102aa197480380b90d521fd416e8131049e03ec11e83ac817309ec32e80b9024e041416a812d03e201a41058551101a1bf41288fe910761e9c0fa82d1007a0b3425484470a6a45642b68197034d07c632e81f1026e4c24791803c824f09ec32e869f0dfa4c240f8865d0d3e1f6441d8069024e00f2128c73f020902e6048807f0172026a107c20f04a10aae155807e851b17bc034422d805a0b8c97b81e32a31084611b814102fa02241088081056e0c247fd86d3008a374210dc2c91732086c87b41cb9fce11fc0e58edf12c506ce0e6831a8133026416482231baa19220c4c6bd0c1a25f20a2c67b049d03de14681848077051407b809b033a06140d8865d02361aa401d81750eb205cc17f8e71036505d6406803b0f4e07d4233918b031103de0ba81a304260504180870f0112020407b82b91ba637541164301842609ec01e81b505f3039c27e87bf0fa214ba0bac11b02ea19740a286a90f0a088c1d74175828a0c043528e7102ea08f474d82f9030e00f2180c65d028a00f435186a90eb20bfc07980638832018c0e142ff808e0bee2a3805d2a520d120a2c23700ea051412a82f7047a08bc13b86a7007a0bec03542fd8cfa3c3217dc1f52632061c17cc18f014606520a2c075046e08bc19b8f930c12182c0ba92af08a224fc01782f9017e0bec13f8e73267646440a242fb904a4fdc9d18145886e139c1be84b9067a051478342f9a8723e520bac54702e90bde2f180f28283050410942cb836a044c04782b9060509ce0d180f3052a0dea097c1ab034640c40794127824e40941654127a04a049a037c15b0bd209cc09782b7100201bc231862a85eb15ac08242578066095c2e58c9485e3114486a41618bda17cc220816085db433c0038577218508ce11981b4850b1a8c14242eb8d4212a417584470dfa025c43e84fd02b50bae0d6867324f50b9e29c85db0d42196c37e94c3088e06b463d819e85bf067c09b82a523350b4609b82a5033a540c0d642cd8d4601443fc84a9025a044c165d60303890b1ead98068857f127408442bb857a067215ad32115310ace7c780688193034c06180c910650ac630885d70bbd0aae04e80990359031e0c380c6823b068c08e8194854b17c409b42a3a98a58a4a4f8e1e852f2ce458e8b4d16b21c64591425184a2059214ac00103fe00fc124428f840e042427e812c83fb068c0d581370d3e07f2146c213074e0a34044828f0572068c040849d01ee37eca208dd4851f0a3404482772c290a3601e827b02fe1a9413b88292622039a145c54707a106961ba81a4808b0114732426f87da09ba143c55306510a1632d8fd684f709ec034827703460a14a858213007a111c1c381b4850b0a14b77824e850b068c13d80690bde14fc0da82131b5e00f213dc03f01962d8c127817d04f617b40d182850c5e161c109428584f617b401e86a304ee1f6440081a3061a084a13dc03f008e095475685d30aa643aa13cc4470a1e0b4201fc0d9007a00fc10940038a8a19fc00142778bc6068a0a0c49d034500fe043803f02fe0f1c0da403f807e01a4ad981a2807f095401f8141036903de9a3808101da03dc1668efc83f319740408dd6805319743ec883b0efa401c3fa802903620b7498b8e6d0c8a18ec0fa81f900d209dc08488f12b2d09de4d5908b20a904f60ca88f105ba565c4b58f9b04160d8409e416182c2093a138d3211fcd086e587821b16ad09b606d806900022f94100426b8426106423f837a84d30b5c16a80dc84b352144c9413da6420672074c0e903bd0006000813c81cf000407340e38002038a07fc00101fd00fe000803e81f3000407c40df8002037a108c0010421005e0008016810300040404233800208ca0bcc00102f1020e000808280a300040284029800200a2129c00105090946000858e849f0004407424980020c7a123c0011c9909060009114846f000488d422f800242fa115c0011d99088e00091a28443000472a421d80021aca10bc001048d083e000896684170004afa4207800255ea102c0011b81080e00089a48403000448241f3800222a20f5c00113f1077600089c683b700044e041cf8002261a0e4c0011451071e00084e0838b000464541c38002336a0e0c0011ae906d60008c268367000466041b18002348a0d6c00118f906ae0008ba88347000460c419f800234da0cec0011a0d06660008d4a832b0004599418f80022d4a0c5c00115dd06160008c0a82ff00045fc417d8002) (ReplayFast.packedGroup 6 0x2c01185ed043a151c035833705163e3c0f6933727e2078c228845301aa01b482784e705e64b7c19c82ec804700ec00280410c2201ac99b800b0516008c9f890712841008e0028cb70076184403591790e3a4cdc2a3823707de093c487804f007a1a8c83881f71e4e17fc24482f301a610dc108814b002e008c1be4041849e0014133803b0082017403593f3066d017611b805d003e02a2020c23700760fbc002804100d60974031824e8083001401d8041049e001499b823700c7099c02ec03d00af01a422a828f0a3a49b4704901f088e04da020d33707de3e3c01e8451051e1474229942524ea495479f91f508c60172005c03b07de001412793070c220874005856f00d214fc99b805723ee50949e1891508ae01040d181ab025e39a484281ac80af495c02b845724de0174020845913fe49da02ec2b70355015e06a80c301a639fc8e2804713fe277c0208f4104ca06aa023c439086a139ca36400b87de4c1c10e861124ae093c034853f046e099c1fb92e90af649bc3f387eb0fe220fc2e081d7266e51e406a8485284a4f9493b91f7141e467422c80e500ca04dc0cf960900161ac201dc0050b6a093c0008537007600fc023917b052a17843f18759273e04d400d82f4808f093c2da803b007e011609180008077000429b8249041208846f990ba804f01fc0c5401982ca0a6409a40178356024c0d6400b8cd61abc28a802727f5001600c8085014200140da865d0d4a002c0cf8829270e1bf49848243047600f4000899f0146005a00cc03d0952002c27e8005008a0b5c32e803b00321a940508717012e06540f984471c7a01a407181d9049e228c0518000802f0d8400b8068808b002c0a08005067e0be401e403b80160014041803b010e044401e403b8106011400584d90cba00ea022c0050142068c08e94448033001419f80a1007a00643e887bf205e039a00cc019000a02840228047029a037ca2240478016006400286a5008a1974050803d008e044c02b81c71e31015e0ed86a50cba1edc042905326420a740b782c106ca13fc14840478016006424e80a10cba04ea022c03d0016006424e81b509fa14ba01dcd55007900660d18005014219740ce82bb20a5002e002800b00d2066400c824f0bde14fc01e81c10b4a063a00cc199008e0064002821305ae002c0348545007a0fd40e0818f088e12a40c38e4909ee08f43e08121208500660028213001601a45f28000802f17b42f781450d7d002e10980050d4a002c6188000801700ec0ec80470426015c00c800b000a070402288911c7a13ec041803d0952063c00b8b14808b093c109815b008a094c0ae8063077a0abc02e87550e6e44ec11a4063867e0d841d887c90eba1d443b3939f0a2e01c202bc00500020b5c0ec905d049d011e1098005053205da014c4ad04ad00160148063000a09040d581a3008e18f432086a12b4a01a43aa87e10e961b548bd80b10001011e00281a30cba06ac023812b0339011e00281a303562d4429281ac800b011c05280a1000a046c5a8809900ae020204cc65d03f6192403fc09300fd020632e80b70139015e32e81fb0b2205da002c047000a509405280a12746050407680811bb207e47fd4047814a011c16483351bf202846fb86a90eb21e1403b805701fe020404c953b055502660fd83af02e5015e9bb80a7088650c4060906f0452042a023c0a50592011c04084ab01ed011e02381fb0142015a023c0a5059202840238def1bda1aa43c280991fc605ca04cc2c91bde37b41c982dd21124a62023c077059202940929431049e011c04480870102374c04c40478142011c02bc173042e4572023c65d0132015c32082e9008e063a052c2af000a088a02bc1fb056e1974057800101fa0a346794047843e1d52014c0a1008e01a401480f3083212740bf865d0d42203402b8c310149015e36a8951049d00a603480a104f6197401480050586015c127901b0c9e02d475d405784f6006c02b8005058a0e140d4867b031251fc78f81bb007a0d6c11e82e7014b5bbc000402984f6197403486a10142032c01480b9027900a613d86a1014202cc13d865d01421a843548759014a20ac3e28e43035a00f422392810051032e03480cb04f6197435080a110561aa43d487850eb2033c07581c1038a044ca9d803d03ea0ebc22382af2a463cc2075c27b01421a8432e882b019e1aa43ac87850f8a04fc0f581b1031e056c1d583af023e0b641b4836b058200f432e82eb109e15042a1850d04c5037e04180df002e136489240cf84f61a84050819d0cba0d4a065c27b0cba01a435080a10d521e1405c8fe3033902e605080692b2a08f4acb8183123e00f2059c73f03890296721807e808f00f4031827b0196093c32e80470d4602844c981f5050a1aa4000875905f5018e0bf865d007a03cc3518062814300f42f180a501420bda052c23700ea08bc5b180cb1faa06b419a804502ba093a050c5e3033e12a40ca8075045e09dc11f874f00bb382c03540558a3e0b6c28e404ba73650e4141401b85e6006ca998ba3016600f40989085040a01a411e8183123e0b7a00dd085007a2e8c1bf824d05e6291410e8069047a54cc0c1828f0c860b7a004c0fb01d60b747cd80090626006c083805900a9006e07d80091d8a0954075956b06262e2c16e8f9b2a3a02e400d830f059e)))) (q (q (ReplayFast.packedGroup 6 0x4c41c400f8002000c002800d02b212f433a833303de06f4106904304be003c62289330c01003e000867504be3b041f4898d00660bf410c85c90326045c35f400b801e002a009d35125de03a2007c5a70001002e000800d15d6000c0028159007a1a8c005867903a207bc1f4820d0066410c170823d23c614642c4816f1471002e0a780008013197456e8a99099629e2002c001097e00340028327000e470407a859b0505001e2cb8000800b000425f800304c20034002800725761a6428e86770cf2165c004820d137e078c005947901863eb47ca400b886e4cec0a181691de500260008597104d001e00284bf000e000425f8597087e1a3c49b400780024cec39e859703bd001600084bf000a1a7421f816d02a100160008003208600f435184bf0232169c2cb800728d64cec3b980c1017e030c21b851f28f2092c2c6919f0d1e0f542de82d3209a0d441518d510c2e0012003c0010b4e000c821803d097e0034141829b27ee4f3c7d6805f086e147ca3c80010b2e169c3518119001a092c2c6919f0d1e0f542de82d3209a0d441518d510096001698b8779000e0014109400797d231348d68c1a800b1404b1c89f51ced000e000800d003e169c1f884bf009a0164029828305020a6c86f8fad216900060058003000a1aac0048001000e073c100905103ba080c06d865d00d200f42ee8f74800f002c00080032dde093c1f7854b000a1aac009833d039a17cc8678611111a5a4c65b806b215e001ca36800e8027000400183ef0a963a1cb77824f000a1aac01f84e7141a12fc01e827d0232081c0fa8c4305dd003e1188e50800b003c0028108801f000c000800b07de0014007854b001207240968091007e3a1c11581350cba004c26a8f18802712fc01e811909fa031a007c005026d000e0058003033a000c00581730136002c00281550d3e17ac0c290070e960852001c03d046e0014001824f04ce0a3c007865d01b20504ad4400f8d46004c002800f09520a3c00180011052025c94793110882091c42780690a8e2b9c2e7400f80c206d2001c0050002000c0da81a301b209e41cb80688007004c002800f0d46000432e86a9002e04b40cf82a1038a000c2538019254e08cc03440198016001409680130d460b2c3568628802f001414784a90d46197440686d502724c4404b89ed0882001400085ed1f1e01a442782a480270014000808f011206ac0b284a90cba143c335901f012e4a9c2f684410565003e007800500320362007c0010d56004c00781c302fe19ac254850f0cba407c04b85ed08823e3c07c400f8d46002c1b382cb1eea19740074013811e03c4044865d1ee9003e0da850f0e3d00060058005001e00241158001186200fa007c0770017001401e8013001e002c00b83970002542c117801b0042008c06e809501e1008e01e800b002e0e5c117950b0026006c00780210002008c0b280950209008e0058017072e542c01e828f045e003c009822b00361f6441d8023004209a435487592a22083c1744023825a1ff40e2401b8016005c1cb822f0026542c01f822b0d5200043ac823a8027005c009800b0a9a01cc220853d0bda00fc32e800f00a2008c00d812d005e00f2011d6ef045d005e03a820b00d2004c01f800f002e197402885f10037008c80f40178cba20a4988812d026e00f4147884e802708dc00780510016004c32e950b02820e5c10980d9036a14144b780688027005c009801b004a036408280cd0121009600d869f004e06d41098087084605d401240278d3e1aa43a68215004d005e00b869f026d006e044808f02ee059404e84230d3e00dc02d401380020924a0b880103fa004c00d80888027004c21082128037048c0b2401380021084037400f801619fc007801b035d003e01d803d008600e4117800b051e147401a844d008209cc02280470a9a013c2e786050026003a027c4830e29011e0348447048a4872022c08d04d9010601c822f0081010e01c822f065600ec01e804184e6020c117950b052a010c1bd8419026a01041634043836a036410984d91719010620c81c3026a13647b181611be900ee01c822f04e60afc022814080735bbc0054035851e1474912402f851e327a010c1b501b2084c0bf849b02f9002e01d800500160fbc2a5802f00423eac24480350a8e414403593071d5a0cdc7c783f5085a09d42418f3708a61bdc125852300f900d6002802f00423eac244824f04ce087401c802f004200ec122826e805f00ec002800b07de093c017821d07de00bc034853f00ea082c1fb82670af600d43f34039808e00f201ad55f007d00be14593068043008401d800b000a18442a383f500d60fbc2a581e51d0e32dc2ef82b104ea0a1c5068ee325be0ce450383bc804300ec002800b00820fbc2a582610ab2093c027854720a201ac0f683371f1e0fd474393f304ea00f4147851d02a6015c79b843309ce0df401c804300ba4b7c228802f078200841f381e90f1a1bac01a91950aee497202ec3bf077a0ce41828a07061e249202bc00b00760014027806b066e09d402083ef097210dc9d083bf077a05b47c2404f80760014127821d007a01d40348267051e147493a804704de110499f82bf026d011e03a805680830fbc127856f260e10e402386110206511c7708023851e00f200bc0170345002e01d8005049e) (q (ReplayFast.packedGroup 5 0x3e000800d00460b24003841f08624cec00c81cd0b2e169c01e801101a202fc069936b26a200ac25f801d08a2195411283330432469c28e81b9003e003a008c001004600642cb803d0d4600845758011097e046400d4011800200340118a430b2e0b240038431267600640e684b523d2082404f8f6d1dd6446488980111e05008e00080072676165c006802280430004003933b0b2e003401080239fca077c0c691c280430004003841f08624cec00c800d039a165c01e82c9003f183c005c001204200345c98b990cb6000400682b7057a2e5c2718b90800f000400c868f0b2e169c00384b5126e000c00f84371f56255c005401f8002165c00384b500060034164868f126e00640e685a71d0651e406a89570635006e0e8809f1cd9001e0008019001a07342cb85a7007a00ac25f8007255e51e411c80d501a63eb48f480ab1072006c00f809f1eca0c6a00fc1cd01c1006e000800d039a006401585a7000e51e406980ab1072165c25f86510192354406a803d0d4607d44ae833303a2469c32e808b06c24c8454b40078002006425f8651005600340e685970b4e00f43518437089a47047d58453015620e4575801b1eca0ccc0e891a7000e19741b081f5056a0084244801f0b9e022c311402195d606f41f18e470a31007e575865d007a1a8c15a8fab09120c0c2e78a9f152e02f454d401b800200340e68019086e11340558839007a1bb425f91e90056114c2cb800e80330004347800d039a165c25984bd0856000c164946f0666006418881b28033000400682c9107204a404f9092802f24640bd401398622bca007c001041200340e6809f01c1002e000800d0592001e000800d0365000e0008003000a00f4006800b0b1a001c0098293001d004e000800d015a083496881e103c608b433a86770d1e1474009827f279e3eb4446814b0792019a009c70723224cec7d0400f8002000c00284bd00161634003800f007a0f7400690431192004c383933b01de030405f80c302f6147c0a5893f218a169c3ca868f0cae14d42ab85c923c655041d2801915c238fc46d8ebe8027000400180050016163482188c9097a001c007803d07ba00347f2828302f60abc8e093cf1f5a431428f814b127e169c3ca868f0cae14d42ab85c923c6550400c801a801f0004006864f03de1a54106842b052605ec087814b017e4f3c512400b8002165c000800d066600040018005001e002c00b801326aa0a9c0db835907d2169c006803d0a3a07340ac84bd07ba19e418881ef0cae083401985350aae410c2e6801903660abc81e801b9d620a5a00cc6a31d2620140ff80e0802f000400681cd097a) (ReplayFast.packedGroup 4 0x1e4218816d02e2107c0b384bf0056194400580c501a2034c0d08f37045211440ea800f03ce0044309846f1ebe3bb41568f611eb23bfc0248065051203941e18b93098a098c7a281011f7d004610482c91dd6086c84982bd0025003e1049021059200f435181cb0c3217fc0458b99002a4482005c001095e195434780070b2e001410490210b1a169c01e800d0322002c28e81cb206e09ac775839d1606236a005c001007a12bc0c886550ca2408416486a31e42002cb5e8029128a0d8400782711fce0af46f3400f84123bac045821a80170ffc02a943b0a3d001600080070b1a165c2d3803d0d4600340ac80050d1e000c32a84af096612d4005933b00f205c403d81df1fca246c16793cf03ea08b401881911aa20a7c157966701163ad414b400b801205ec0a580d3089a0f4a004c001001a3df437b9621086d001600080070b1a165c00686990c9a001425e842b23c206040568292800f00042cb85a7007a1a8c00681cd000e4aec34c864d0cf2002c002868d07ba10ac00491dd028e052405680bf279e0aa2004caeb03a200240ae8fa514ed002e00080070d3219e401e85970002003416492bb03960824005910e800f000400681cd0b2e00f400c80072676008c164800f036e22ac055802b017e034c0df845128da002c0708f590c25))) (q (ReplayFast.packedGroup 3 0x169c6ed8f7d0dee003e21b92af001d002e0008009001a001c002859704120b242c685a7097a47840168227021500260008007001a00142cb858d029a169c01e86a30d1e002425984bd082210ac221857300163df40b1893f0002082400682c90176074c5c98315222e3c0c12d8e5c8017000400682c902f6431400886131dda39041188f588013000434780070b2e001400682c90b1a169c00580150012005c25a8573002500260b5885d0011005e00b84be802b00040058007001a00142cb82c90b1a169c06880d3089a08a421b9479005605ac009c2090635002e0008597000a003416480070b1a169c01e86a32676) (q (ReplayFast.packedGroup 2 0x3a9c34a86790c9a003400185970a3a072c10482c9223e035c8a54005800200f40068597000e1634002820900124aec34c864d001610ac25f816903964252005c00100121a6432592bb000a001c2c685970b4e00340058011233e0344069844d001d004600080090d32002c32592bb000e165c002800d0b1a) (ReplayFast.packedGroup 0 0x109ca0004002869d007a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37514 : (runProg 6 (evenMask 217) (s37514,get4 s37514 0) p37514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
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
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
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
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6049 := (m.poolC false [5, 18] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6215 := (m.poolC false [10, 39] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h20 h28 h30 h52 h56 h64 h84 h90 h100 h106 h107 h110 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u109 := (R u126 (R u110 (R u106 Z2380 106) 110) 126)
  have u112 := (R u126 (R u110 (R u106 Z2386 106) 110) 126)
  have u102 := (R u126 (R u110 (R u106 Z2391 106) 110) 126)
  have u78 := (R u126 (R u110 (R u106 Z2393 106) 110) 126)
  have good : Claims4 f s37514 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3827,Z7224,(R u1 Z4 1)⟩,⟨Z882,(R Z4671 u112 112),(R Z7738 u28 28),Z882⟩,⟨(R Z1788 u36 36),(R (R Z5344 u90 90) u109 109),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2851,Z6641,Z2851,Z2851⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4064 u78 78),Z7377,(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z4815 u102 102),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u7 Z1997 7),(R (R Z5473 u107 107) u109 109),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3069 u107 107),(R Z6829 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4296 u90 90),Z7497,(R u1 Z392 1)⟩,⟨(R Z1365 u28 28),(R (R Z4950 u78 78) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2404,(R Z5602 u102 102),Z2404,Z2404⟩,⟨Z3413,(R Z6943 u16 16),Z3413,Z3413⟩⟩,⟨⟨Z598,Z4450,Z7604,Z598⟩,⟨Z1581,Z5216,Z1581,Z1581⟩,⟨(R Z2638 u52 52),(R Z5809 u107 107),(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3617,Z7099,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3863,(R Z7254 u28 28),(R u65 Z25 65)⟩,⟨Z961,Z4716,(R Z7758 u28 28),Z961⟩,⟨(R u100 Z1855 100),(R (R Z5384 u90 90) u107 107),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u56 Z2888 56),Z6740,(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z285,(R Z4107 u78 78),(R Z7412 u16 16),Z285⟩,⟨(R u71 Z1165 71),(R (R Z4850 u102 102) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u56 Z2046 56),(R Z5492 u112 112),(R u56 Z2046 56),(R u56 Z2046 56)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6858,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z461,(R Z4338 u109 109),Z7521,Z461⟩,⟨Z1389,(R (R Z4983 u78 78) u109 109),Z1389,Z1389⟩,⟨(R (R (R Z2450 u107 107) u109 109) u112 112),(R Z5632 u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112),(R (R (R Z2450 u107 107) u109 109) u112 112)⟩,⟨Z3451,(R Z6990 u52 52),Z3451,Z3451⟩⟩,⟨⟨Z705,(R Z4546 u102 102),Z7639,Z705⟩,⟨Z1603,(R (R Z5261 u102 102) u112 112),Z1603,Z1603⟩,⟨Z2660,(R Z5831 u109 109),Z2660,Z2660⟩,⟨Z3665,Z7139,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,Z7291,(R u1 Z41 1)⟩,⟨Z1028,(R Z4768 u90 90),Z7784,Z1028⟩,⟨Z1871,(R Z5403 u90 90),Z1871,Z1871⟩,⟨(R u57 Z2944 57),(R Z6764 u16 16),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4219 u107 107),(R (R Z7445 u16 16) u28 28),(R u71 Z321 71)⟩,⟨(R u56 Z1202 56),(R Z4878 u109 109),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2194,Z5519,Z2194,Z2194⟩,⟨(R (R Z3260 u125 125) u128 128),Z6889,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z522,Z4366,Z7554,Z522⟩,⟨Z1458,(R (R (R Z5029 u78 78) u109 109) u112 112),Z1458,Z1458⟩,⟨(R u57 Z2524 57),(R (R Z5730 u102 102) u109 109),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3522,(R Z7036 u52 52),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z751 71),(R Z4613 u107 107),Z7678,(R u71 Z751 71)⟩,⟨Z1659,(R Z5292 u112 112),Z1659,Z1659⟩,⟨Z2741,Z5858,Z2741,Z2741⟩,⟨Z3737,Z7174,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4019 u109 109),Z7309,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R Z4793 u90 90),Z7827,Z1076⟩,⟨Z1936,Z5429,Z1936,Z1936⟩,⟨(R u57 Z3019 57),Z6799,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4262 u90 90),(R Z7469 u16 16),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),Z4900,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5560 u109 109),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨Z3353,Z6912,Z3353,Z3353⟩⟩,⟨⟨Z577,Z4408,(R Z7586 u52 52),Z577⟩,⟨Z1553,(R Z5193 u90 90),Z1553,Z1553⟩,⟨(R Z2586 u52 52),(R Z5752 u102 102),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3577,(R Z7075 u16 16),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z840 65),(R Z4641 u109 109),Z7715,(R u65 Z840 65)⟩,⟨Z1731,(R Z5321 u90 90),Z1731,Z1731⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6245,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3780,(R Z7201 u16 16),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3831,(R Z7238 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z4678,(R Z7744 u28 28),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1794 100),(R Z5348 u90 90),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2865,Z6705,Z2865,Z2865⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4079 u78 78) u102 102),Z7385,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),Z4820,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),(R Z5477 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6836,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4311 u90 90),Z7506,(R u65 Z421 65)⟩,⟨Z1370,(R (R Z4957 u78 78) u107 107),Z1370,Z1370⟩,⟨Z2409,(R Z5607 u102 102),Z2409,Z2409⟩,⟨Z3424,Z6953,Z3424,Z3424⟩⟩,⟨⟨Z615,Z4466,Z7615,Z615⟩,⟨Z1586,(R Z5227 u109 109),Z1586,Z1586⟩,⟨Z2644,(R Z5816 u107 107),Z2644,Z2644⟩,⟨Z3632,Z7103,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3873,Z7259,(R u65 Z29 65)⟩,⟨(R Z968 u84 84),Z4732,(R Z7762 u28 28),(R Z968 u84 84)⟩,⟨(R u100 Z1859 100),(R (R Z5389 u90 90) u107 107),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),Z6745,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4116 u78 78),(R Z7420 u16 16),(R (R Z298 u78 78) u102 102)⟩,⟨(R u71 Z1172 71),(R Z4855 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z5497,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6871,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4343 u112 112),(R Z7528 u28 28),(R (R Z487 u78 78) u90 90)⟩,⟨Z1393,(R Z4990 u78 78),Z1393,Z1393⟩,⟨Z2459,Z5641,Z2459,Z2459⟩,⟨Z3456,(R Z6997 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4590 u107 107) u109 109),(R Z7649 u28 28),(R u7 Z722 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5266 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2664,(R Z5838 u112 112),Z2664,Z2664⟩,⟨Z3677,Z7155,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3947 u112 112),(R Z7295 u16 16),(R u1 Z45 1)⟩,⟨Z1047,Z4778,Z7791,Z1047⟩,⟨Z1893,(R Z5408 u90 90),Z1893,Z1893⟩,⟨(R u57 Z2948 57),(R Z6779 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4226 u112 112),(R (R Z7449 u16 16) u28 28),(R u71 Z326 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4883 u112 112),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2202,(R Z5536 u102 102),Z2202,Z2202⟩,⟨Z3319,Z6893,Z3319,Z3319⟩⟩,⟨⟨(R Z544 u107 107),(R Z4379 u102 102),Z7563,(R Z544 u107 107)⟩,⟨(R Z1470 u30 30),(R (R Z5034 u78 78) u109 109),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 Z2541 121),(R (R Z5734 u102 102) u112 112),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3530,Z7040,Z3530,Z3530⟩⟩,⟨⟨(R Z805 u78 78),(R Z4618 u107 107),(R Z7691 u28 28),(R Z805 u78 78)⟩,⟨(R u65 Z1689 65),Z5301,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2758,Z5868,Z2758,Z2758⟩,⟨Z3754,(R Z7186 u52 52),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4026,Z7325,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1086,(R Z4798 u90 90),(R Z7832 u52 52),Z1086⟩,⟨(R Z1949 u46 46),(R Z5436 u112 112),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3029 57),(R Z6804 u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4277 u90 90) u107 107),(R Z7476 u16 16),(R u71 Z361 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z4929 u78 78) u109 109),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u106 Z2284 106),(R Z5565 u109 109),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3373,Z6926,Z3373,Z3373⟩⟩,⟨⟨Z583,Z4419,(R Z7590 u28 28),Z583⟩,⟨Z1558,(R (R Z5199 u90 90) u107 107),Z1558,Z1558⟩,⟨(R (R Z2608 u118 118) u122 122),(R (R Z5792 u107 107) u109 109),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3593,(R Z7079 u16 16),Z3593,Z3593⟩⟩,⟨⟨(R u65 Z849 65),(R Z4646 u109 109),Z7720,(R u65 Z849 65)⟩,⟨(R u106 (R u100 Z1740 100) 106),(R Z5326 u90 90),(R u106 (R u100 Z1740 100) 106),(R u106 (R u100 Z1740 100) 106)⟩,⟨(R u62 Z2790 62),(R Z6335 u16 16),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3787,Z7209,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3837,Z7244,(R u1 Z16 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z4690,(R Z7749 u28 28),(R (R Z916 u84 84) u90 90)⟩,⟨(R u100 Z1847 100),(R (R (R Z5366 u90 90) u102 102) u112 112),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R Z2872 u120 120),Z6723,(R Z2872 u120 120),(R Z2872 u120 120)⟩⟩,⟨⟨Z247,(R (R Z4088 u78 78) u107 107),(R Z7399 u16 16),Z247⟩,⟨(R u7 Z1143 7),(R Z4827 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),(R Z5482 u109 109),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3107,(R Z6843 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z428 65),Z4318,Z7513,(R u65 Z428 65)⟩,⟨Z1375,(R Z4962 u78 78),Z1375,Z1375⟩,⟨Z2415,(R Z5623 u107 107),Z2415,Z2415⟩,⟨Z3430,Z6965,Z3430,Z3430⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4524 u102 102) u109 109),(R Z7621 u52 52),(R (R Z647 u78 78) u109 109)⟩,⟨Z1591,(R Z5236 u102 102),Z1591,Z1591⟩,⟨Z2648,(R (R Z5821 u109 109) u112 112),Z2648,Z2648⟩,⟨Z3642,(R Z7118 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3877,Z7267,(R u65 Z33 65)⟩,⟨(R u20 Z976 20),(R Z4737 u78 78),(R Z7767 u28 28),(R u20 Z976 20)⟩,⟨(R u100 Z1863 100),(R (R Z5393 u90 90) u109 109),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R u57 Z2936 57),Z6750,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4191 u90 90),(R Z7436 u16 16),(R u7 Z309 7)⟩,⟨(R u20 Z1183 20),(R (R Z4869 u107 107) u112 112),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R u106 Z2164 106),Z5505,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3233 u64 64),Z6878,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z503,Z4348,Z7536,Z503⟩,⟨Z1439,(R (R Z5008 u78 78) u102 102),Z1439,Z1439⟩,⟨(R (R Z2479 u16 16) u64 64),(R (R Z5719 u102 102) u107 107),(R (R Z2479 u16 16) u64 64),(R (R Z2479 u16 16) u64 64)⟩,⟨Z3505,Z7003,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4596 u107 107) u112 112),Z7666,(R u71 Z736 71)⟩,⟨Z1637,(R Z5280 u107 107),Z1637,Z1637⟩,⟨(R u100 Z2700 100),(R Z5843 u112 112),(R u100 Z2700 100),(R u100 Z2700 100)⟩,⟨Z3716,Z7162,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3986 u90 90),(R Z7299 u16 16),(R u65 Z65 65)⟩,⟨Z1054,Z4783,Z7802,Z1054⟩,⟨(R (R Z1919 u102 102) u109 109),(R Z5414 u90 90),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u121 Z2961 121),(R (R Z6783 u16 16) u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4248,(R Z7455 u16 16),(R u71 Z330 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4888 u112 112),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2210,(R Z5541 u102 102),Z2210,Z2210⟩,⟨Z3328,Z6897,Z3328,Z3328⟩⟩,⟨⟨Z550,(R Z4390 u109 109),Z7572,Z550⟩,⟨Z1484,(R (R Z5038 u78 78) u112 112),Z1484,Z1484⟩,⟨(R u121 Z2548 121),(R Z5739 u102 102),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3564,Z7062,Z3564,Z3564⟩⟩,⟨⟨(R Z809 u112 112),(R (R Z4624 u109 109) u112 112),Z7699,(R Z809 u112 112)⟩,⟨(R u65 Z1698 65),Z5309,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2767 u118 118) u125 125),Z6049,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3759,(R (R Z7192 u16 16) u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,Z4044,Z7337,Z141⟩,⟨(R Z1101 u30 30),(R Z4804 u107 107),(R Z7844 u52 52),(R Z1101 u30 30)⟩,⟨(R u7 Z1984 7),(R (R Z5455 u102 102) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3033 57),Z6811,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4282 u90 90) u109 109),(R Z7483 u16 16),(R u71 Z365 71)⟩,⟨Z1341,(R (R Z4937 u78 78) u90 90),Z1341,Z1341⟩,⟨(R Z2316 u46 46),(R Z5571 u112 112),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3382,(R Z6935 u16 16),Z3382,Z3382⟩⟩,⟨⟨Z589,(R Z4435 u107 107),(R Z7594 u28 28),Z589⟩,⟨Z1563,(R Z5203 u90 90),Z1563,Z1563⟩,⟨Z2613,(R (R Z5797 u107 107) u112 112),Z2613,Z2613⟩,⟨Z3608,Z7087,Z3608,Z3608⟩⟩,⟨⟨(R u65 Z856 65),(R Z4654 u112 112),Z7727,(R u65 Z856 65)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R (R Z5333 u90 90) u112 112),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u56 Z2827 56),(R Z6363 u28 28),(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3803,(R Z7213 u52 52),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R Z7250 u28 28),(R u65 Z20 65)⟩,⟨(R u20 Z924 20),Z4704,(R Z7753 u28 28),(R u20 Z924 20)⟩,⟨(R u100 Z1851 100),(R (R Z5371 u90 90) u102 102),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2876 u120 120),(R Z6733 u16 16),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z267,(R (R Z4095 u78 78) u112 112),(R Z7405 u16 16),Z267⟩,⟨(R u7 Z1149 7),Z4833,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u56 Z2033 56),(R Z5487 u109 109),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R (R Z3120 u122 122) u128 128),Z6849,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z440,(R Z4328 u102 102),Z7517,Z440⟩,⟨Z1384,(R (R Z4968 u78 78) u102 102),Z1384,Z1384⟩,⟨Z2426,(R Z5627 u109 109),Z2426,Z2426⟩,⟨Z3445,(R Z6980 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4532 u102 102),(R Z7630 u52 52),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1598,Z5241,Z1598,Z1598⟩,⟨Z2655,(R Z5826 u109 109),Z2655,Z2655⟩,⟨Z3649,(R Z7128 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3881,Z7282,(R u1 Z37 1)⟩,⟨(R (R (R u20 Z995 20) u28 28) u52 52),(R Z4745 u78 78),Z7779,(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u100 Z1867 100),(R (R Z5398 u90 90) u112 112),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R u57 Z2940 57),Z6758,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4200,(R Z7440 u16 16),(R u7 Z317 7)⟩,⟨(R u56 Z1197 56),(R Z4874 u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u110 (R u106 Z2175 106) 110),(R Z5513 u109 109),(R u110 (R u106 Z2175 106) 110),(R u110 (R u106 Z2175 106) 110)⟩,⟨Z3256,Z6885,Z3256,Z3256⟩⟩,⟨⟨Z515,Z4355,Z7549,Z515⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5023 u78 78) u107 107),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u57 Z2512 57),(R (R (R Z5725 u102 102) u109 109) u112 112),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3515,(R Z7025 u52 52),Z3515,Z3515⟩⟩,⟨⟨(R u71 Z745 71),(R Z4602 u107 107),Z7674,(R u71 Z745 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5287 u109 109),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2729,(R Z5849 u112 112),Z2729,Z2729⟩,⟨Z3729,(R Z7168 u52 52),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3996,(R Z7303 u16 16),(R u65 Z69 65)⟩,⟨Z1070,(R (R Z4788 u90 90) u102 102),Z7822,Z1070⟩,⟨Z1925,(R Z5423 u109 109),Z1925,Z1925⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6790 u16 16),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z334,(R Z4256 u90 90),(R Z7462 u16 16),Z334⟩,⟨(R u57 Z1245 57),Z4893,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2249,(R Z5554 u107 107),Z2249,Z2249⟩,⟨Z3339,(R Z6902 u16 16),Z3339,Z3339⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4396 u112 112),Z7581,(R (R Z572 u16 16) u28 28)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5046 u78 78),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2560,(R Z5745 u102 102),Z2560,Z2560⟩,⟨Z3570,(R Z7071 u16 16),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z817 1),(R Z4630 u109 109),Z7709,(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R (R Z5316 u90 90) u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6083,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3763,(R Z7197 u16 16),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),(R (R Z4058 u78 78) u90 90),(R Z7359 u28 28),(R u100 Z182 100)⟩,⟨Z1114,Z4808,(R Z7849 u52 52),Z1114⟩,⟨(R u7 Z1992 7),(R Z5459 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3048 121),(R Z6816 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4288 u90 90) u112 112),(R Z7491 u28 28),(R u71 Z369 71)⟩,⟨Z1359,(R (R (R Z4944 u78 78) u90 90) u109 109),Z1359,Z1359⟩,⟨Z2321,Z5582,Z2321,Z2321⟩,⟨Z3388,(R Z6939 u16 16),Z3388,Z3388⟩⟩,⟨⟨Z593,(R Z4442 u112 112),Z7599,Z593⟩,⟨Z1574,(R Z5211 u102 102),Z1574,Z1574⟩,⟨Z2633,(R Z5803 u107 107),Z2633,Z2633⟩,⟨Z3613,Z7091,Z3613,Z3613⟩⟩,⟨⟨Z873,(R Z4665 u112 112),(R Z7734 u28 28),Z873⟩,⟨Z1777,(R Z5338 u90 90),Z1777,Z1777⟩,⟨(R u56 Z2833 56),(R Z6495 u28 28),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3823,Z7220,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3828,(R Z7225 u52 52),(R u1 Z5 1)⟩,⟨Z897,(R Z4672 u112 112),(R (R Z7739 u28 28) u52 52),Z897⟩,⟨(R Z1790 u36 36),(R (R Z5345 u90 90) u112 112),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2862,Z6661,Z2862,Z2862⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4067 u78 78),Z7382,(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z4817 u107 107),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2007 71),(R (R Z5474 u107 107) u112 112),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3071,Z6832,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z398 1),(R Z4306 u90 90),(R Z7499 u52 52),(R u1 Z398 1)⟩,⟨(R Z1366 u28 28),(R Z4952 u78 78),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2406,(R Z5603 u102 102),Z2406,Z2406⟩,⟨Z3415,Z6948,Z3415,Z3415⟩⟩,⟨⟨Z599,Z4455,Z7609,Z599⟩,⟨Z1582,Z5218,Z1582,Z1582⟩,⟨Z2640,(R Z5810 u107 107),Z2640,Z2640⟩,⟨Z3618,Z7100,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3864,(R (R Z7255 u28 28) u52 52),(R u65 Z26 65)⟩,⟨(R Z964 u84 84),Z4719,(R Z7759 u28 28),(R Z964 u84 84)⟩,⟨(R u100 Z1856 100),(R (R Z5385 u90 90) u107 107),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),Z6741,(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4108 u78 78),(R (R Z7413 u16 16) u28 28),(R Z294 u78 78)⟩,⟨(R u71 Z1167 71),(R (R Z4852 u102 102) u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2052 u36 36),(R Z5493 u112 112),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6860,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z462 u42 42),(R Z4339 u109 109),(R Z7524 u28 28),(R Z462 u42 42)⟩,⟨Z1390,(R Z4985 u78 78),Z1390,Z1390⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z5636 u112 112),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3452,(R Z6993 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u7 Z716 7),(R Z4547 u102 102),(R Z7641 u52 52),(R u7 Z716 7)⟩,⟨Z1604,(R Z5262 u102 102),Z1604,Z1604⟩,⟨Z2661,(R Z5833 u109 109),Z2661,Z2661⟩,⟨Z3670,Z7144,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R Z7292 u52 52),(R u1 Z42 1)⟩,⟨Z1032,Z4771,(R Z7785 u52 52),Z1032⟩,⟨Z1873,(R Z5404 u90 90),Z1873,Z1873⟩,⟨(R u57 Z2945 57),Z6766,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4220 u107 107),(R (R Z7446 u16 16) u28 28),(R u71 Z322 71)⟩,⟨Z1210,(R Z4879 u109 109),Z1210,Z1210⟩,⟨Z2196,(R (R Z5533 u102 102) u107 107),Z2196,Z2196⟩,⟨(R (R Z3261 u125 125) u128 128),Z6890,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z540,Z4368,Z7558,Z540⟩,⟨Z1461,(R (R Z5030 u78 78) u109 109),Z1461,Z1461⟩,⟨(R u57 Z2525 57),(R (R Z5731 u102 102) u109 109),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3524,Z7037,Z3524,Z3524⟩⟩,⟨⟨Z754,(R Z4614 u107 107),Z7684,Z754⟩,⟨(R u1 Z1663 1),(R Z5293 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2743,Z5859,Z2743,Z2743⟩,⟨Z3738,Z7175,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4020 u109 109),(R Z7310 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R Z4794 u90 90),Z7829,Z1077⟩,⟨Z1937,(R Z5432 u102 102),Z1937,Z1937⟩,⟨(R u57 Z3020 57),Z6800,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4263 u90 90),(R Z7470 u16 16),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),Z4903,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2267 u36 36),(R Z5561 u109 109),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨Z3355,Z6918,Z3355,Z3355⟩⟩,⟨⟨Z578,Z4414,Z7587,Z578⟩,⟨Z1554,(R Z5194 u90 90),Z1554,Z1554⟩,⟨Z2590,(R (R (R Z5789 u107 107) u109 109) u112 112),Z2590,Z2590⟩,⟨Z3579,(R Z7076 u16 16),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z843 65),(R Z4642 u109 109),Z7717,(R u65 Z843 65)⟩,⟨(R (R Z1734 u36 36) u42 42),(R Z5322 u90 90),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6255 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3783,Z7202,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3832,Z7239,(R u1 Z13 1)⟩,⟨(R Z913 u84 84),Z4679,(R Z7745 u28 28),(R Z913 u84 84)⟩,⟨(R Z1817 u107 107),(R Z5350 u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2866,Z6713,Z2866,Z2866⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4080 u78 78) u102 102),(R Z7386 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),Z4821,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),(R Z5479 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z6837 u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),Z4314,Z7508,(R u65 Z422 65)⟩,⟨Z1372,(R (R Z4958 u78 78) u109 109),Z1372,Z1372⟩,⟨Z2411,(R (R Z5617 u107 107) u109 109),Z2411,Z2411⟩,⟨Z3425,Z6956,Z3425,Z3425⟩⟩,⟨⟨Z618,Z4467,Z7618,Z618⟩,⟨Z1588,Z5229,Z1588,Z1588⟩,⟨Z2645,(R (R Z5817 u109 109) u112 112),Z2645,Z2645⟩,⟨Z3633,Z7104,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3874,Z7261,(R u65 Z30 65)⟩,⟨Z969,(R Z4734 u78 78),(R Z7763 u28 28),Z969⟩,⟨(R u100 Z1860 100),(R (R (R Z5390 u90 90) u109 109) u112 112),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z6746 u52 52),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4118 u78 78),(R (R Z7421 u16 16) u52 52),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),(R Z4857 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2099 57),Z5498,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3211,(R Z6872 u52 52),Z3211,Z3211⟩⟩,⟨⟨Z493,(R Z4344 u112 112),(R (R Z7529 u28 28) u52 52),Z493⟩,⟨Z1426,(R (R (R Z5004 u78 78) u102 102) u109 109),Z1426,Z1426⟩,⟨(R (R Z2475 u46 46) u64 64),Z5642,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3458,(R Z6998 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4592 u107 107) u109 109),(R (R Z7650 u28 28) u52 52),(R u7 Z723 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5267 u102 102),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2665,(R Z5839 u112 112),Z2665,Z2665⟩,⟨Z3689,Z7157,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3966,(R Z7296 u16 16),(R u65 Z62 65)⟩,⟨Z1049,Z4779,(R Z7792 u52 52),Z1049⟩,⟨Z1894,(R Z5410 u90 90),Z1894,Z1894⟩,⟨(R u121 Z2955 121),(R Z6780 u16 16),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4231,(R (R Z7450 u16 16) u28 28),(R u71 Z327 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4884 u112 112),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2204,(R Z5537 u102 102),Z2204,Z2204⟩,⟨Z3321,Z6894,Z3321,Z3321⟩⟩,⟨⟨(R Z545 u107 107),(R Z4386 u107 107),(R Z7564 u52 52),(R Z545 u107 107)⟩,⟨(R Z1471 u30 30),(R (R Z5035 u78 78) u109 109),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2542 121),(R (R Z5736 u102 102) u112 112),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3531,Z7041,Z3531,Z3531⟩⟩,⟨⟨(R (R Z806 u78 78) u112 112),(R Z4619 u107 107),(R Z7693 u28 28),(R (R Z806 u78 78) u112 112)⟩,⟨(R u65 Z1692 65),Z5302,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2761,Z5871,Z2761,Z2761⟩,⟨Z3756,(R Z7188 u16 16),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4030,Z7326,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,Z4799,(R Z7838 u52 52),Z1088⟩,⟨(R Z1950 u46 46),Z5437,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u57 Z3030 57),Z6806,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4278 u90 90) u107 107),(R (R Z7477 u16 16) u52 52),(R u71 Z362 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4931 u78 78),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u100 Z2288 100),(R Z5566 u112 112),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3375,(R Z6932 u16 16),Z3375,Z3375⟩⟩,⟨⟨Z584,Z4420,(R Z7591 u28 28),Z584⟩,⟨Z1559,(R (R Z5200 u90 90) u109 109),Z1559,Z1559⟩,⟨(R Z2610 u122 122),(R (R Z5794 u107 107) u109 109),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3594,Z7082,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z851 65),(R Z4647 u109 109),(R Z7721 u52 52),(R u65 Z851 65)⟩,⟨(R u100 Z1741 100),(R (R Z5329 u90 90) u102 102),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u62 Z2792 62),(R Z6337 u16 16),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3789,Z7210,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3839,Z7245,(R u1 Z17 1)⟩,⟨Z917,Z4691,(R Z7750 u28 28),Z917⟩,⟨(R u100 Z1848 100),(R (R Z5367 u90 90) u102 102),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2873 u120 120),Z6725,(R Z2873 u120 120),(R Z2873 u120 120)⟩⟩,⟨⟨Z261,(R (R Z4091 u78 78) u109 109),(R Z7400 u16 16),Z261⟩,⟨(R u7 Z1145 7),(R Z4830 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R Z5483 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3117,(R Z6844 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u65 Z430 65),Z4319,Z7514,(R u65 Z430 65)⟩,⟨Z1376,(R Z4964 u78 78),Z1376,Z1376⟩,⟨Z2417,(R Z5624 u107 107),Z2417,Z2417⟩,⟨Z3433,Z6968,Z3433,Z3433⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4526 u102 102) u112 112),Z7623,(R (R Z649 u78 78) u109 109)⟩,⟨Z1592,(R Z5238 u107 107),Z1592,Z1592⟩,⟨Z2649,(R (R Z5822 u109 109) u112 112),Z2649,Z2649⟩,⟨Z3644,Z7122,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3878,Z7275,(R u65 Z34 65)⟩,⟨(R u20 Z982 20),(R (R Z4740 u78 78) u102 102),(R (R Z7768 u28 28) u52 52),(R u20 Z982 20)⟩,⟨(R u100 Z1864 100),(R (R Z5395 u90 90) u109 109),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R u57 Z2937 57),Z6751,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u7 Z312 7),Z4195,(R Z7437 u16 16),(R u7 Z312 7)⟩,⟨(R u56 (R u20 Z1189 20) 56),(R Z4870 u107 107),(R u56 (R u20 Z1189 20) 56),(R u56 (R u20 Z1189 20) 56)⟩,⟨(R u110 (R u106 Z2167 106) 110),Z5508,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨(R Z3234 u64 64),(R Z6879 u52 52),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z509,Z4350,Z7543,Z509⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5010 u78 78) u102 102),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R Z5720 u102 102) u107 107),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3508,Z7017,Z3508,Z3508⟩⟩,⟨⟨(R u71 Z739 71),(R Z4598 u107 107),Z7667,(R u71 Z739 71)⟩,⟨Z1638,(R Z5283 u107 107),Z1638,Z1638⟩,⟨(R u100 Z2706 100),(R Z5845 u112 112),(R u100 Z2706 100),(R u100 Z2706 100)⟩,⟨Z3719,Z7163,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3988 u90 90),(R Z7300 u16 16),(R u65 Z66 65)⟩,⟨Z1056,(R Z4784 u90 90),Z7811,Z1056⟩,⟨(R (R Z1921 u102 102) u109 109),(R Z5417 u90 90),(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,⟨(R u121 Z2962 121),(R Z6786 u16 16),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4251,(R Z7456 u16 16),(R u71 Z331 71)⟩,⟨Z1235,Z4889,Z1235,Z1235⟩,⟨Z2212,(R (R Z5551 u107 107) u109 109),Z2212,Z2212⟩,⟨Z3333,Z6898,Z3333,Z3333⟩⟩,⟨⟨Z555,(R Z4391 u109 109),(R Z7576 u52 52),Z555⟩,⟨Z1487,(R (R Z5040 u78 78) u112 112),Z1487,Z1487⟩,⟨(R u121 Z2550 121),(R Z5741 u102 102),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3566,(R Z7068 u16 16),Z3566,Z3566⟩⟩,⟨⟨(R (R Z810 u78 78) u112 112),(R Z4626 u109 109),Z7701,(R (R Z810 u78 78) u112 112)⟩,⟨(R u65 Z1700 65),Z5312,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6057,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3760,(R Z7193 u16 16),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z4046,Z7342,(R u20 Z155 20)⟩,⟨(R Z1102 u30 30),(R Z4805 u109 109),Z7845,(R Z1102 u30 30)⟩,⟨(R u7 Z1986 7),(R (R Z5456 u102 102) u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3034 57),Z6812,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4283 u90 90) u109 109),(R Z7485 u16 16),(R u71 Z366 71)⟩,⟨Z1352,(R (R Z4939 u78 78) u90 90),Z1352,Z1352⟩,⟨(R Z2318 u46 46),Z5573,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3384,(R (R Z6936 u16 16) u28 28),Z3384,Z3384⟩⟩,⟨⟨Z590,(R Z4438 u109 109),(R (R Z7595 u28 28) u52 52),Z590⟩,⟨Z1564,(R Z5204 u90 90),Z1564,Z1564⟩,⟨Z2625,(R (R Z5798 u107 107) u112 112),Z2625,Z2625⟩,⟨Z3609,Z7088,Z3609,Z3609⟩⟩,⟨⟨Z859,(R Z4656 u112 112),Z7729,Z859⟩,⟨(R u100 Z1754 100),(R Z5334 u90 90),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u56 Z2830 56),(R Z6395 u52 52),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3805,Z7216,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R Z7251 u28 28),(R u65 Z21 65)⟩,⟨(R u20 Z926 20),Z4706,(R Z7754 u28 28),(R u20 Z926 20)⟩,⟨(R u100 Z1852 100),(R (R Z5372 u90 90) u102 102),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2877,Z6734,Z2877,Z2877⟩⟩,⟨⟨Z268,(R (R Z4096 u78 78) u112 112),(R Z7407 u16 16),Z268⟩,⟨(R u71 Z1158 71),Z4834,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u56 Z2038 56),(R Z5488 u112 112),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R Z3121 u122 122),Z6850,(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z446,(R Z4334 u107 107),Z7518,Z446⟩,⟨Z1385,(R (R Z4970 u78 78) u107 107),Z1385,Z1385⟩,⟨Z2427,(R Z5628 u109 109),Z2427,Z2427⟩,⟨Z3446,(R Z6982 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z4535 u102 102),Z7631,(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1600,Z5245,Z1600,Z1600⟩,⟨Z2656,(R Z5827 u109 109),Z2656,Z2656⟩,⟨Z3651,(R Z7131 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,Z7284,(R u1 Z38 1)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R Z4746 u78 78),(R Z7780 u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨(R u100 Z1868 100),(R (R Z5399 u90 90) u112 112),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R u57 Z2941 57),Z6759,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4203,(R Z7441 u16 16),(R u71 Z318 71)⟩,⟨(R u20 Z1199 20),(R Z4875 u107 107),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R u106 Z2177 106),(R Z5514 u112 112),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3257,(R Z6886 u16 16),Z3257,Z3257⟩⟩,⟨⟨Z517,Z4356,(R Z7550 u52 52),Z517⟩,⟨(R Z1445 u84 84),(R (R Z5024 u78 78) u107 107),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u57 Z2515 57),(R (R Z5726 u102 102) u109 109),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3517,Z7026,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z746 71),(R Z4604 u107 107),Z7675,(R u71 Z746 71)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5288 u109 109),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2735,(R Z5852 u112 112),Z2735,Z2735⟩,⟨Z3732,Z7169,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3999,(R Z7306 u16 16),(R u65 Z70 65)⟩,⟨Z1072,(R (R Z4790 u90 90) u107 107),Z7823,Z1072⟩,⟨Z1927,(R Z5424 u112 112),Z1927,Z1927⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6793,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4258 u90 90),(R Z7463 u16 16),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),Z4894,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2252,(R Z5557 u107 107),Z2252,Z2252⟩,⟨Z3341,(R Z6907 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z573,Z4399,Z7582,Z573⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5050 u78 78),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2581 u52 52),(R Z5746 u102 102),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3572,(R (R Z7072 u16 16) u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u1 Z823 1),(R Z4631 u109 109),Z7711,(R u1 Z823 1)⟩,⟨Z1706,(R (R Z5318 u90 90) u107 107),Z1706,Z1706⟩,⟨(R u62 Z2777 62),Z6087,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3775,(R Z7198 u16 16),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),(R (R Z4059 u78 78) u90 90),(R (R Z7360 u28 28) u52 52),(R u100 Z185 100)⟩,⟨(R (R Z1124 u94 94) u118 118),Z4809,(R Z7852 u52 52),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1993 7),(R Z5460 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3055 121),Z6817,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4290 u90 90),Z7492,(R u71 Z370 71)⟩,⟨(R Z1362 u28 28),(R (R (R Z4945 u78 78) u90 90) u112 112),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2401,Z5583,Z2401,Z2401⟩,⟨Z3390,(R Z6940 u16 16),Z3390,Z3390⟩⟩,⟨⟨Z594,(R Z4443 u112 112),Z7601,Z594⟩,⟨Z1577,(R Z5213 u107 107),Z1577,Z1577⟩,⟨(R Z2634 u52 52),(R Z5805 u107 107),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3614,Z7092,Z3614,Z3614⟩⟩,⟨⟨(R u20 Z875 20),(R Z4666 u112 112),(R Z7735 u28 28),(R u20 Z875 20)⟩,⟨Z1779,(R Z5339 u90 90),Z1779,Z1779⟩,⟨(R u56 Z2834 56),Z6515,(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3824,Z7221,Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3829,(R Z7228 u28 28),(R u1 Z7 1)⟩,⟨Z909,Z4674,(R Z7742 u28 28),Z909⟩,⟨Z1791,(R Z5346 u90 90),Z1791,Z1791⟩,⟨Z2863,Z6677,Z2863,Z2863⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4068 u78 78),Z7383,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R Z4818 u109 109),Z1129,Z1129⟩,⟨(R u71 Z2010 71),(R Z5475 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6833,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4308 u90 90),Z7501,(R u65 Z415 65)⟩,⟨Z1368,(R Z4953 u78 78),Z1368,Z1368⟩,⟨Z2407,(R Z5604 u102 102),Z2407,Z2407⟩,⟨Z3420,(R Z6949 u28 28),Z3420,Z3420⟩⟩,⟨⟨Z606,Z4462,Z7613,Z606⟩,⟨Z1583,Z5220,Z1583,Z1583⟩,⟨Z2642,(R Z5812 u107 107),Z2642,Z2642⟩,⟨Z3619,Z7101,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,(R Z7256 u28 28),(R u65 Z27 65)⟩,⟨(R Z966 u84 84),Z4720,(R Z7760 u28 28),(R Z966 u84 84)⟩,⟨(R u100 Z1857 100),(R (R Z5386 u90 90) u107 107),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),Z6742,(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),(R Z4114 u78 78),(R Z7417 u16 16),(R (R Z295 u78 78) u102 102)⟩,⟨(R u71 Z1169 71),(R Z4853 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),Z5494,(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6866,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4340 u109 109),(R Z7525 u28 28),(R u106 Z470 106)⟩,⟨Z1391,(R Z4987 u78 78),Z1391,Z1391⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z5637 u112 112),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3454,(R Z6995 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z719 7),(R Z4548 u102 102),(R Z7644 u28 28),(R u7 Z719 7)⟩,⟨Z1605,(R Z5263 u102 102),Z1605,Z1605⟩,⟨Z2662,(R Z5834 u109 109),Z2662,Z2662⟩,⟨Z3672,Z7146,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3895,(R Z7293 u16 16),(R u1 Z43 1)⟩,⟨Z1044,(R Z4773 u102 102),Z7786,Z1044⟩,⟨Z1876,(R Z5406 u90 90),Z1876,Z1876⟩,⟨(R u57 Z2946 57),Z6770,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4223 u109 109),(R (R Z7447 u16 16) u28 28),(R u71 Z324 71)⟩,⟨Z1222,(R Z4881 u109 109),Z1222,Z1222⟩,⟨Z2198,(R (R Z5534 u102 102) u109 109),Z2198,Z2198⟩,⟨(R Z3263 u125 125),(R Z6891 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R Z541 u107 107),Z4370,(R Z7559 u52 52),(R Z541 u107 107)⟩,⟨Z1464,(R (R Z5031 u78 78) u109 109),Z1464,Z1464⟩,⟨(R u121 Z2535 121),(R (R Z5732 u102 102) u112 112),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3527,(R Z7038 u16 16),Z3527,Z3527⟩⟩,⟨⟨Z790,(R Z4615 u107 107),(R Z7687 u52 52),Z790⟩,⟨(R u1 Z1666 1),(R Z5294 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2744,Z5864,Z2744,Z2744⟩,⟨Z3739,(R Z7178 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4022 u112 112),Z7314,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R Z4795 u90 90),(R Z7830 u52 52),Z1079⟩,⟨(R Z1945 u46 46),(R Z5434 u107 107),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u57 Z3021 57),Z6802,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4269 u90 90) u102 102),(R Z7471 u16 16),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),(R (R Z4921 u78 78) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 (R u100 Z2282 100) 106),(R Z5562 u109 109),(R u106 (R u100 Z2282 100) 106),(R u106 (R u100 Z2282 100) 106)⟩,⟨Z3359,Z6921,Z3359,Z3359⟩⟩,⟨⟨Z579,Z4416,(R Z7588 u28 28),Z579⟩,⟨Z1556,(R Z5195 u90 90),Z1556,Z1556⟩,⟨Z2602,(R (R Z5790 u107 107) u109 109),Z2602,Z2602⟩,⟨Z3589,(R Z7077 u16 16),Z3589,Z3589⟩⟩,⟨⟨(R u65 Z845 65),(R Z4643 u109 109),Z7718,(R u65 Z845 65)⟩,⟨(R Z1735 u36 36),(R Z5323 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6281,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3784,Z7204,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3833,Z7241,(R u1 Z14 1)⟩,⟨(R (R Z914 u84 84) u90 90),Z4686,(R Z7747 u28 28),(R (R Z914 u84 84) u90 90)⟩,⟨(R u100 Z1845 100),(R (R (R Z5364 u90 90) u102 102) u107 107),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2868,(R Z6716 u16 16),Z2868,Z2868⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4086 u78 78) u107 107),Z7392,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),Z4824,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),(R Z5480 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3105,(R Z6839 u28 28),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z424 65),Z4315,(R Z7510 u52 52),(R u65 Z424 65)⟩,⟨Z1373,(R (R Z4959 u78 78) u112 112),Z1373,Z1373⟩,⟨Z2412,(R Z5619 u107 107),Z2412,Z2412⟩,⟨Z3427,(R Z6957 u52 52),Z3427,Z3427⟩⟩,⟨⟨Z620,(R (R Z4518 u102 102) u107 107),Z7619,Z620⟩,⟨Z1589,Z5231,Z1589,Z1589⟩,⟨Z2646,(R (R Z5818 u109 109) u112 112),Z2646,Z2646⟩,⟨Z3635,(R Z7105 u52 52),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3875,Z7262,(R u65 Z31 65)⟩,⟨(R u20 Z971 20),(R (R Z4735 u78 78) u90 90),(R (R Z7764 u28 28) u52 52),(R u20 Z971 20)⟩,⟨(R u100 Z1861 100),(R (R Z5391 u90 90) u109 109),(R u100 Z1861 100),(R u100 Z1861 100)⟩,⟨(R u57 Z2933 57),Z6748,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4119 u78 78),(R Z7428 u16 16),(R u7 Z305 7)⟩,⟨(R u71 Z1175 71),(R Z4858 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5501,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3231,Z6873,Z3231,Z3231⟩⟩,⟨⟨Z497,Z4346,(R Z7530 u28 28),Z497⟩,⟨Z1427,(R (R Z5006 u78 78) u102 102),Z1427,Z1427⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z5646,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3501,(R (R Z6999 u28 28) u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4594 u107 107) u112 112),Z7654,(R u7 Z725 7)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5277 u107 107) u109 109),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2694,(R Z5841 u112 112),Z2694,Z2694⟩,⟨Z3690,Z7158,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3967,(R (R Z7297 u16 16) u28 28),(R u65 Z63 65)⟩,⟨Z1051,Z4780,Z7793,Z1051⟩,⟨Z1897,(R Z5411 u90 90),Z1897,Z1897⟩,⟨(R u121 Z2956 121),(R Z6781 u16 16),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4232,(R (R (R Z7451 u16 16) u28 28) u52 52),(R u71 Z328 71)⟩,⟨(R Z1232 u120 120),(R Z4885 u112 112),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2206,(R Z5538 u102 102),Z2206,Z2206⟩,⟨Z3323,Z6895,Z3323,Z3323⟩⟩,⟨⟨Z546,(R Z4387 u107 107),Z7567,Z546⟩,⟨(R Z1472 u30 30),(R (R Z5036 u78 78) u112 112),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2544 121),(R (R Z5737 u102 102) u112 112),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3534,Z7047,Z3534,Z3534⟩⟩,⟨⟨(R (R Z807 u78 78) u112 112),(R Z4620 u107 107),(R (R Z7695 u28 28) u52 52),(R (R Z807 u78 78) u112 112)⟩,⟨(R u65 Z1694 65),Z5306,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2764,Z6029,Z2764,Z2764⟩,⟨Z3757,(R Z7189 u16 16),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4032,(R Z7330 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1098 u30 30),Z4800,Z7841,(R Z1098 u30 30)⟩,⟨Z1977,Z5438,Z1977,Z1977⟩,⟨(R u57 Z3031 57),Z6807,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4279 u90 90) u107 107),(R Z7478 u16 16),(R u71 Z363 71)⟩,⟨(R Z1312 u28 28),(R Z4933 u78 78),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2310,(R Z5568 u112 112),Z2310,Z2310⟩,⟨Z3378,(R Z6933 u16 16),Z3378,Z3378⟩⟩,⟨⟨Z586,(R Z4427 u102 102),(R Z7592 u28 28),Z586⟩,⟨Z1560,(R (R Z5201 u90 90) u112 112),Z1560,Z1560⟩,⟨(R (R Z2611 u118 118) u122 122),(R (R Z5795 u107 107) u109 109),(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3595,Z7084,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z853 65),(R Z4648 u109 109),Z7722,(R u65 Z853 65)⟩,⟨(R u106 Z1746 106),(R (R Z5331 u90 90) u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2825,Z6357,Z2825,Z2825⟩,⟨Z3792,Z7211,Z3792,Z3792⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3854,Z7247,(R u1 Z18 1)⟩,⟨(R u20 Z919 20),Z4696,(R Z7751 u28 28),(R u20 Z919 20)⟩,⟨(R u100 Z1849 100),(R (R Z5368 u90 90) u102 102),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2874 u120 120),Z6726,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z263,(R (R Z4092 u78 78) u109 109),(R (R Z7401 u16 16) u28 28),Z263⟩,⟨(R u7 Z1146 7),(R Z4831 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z5484 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3118 u122 122) u128 128),(R Z6845 u28 28),(R (R Z3118 u122 122) u128 128),(R (R Z3118 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4325 u102 102),Z7515,(R u65 Z431 65)⟩,⟨Z1377,(R Z4965 u78 78),Z1377,Z1377⟩,⟨Z2418,(R (R Z5625 u109 109) u112 112),Z2418,Z2418⟩,⟨Z3437,(R Z6972 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4527 u102 102) u112 112),Z7624,(R Z651 u109 109)⟩,⟨Z1594,(R Z5239 u109 109),Z1594,Z1594⟩,⟨Z2651,(R Z5823 u109 109),Z2651,Z2651⟩,⟨Z3645,Z7124,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,Z3879,Z7278,Z35⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z4743 u78 78) u109 109),Z7775,(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u100 Z1865 100),(R (R Z5396 u90 90) u109 109),(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨(R u57 Z2938 57),Z6753,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z315 7),Z4196,(R Z7438 u16 16),(R u7 Z315 7)⟩,⟨(R u20 Z1193 20),(R Z4871 u107 107),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u110 (R u106 Z2169 106) 110),(R Z5510 u102 102),(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3254,Z6882,Z3254,Z3254⟩⟩,⟨⟨Z512,Z4352,Z7547,Z512⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5011 u78 78) u102 102),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2507,(R (R Z5721 u102 102) u107 107),Z2507,Z2507⟩,⟨Z3509,Z7019,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z740 71),(R Z4599 u107 107),Z7672,(R u71 Z740 71)⟩,⟨Z1640,(R (R Z5285 u109 109) u112 112),Z1640,Z1640⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z5846 u112 112),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3725,Z7166,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3990,(R Z7301 u16 16),(R u65 Z67 65)⟩,⟨Z1058,(R Z4785 u90 90),Z7816,Z1058⟩,⟨(R (R Z1922 u102 102) u109 109),(R Z5420 u102 102),(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨(R u121 Z2963 121),(R Z6787 u16 16),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4254 u90 90),(R Z7457 u16 16),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),Z4890,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,(R (R Z5552 u107 107) u112 112),Z2242,Z2242⟩,⟨Z3335,(R Z6899 u52 52),Z3335,Z3335⟩⟩,⟨⟨Z561,(R Z4392 u109 109),Z7577,Z561⟩,⟨Z1490,(R (R Z5041 u78 78) u112 112),Z1490,Z1490⟩,⟨(R u121 Z2551 121),(R Z5742 u102 102),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3568,(R Z7069 u16 16),Z3568,Z3568⟩⟩,⟨⟨Z811,(R Z4627 u109 109),Z7706,Z811⟩,⟨(R u65 Z1701 65),(R Z5313 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6059,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3761,(R Z7195 u16 16),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z4055 u78 78),Z7347,(R u20 Z158 20)⟩,⟨Z1103,(R Z4806 u112 112),Z7847,Z1103⟩,⟨(R u7 Z1987 7),(R (R Z5457 u102 102) u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3045 121),Z6814,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4284 u90 90) u109 109),(R (R Z7486 u16 16) u52 52),(R u71 Z367 71)⟩,⟨Z1355,(R (R (R Z4941 u78 78) u90 90) u102 102),Z1355,Z1355⟩,⟨(R Z2319 u46 46),Z5576,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3385,(R Z6937 u16 16),Z3385,Z3385⟩⟩,⟨⟨Z591,(R Z4439 u109 109),(R Z7596 u28 28),Z591⟩,⟨Z1565,(R Z5206 u90 90),Z1565,Z1565⟩,⟨Z2629,(R (R Z5800 u107 107) u112 112),Z2629,Z2629⟩,⟨Z3610,Z7089,Z3610,Z3610⟩⟩,⟨⟨Z864,(R Z4658 u112 112),Z7731,Z864⟩,⟨(R u106 Z1758 106),(R Z5335 u90 90),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u56 Z2831 56),(R Z6455 u28 28),(R u56 Z2831 56),(R u56 Z2831 56)⟩,⟨Z3806,(R Z7217 u28 28),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R Z7252 u28 28),(R u65 Z22 65)⟩,⟨Z943,Z4708,(R Z7756 u28 28),Z943⟩,⟨(R u100 Z1853 100),(R (R (R Z5382 u90 90) u107 107) u109 109),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u56 Z2881 56),Z6735,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z269,(R Z4100 u78 78),(R Z7408 u16 16),Z269⟩,⟨(R u71 Z1161 71),Z4836,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u56 Z2044 56),(R Z5489 u112 112),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R (R Z3123 u122 122) u128 128),Z6853,(R (R Z3123 u122 122) u128 128),(R (R Z3123 u122 122) u128 128)⟩⟩,⟨⟨Z452,(R Z4335 u107 107),Z7519,Z452⟩,⟨Z1386,(R Z4973 u78 78),Z1386,Z1386⟩,⟨(R (R (R Z2448 u107 107) u109 109) u112 112),(R Z5630 u109 109),(R (R (R Z2448 u107 107) u109 109) u112 112),(R (R (R Z2448 u107 107) u109 109) u112 112)⟩,⟨Z3447,Z6983,Z3447,Z3447⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4539 u102 102),(R Z7632 u52 52),(R (R Z677 u30 30) u46 46)⟩,⟨Z1601,Z5246,Z1601,Z1601⟩,⟨Z2657,(R Z5828 u109 109),Z2657,Z2657⟩,⟨Z3661,(R Z7132 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,Z7287,(R u1 Z39 1)⟩,⟨Z1023,(R Z4749 u78 78),Z7781,Z1023⟩,⟨(R u100 Z1869 100),(R (R Z5401 u90 90) u112 112),(R u100 Z1869 100),(R u100 Z1869 100)⟩,⟨(R u57 Z2942 57),Z6761,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4212 u102 102),(R (R Z7442 u16 16) u52 52),(R u71 Z319 71)⟩,⟨(R u56 (R u20 Z1200 20) 56),(R (R Z4876 u109 109) u112 112),(R u56 (R u20 Z1200 20) 56),(R u56 (R u20 Z1200 20) 56)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z5515,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨(R (R Z3258 u125 125) u128 128),Z6887,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z518,Z4362,Z7552,Z518⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5027 u78 78) u107 107),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u57 Z2516 57),(R (R Z5727 u102 102) u109 109),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3519,(R Z7032 u52 52),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z748 71),(R Z4607 u107 107),(R Z7676 u52 52),(R u71 Z748 71)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5290 u109 109),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2738,Z5853,Z2738,Z2738⟩,⟨Z3733,Z7171,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4014 u107 107),Z7307,(R u65 Z71 65)⟩,⟨Z1073,(R (R Z4791 u90 90) u109 109),Z7824,Z1073⟩,⟨Z1928,Z5425,Z1928,Z1928⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6795,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4259 u90 90),(R Z7465 u16 16),(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),Z4897,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2261,(R Z5558 u107 107),Z2261,Z2261⟩,⟨Z3351,Z6909,Z3351,Z3351⟩⟩,⟨⟨Z574,Z4400,Z7584,Z574⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5053 u78 78),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R Z2582 u52 52),(R Z5748 u102 102),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3574,(R Z7073 u16 16),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z825 1),(R Z4635 u109 109),Z7712,(R u1 Z825 1)⟩,⟨Z1712,(R (R Z5319 u90 90) u109 109),Z1712,Z1712⟩,⟨(R u62 Z2780 62),(R Z6195 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3776,(R Z7199 u16 16),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4060 u78 78) u90 90),Z7364,(R Z188 u84 84)⟩,⟨(R Z1125 u118 118),Z4811,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1995 7),(R Z5462 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3057 121),Z6818,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z387,(R Z4291 u90 90),Z7494,Z387⟩,⟨(R Z1363 u28 28),(R (R Z4946 u78 78) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2402,Z5586,Z2402,Z2402⟩,⟨Z3395,(R Z6941 u16 16),Z3395,Z3395⟩⟩,⟨⟨Z596,Z4446,Z7602,Z596⟩,⟨Z1579,(R Z5214 u109 109),Z1579,Z1579⟩,⟨(R Z2635 u52 52),(R Z5806 u107 107),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3615,Z7096,Z3615,Z3615⟩⟩,⟨⟨(R u20 Z877 20),(R Z4667 u112 112),(R Z7736 u28 28),(R u20 Z877 20)⟩,⟨Z1782,(R (R Z5341 u90 90) u102 102),Z1782,Z1782⟩,⟨Z2836,(R Z6549 u28 28),Z2836,Z2836⟩,⟨Z3825,Z7222,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3830,Z7232,(R u1 Z9 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4676,(R Z7743 u28 28),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1792 100),(R Z5347 u90 90),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2864,Z6689,Z2864,Z2864⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4071 u78 78),Z7384,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z4819 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),(R Z5476 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6835,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4310 u90 90),(R Z7502 u28 28),(R u65 Z418 65)⟩,⟨Z1369,(R (R Z4955 u78 78) u102 102),Z1369,Z1369⟩,⟨Z2408,(R Z5606 u102 102),Z2408,Z2408⟩,⟨Z3422,Z6950,Z3422,Z3422⟩⟩,⟨⟨Z609,Z4464,Z7614,Z609⟩,⟨Z1584,(R Z5224 u102 102),Z1584,Z1584⟩,⟨Z2643,(R Z5813 u107 107),Z2643,Z2643⟩,⟨Z3620,Z7102,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,Z7258,(R u65 Z28 65)⟩,⟨(R Z967 u84 84),Z4730,(R (R Z7761 u28 28) u52 52),(R Z967 u84 84)⟩,⟨(R u100 Z1858 100),(R (R Z5388 u90 90) u107 107),(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R (R u56 Z2902 56) u64 64),Z6743,(R (R u56 Z2902 56) u64 64),(R (R u56 Z2902 56) u64 64)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),(R Z4115 u78 78),(R Z7419 u16 16),(R (R Z297 u78 78) u102 102)⟩,⟨(R u71 Z1171 71),(R Z4854 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,Z5495,Z2083,Z2083⟩,⟨(R u62 Z3181 62),Z6869,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u106 Z481 106),(R Z4342 u112 112),(R Z7527 u28 28),(R u106 Z481 106)⟩,⟨Z1392,(R Z4989 u78 78),Z1392,Z1392⟩,⟨(R (R Z2453 u107 107) u109 109),Z5638,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3455,(R Z6996 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z720 7),(R Z4551 u102 102),(R Z7646 u28 28),(R u7 Z720 7)⟩,⟨Z1606,(R Z5264 u102 102),Z1606,Z1606⟩,⟨Z2663,(R Z5837 u109 109),Z2663,Z2663⟩,⟨Z3675,Z7147,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3911 u90 90),(R Z7294 u16 16),(R u1 Z44 1)⟩,⟨Z1046,(R Z4777 u112 112),Z7787,Z1046⟩,⟨Z1879,(R Z5407 u90 90),Z1879,Z1879⟩,⟨(R u57 Z2947 57),Z6773,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4224 u109 109),(R (R Z7448 u16 16) u28 28),(R u71 Z325 71)⟩,⟨(R Z1229 u84 84),(R Z4882 u109 109),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2200,(R (R Z5535 u102 102) u112 112),Z2200,Z2200⟩,⟨Z3317,Z6892,Z3317,Z3317⟩⟩,⟨⟨(R Z543 u107 107),Z4371,Z7561,(R Z543 u107 107)⟩,⟨(R Z1469 u30 30),(R (R Z5032 u78 78) u109 109),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 Z2538 121),(R (R Z5733 u102 102) u112 112),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3528,Z7039,Z3528,Z3528⟩⟩,⟨⟨Z801,(R Z4616 u107 107),(R Z7688 u28 28),Z801⟩,⟨(R u1 Z1672 1),(R Z5296 u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2757,Z5865,Z2757,Z2757⟩,⟨Z3741,Z7182,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4023 u112 112),(R Z7322 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R Z4797 u90 90),Z7831,Z1082⟩,⟨(R Z1948 u46 46),(R Z5435 u109 109),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 Z3022 57),Z6803,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z360 u16 16),(R (R Z4271 u90 90) u102 102),(R Z7474 u16 16),(R Z360 u16 16)⟩,⟨(R Z1282 u90 90),(R (R Z4926 u78 78) u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u106 (R u100 Z2283 100) 106),(R Z5564 u109 109),(R u106 (R u100 Z2283 100) 106),(R u106 (R u100 Z2283 100) 106)⟩,⟨Z3372,(R Z6922 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z580,Z4418,(R Z7589 u28 28),Z580⟩,⟨Z1557,(R (R Z5197 u90 90) u102 102),Z1557,Z1557⟩,⟨(R (R Z2607 u118 118) u122 122),(R (R Z5791 u107 107) u109 109),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3591,(R Z7078 u16 16),Z3591,Z3591⟩⟩,⟨⟨(R u65 Z847 65),(R Z4644 u109 109),Z7719,(R u65 Z847 65)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5325 u90 90),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u62 Z2789 62),(R Z6305 u16 16),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3786,(R Z7205 u28 28),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3835,Z7242,(R u1 Z15 1)⟩,⟨(R Z915 u90 90),Z4688,(R Z7748 u28 28),(R Z915 u90 90)⟩,⟨(R u100 Z1846 100),(R (R (R Z5365 u90 90) u102 102) u109 109),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2869,(R Z6721 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4087 u78 78) u107 107),(R Z7398 u16 16),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),Z4825,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R (R Z5481 u109 109) u112 112),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3106,(R Z6842 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z427 65),Z4316,(R Z7512 u28 28),(R u65 Z427 65)⟩,⟨Z1374,(R Z4960 u78 78),Z1374,Z1374⟩,⟨Z2413,(R Z5620 u107 107),Z2413,Z2413⟩,⟨Z3428,(R Z6961 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z625,(R (R Z4523 u102 102) u109 109),Z7620,Z625⟩,⟨Z1590,Z5233,Z1590,Z1590⟩,⟨Z2647,(R (R Z5819 u109 109) u112 112),Z2647,Z2647⟩,⟨Z3641,Z7112,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3876,Z7266,(R u65 Z32 65)⟩,⟨(R u20 Z973 20),(R Z4736 u78 78),(R (R Z7766 u28 28) u52 52),(R u20 Z973 20)⟩,⟨(R u100 Z1862 100),(R (R Z5392 u90 90) u109 109),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u57 Z2935 57),(R Z6749 u16 16),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4120 u78 78),(R (R Z7434 u16 16) u28 28),(R u7 Z306 7)⟩,⟨Z1182,(R (R Z4868 u107 107) u109 109),Z1182,Z1182⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5502,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R Z3232 u64 64),Z6875,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z500,Z4347,Z7533,Z500⟩,⟨Z1430,(R (R Z5007 u78 78) u102 102),Z1430,Z1430⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),Z5652,(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,⟨Z3503,(R Z7000 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4595 u107 107) u112 112),Z7661,(R u71 Z733 71)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5279 u107 107),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u100 Z2695 100),(R Z5842 u112 112),(R u100 Z2695 100),(R u100 Z2695 100)⟩,⟨Z3696,Z7160,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3976 u78 78),(R Z7298 u16 16),(R u65 Z64 65)⟩,⟨Z1053,Z4782,(R Z7796 u52 52),Z1053⟩,⟨Z1909,(R Z5413 u90 90),Z1909,Z1909⟩,⟨(R u121 Z2957 121),(R Z6782 u16 16),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4240,(R (R Z7452 u16 16) u28 28),(R u71 Z329 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4887 u112 112),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2207,(R Z5540 u102 102),Z2207,Z2207⟩,⟨Z3326,Z6896,Z3326,Z3326⟩⟩,⟨⟨Z548,(R Z4388 u107 107),(R Z7568 u28 28),Z548⟩,⟨Z1473,(R (R Z5037 u78 78) u112 112),Z1473,Z1473⟩,⟨(R u121 Z2547 121),(R Z5738 u102 102),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3563,Z7050,Z3563,Z3563⟩⟩,⟨⟨(R (R Z808 u78 78) u112 112),(R (R Z4623 u109 109) u112 112),Z7698,(R (R Z808 u78 78) u112 112)⟩,⟨(R u65 Z1695 65),Z5308,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6031,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3758,(R Z7191 u16 16),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4042,(R Z7333 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1100 u30 30),(R Z4802 u102 102),(R Z7842 u52 52),(R Z1100 u30 30)⟩,⟨(R u7 Z1981 7),Z5439,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3032 57),(R Z6808 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4280 u90 90) u107 107),(R Z7479 u16 16),(R u71 Z364 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z4935 u78 78),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2313,(R Z5570 u112 112),Z2313,Z2313⟩,⟨Z3380,(R Z6934 u16 16),Z3380,Z3380⟩⟩,⟨⟨Z587,(R Z4434 u107 107),(R Z7593 u28 28),Z587⟩,⟨Z1562,(R Z5202 u90 90),Z1562,Z1562⟩,⟨(R (R Z2612 u118 118) u122 122),(R (R Z5796 u107 107) u112 112),(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3596,Z7086,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z854 65),(R Z4650 u112 112),Z7723,(R u65 Z854 65)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R (R Z5332 u90 90) u109 109),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u56 Z2826 56),Z6359,(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3801,Z7212,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3858,(R Z7248 u28 28),(R u65 Z19 65)⟩,⟨(R u20 Z921 20),Z4702,(R (R Z7752 u28 28) u52 52),(R u20 Z921 20)⟩,⟨(R u100 Z1850 100),(R (R Z5369 u90 90) u102 102),(R u100 Z1850 100),(R u100 Z1850 100)⟩,⟨(R Z2875 u120 120),Z6731,(R Z2875 u120 120),(R Z2875 u120 120)⟩⟩,⟨⟨Z266,(R (R Z4094 u78 78) u112 112),(R Z7404 u16 16),Z266⟩,⟨(R u7 Z1148 7),Z4832,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,(R Z5486 u109 109),Z2030,Z2030⟩,⟨(R (R Z3119 u122 122) u128 128),(R (R Z6846 u28 28) u52 52),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨Z436,(R Z4327 u102 102),Z7516,Z436⟩,⟨Z1379,(R Z4966 u78 78),Z1379,Z1379⟩,⟨Z2420,(R Z5626 u109 109),Z2420,Z2420⟩,⟨Z3443,Z6976,Z3443,Z3443⟩⟩,⟨⟨Z657,(R Z4530 u102 102),Z7627,Z657⟩,⟨Z1597,(R Z5240 u112 112),Z1597,Z1597⟩,⟨Z2652,(R Z5824 u109 109),Z2652,Z2652⟩,⟨Z3647,(R Z7126 u52 52),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,Z7280,(R u1 Z36 1)⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z4744 u78 78) u112 112),Z7778,(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨(R u100 Z1866 100),(R (R Z5397 u90 90) u112 112),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u57 Z2939 57),(R Z6754 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z316 7),Z4199,(R Z7439 u16 16),(R u7 Z316 7)⟩,⟨(R u56 (R u20 Z1195 20) 56),(R Z4872 u107 107),(R u56 (R u20 Z1195 20) 56),(R u56 (R u20 Z1195 20) 56)⟩,⟨(R u106 Z2171 106),(R Z5512 u107 107),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3255,Z6884,Z3255,Z3255⟩⟩,⟨⟨Z514,Z4354,Z7548,Z514⟩,⟨(R Z1443 u90 90),(R (R (R Z5022 u78 78) u107 107) u112 112),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u57 Z2509 57),(R (R Z5723 u102 102) u107 107),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3512,Z7022,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z742 71),(R Z4600 u107 107),Z7673,(R u71 Z742 71)⟩,⟨Z1649,(R Z5286 u109 109),Z1649,Z1649⟩,⟨Z2719,(R Z5848 u112 112),Z2719,Z2719⟩,⟨Z3727,Z7167,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3992,(R Z7302 u16 16),(R u65 Z68 65)⟩,⟨Z1067,(R Z4786 u90 90),(R Z7817 u52 52),Z1067⟩,⟨(R Z1923 u109 109),(R Z5422 u107 107),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6789 u16 16),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4255 u90 90),(R Z7458 u16 16),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),Z4892,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2248,(R Z5553 u107 107),Z2248,Z2248⟩,⟨Z3337,Z6900,Z3337,Z3337⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4394 u112 112),(R Z7578 u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5042 u78 78),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2556,(R Z5743 u102 102),Z2556,Z2556⟩,⟨Z3569,(R Z7070 u16 16),Z3569,Z3569⟩⟩,⟨⟨(R u1 Z814 1),(R Z4628 u109 109),Z7708,(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z5314 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2771 u125 125),Z6081,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3762,(R Z7196 u16 16),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4056 u78 78),(R Z7356 u28 28),(R Z163 u36 36)⟩,⟨Z1108,Z4807,(R Z7848 u52 52),Z1108⟩,⟨(R u7 Z1990 7),(R Z5458 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3046 121),Z6815,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4286 u90 90) u112 112),Z7490,(R u71 Z368 71)⟩,⟨Z1358,(R (R (R Z4943 u78 78) u90 90) u107 107),Z1358,Z1358⟩,⟨(R Z2320 u46 46),Z5580,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3386,(R Z6938 u16 16),Z3386,Z3386⟩⟩,⟨⟨Z592,(R Z4440 u109 109),Z7598,Z592⟩,⟨Z1566,(R Z5207 u90 90),Z1566,Z1566⟩,⟨Z2632,(R Z5802 u107 107),Z2632,Z2632⟩,⟨Z3611,Z7090,Z3611,Z3611⟩⟩,⟨⟨(R u20 Z868 20),(R Z4659 u112 112),(R Z7732 u52 52),(R u20 Z868 20)⟩,⟨Z1765,(R Z5336 u90 90),Z1765,Z1765⟩,⟨(R u56 Z2832 56),(R Z6493 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3809,Z7218,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3862,(R Z7253 u28 28),(R u65 Z23 65)⟩,⟨Z958,Z4714,(R (R Z7757 u28 28) u52 52),Z958⟩,⟨(R u100 Z1854 100),(R (R (R Z5383 u90 90) u107 107) u112 112),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u56 Z2882 56),Z6737,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z270,(R Z4103 u78 78),(R (R Z7409 u16 16) u52 52),Z270⟩,⟨(R u71 Z1163 71),Z4837,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2045,(R Z5490 u112 112),Z2045,Z2045⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6857,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z457,(R Z4336 u107 107),(R Z7520 u52 52),Z457⟩,⟨Z1388,(R Z4978 u78 78),Z1388,Z1388⟩,⟨(R (R (R Z2449 u107 107) u109 109) u112 112),(R Z5631 u109 109),(R (R (R Z2449 u107 107) u109 109) u112 112),(R (R (R Z2449 u107 107) u109 109) u112 112)⟩,⟨Z3449,Z6986,Z3449,Z3449⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4540 u102 102),Z7637,(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1602,(R (R Z5260 u102 102) u109 109),Z1602,Z1602⟩,⟨Z2658,(R Z5830 u109 109),Z2658,Z2658⟩,⟨Z3663,(R Z7134 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,(R Z7288 u52 52),(R u1 Z40 1)⟩,⟨Z1025,(R Z4750 u78 78),Z7782,Z1025⟩,⟨(R u100 Z1870 100),(R (R Z5402 u90 90) u112 112),(R u100 Z1870 100),(R u100 Z1870 100)⟩,⟨(R u57 Z2943 57),(R Z6762 u52 52),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4218 u107 107),(R Z7443 u16 16),(R u71 Z320 71)⟩,⟨(R u56 (R u20 Z1201 20) 56),(R Z4877 u109 109),(R u56 (R u20 Z1201 20) 56),(R u56 (R u20 Z1201 20) 56)⟩,⟨(R (R u106 Z2186 106) u122 122),Z5516,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R (R Z3259 u125 125) u128 128),Z6888,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z519,Z4364,Z7553,Z519⟩,⟨Z1447,(R (R Z5028 u78 78) u107 107),Z1447,Z1447⟩,⟨(R u57 Z2518 57),(R (R Z5728 u102 102) u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3521,Z7035,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z749 71),(R Z4608 u107 107),Z7677,(R u71 Z749 71)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5291 u109 109),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2740,Z5856,Z2740,Z2740⟩,⟨Z3735,(R Z7173 u16 16),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,(R Z4018 u109 109),Z7308,Z88⟩,⟨Z1075,(R (R Z4792 u90 90) u112 112),Z7826,Z1075⟩,⟨Z1931,Z5426,Z1931,Z1931⟩,⟨Z3018,(R Z6796 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z338 7),(R Z4260 u90 90),(R Z7468 u16 16),(R u7 Z338 7)⟩,⟨(R u121 Z1276 121),Z4899,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z5559 u109 109) u112 112),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨Z3352,Z6911,Z3352,Z3352⟩⟩,⟨⟨Z575,Z4404,Z7585,Z575⟩,⟨(R Z1499 u125 125),(R Z5056 u78 78),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2584 u52 52),(R Z5749 u102 102),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3575,(R Z7074 u16 16),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z827 1),(R Z4636 u109 109),Z7714,(R u1 Z827 1)⟩,⟨Z1718,(R (R Z5320 u90 90) u112 112),Z1718,Z1718⟩,⟨(R u62 Z2781 62),Z6215,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3778,(R (R Z7200 u16 16) u52 52),Z3778,Z3778⟩⟩⟩,⟨⟨⟨Z194,(R Z4063 u78 78),Z7369,Z194⟩,⟨(R (R Z1126 u94 94) u118 118),Z4812,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1996 7),(R Z5463 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),Z6823,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4294 u90 90),Z7495,(R u1 Z389 1)⟩,⟨(R Z1364 u28 28),(R (R Z4947 u78 78) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2403,(R (R Z5599 u102 102) u107 107),Z2403,Z2403⟩,⟨Z3412,(R Z6942 u16 16),Z3412,Z3412⟩⟩,⟨⟨Z597,Z4447,(R Z7603 u52 52),Z597⟩,⟨Z1580,(R Z5215 u112 112),Z1580,Z1580⟩,⟨(R Z2637 u52 52),(R Z5807 u107 107),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3616,(R Z7097 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u20 Z879 20),(R Z4670 u112 112),(R Z7737 u28 28),(R u20 Z879 20)⟩,⟨(R Z1787 u36 36),(R (R Z5343 u90 90) u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2842,(R (R Z6563 u28 28) u52 52),Z2842,Z2842⟩,⟨Z3826,Z7223,Z3826,Z3826⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37514 ok37514)
