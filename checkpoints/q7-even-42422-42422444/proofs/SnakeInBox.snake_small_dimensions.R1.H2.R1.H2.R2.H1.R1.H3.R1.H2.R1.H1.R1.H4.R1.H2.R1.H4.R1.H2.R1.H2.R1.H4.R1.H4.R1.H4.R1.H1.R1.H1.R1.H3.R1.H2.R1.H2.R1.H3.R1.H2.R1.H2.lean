import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s29589 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424565) (lf 57349) (lf 57349)) (node (lf 10625756950164884652048) (lf 105565196386356) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 35738356162593) (lf 1103509463866605616) (lf 35738356162593) (lf 35738356162593)) (lf 69825498701903)) (node (node (lf 1155085) (lf 3359079) (lf 1155085) (lf 1155085)) (node (lf 1035927981531652258) (lf 12885770304) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 126457663258818) (lf 1071957876316946452) (lf 126457663258818) (lf 126457663258818)) (lf 1099005867796758692)) (node (node (lf 14161191059) (lf 900825483422728203) (lf 14161191059) (lf 14161191059)) (node (lf 7449468967) (lf 9150593984532266614870) (lf 7449468967) (lf 7449468967)) (lf 1695823) (lf 679987)) (node (node (lf 87421711769747) (lf 100066027552796) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015642841239) (lf 1103512759717183496) (lf 105015642841239) (lf 105015642841239)) (lf 1540295950055694418) (lf 3318163))) (node (node (node (lf 1335443) (lf 3522881) (lf 1335443) (lf 1335443)) (node (lf 2885984291) (lf 9150611980239078457396) (lf 2885984291) (lf 2885984291)) (node (lf 1597507) (lf 1103512764146368586) (lf 1597507) (lf 1597507)) (lf 1008928926708973726)) (node (node (lf 253969) (lf 3252619) (lf 253969) (lf 253969)) (node (lf 15637717129) (lf 126457259802696) (lf 15637717129) (lf 15637717129)) (node (lf 1712329) (lf 936849888300892192) (lf 1712329) (lf 1712329)) (lf 66527500755045)) (node (node (lf 12147925139) (lf 1026932871938015239) (lf 12147925139) (lf 12147925139)) (node (lf 1369121227842879504) (lf 1026940568922259546) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 16040845519) (lf 2007221)) (node (node (lf 1279039888305635340) (lf 1026906484061798428) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1515703) (lf 1103496267847827476) (lf 1515703) (lf 1515703)) (lf 1761493) (lf 3162383))) (node (node (node (lf 10000343173) (lf 3260753) (lf 10000343173) (lf 10000343173)) (node (lf 11611185315) (lf 119858981978166) (lf 11611185315) (lf 11611185315)) (node (lf 55530505183301) (lf 5903624713299868942348) (lf 55530505183301) (lf 55530505183301)) (lf 15101305041)) (node (node (lf 1695903) (lf 3539327) (lf 1695903) (lf 1695903)) (node (lf 11745452195) (lf 1008918473831350348) (lf 11745452195) (lf 11745452195)) (node (lf 99740291233317385788735498) (lf 999900283486847014) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7449960491)) (node (node (lf 47832447049751) (lf 1008926169741606923) (lf 47832447049751) (lf 47832447049751)) (node (lf 12148170915) (lf 15033417824) (lf 12148170915) (lf 12148170915)) (lf 8265082710607389065360) (lf 16577650871)) (node (node (lf 8117414157133615939724) (lf 105564659515436) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 104466222563498) (lf 134702523744288) (lf 104466222563498) (lf 104466222563498)) (lf 52232909840411) (lf 3244315))) (node (node (node (lf 9740205138888510980100) (lf 3539291) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8412526040113556504708) (lf 8412634137495366893632) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311429) (lf 828753600296828940) (lf 125907840311429) (lf 125907840311429)) (lf 15504007363)) (node (node (lf 11879456909) (lf 864790088797028363) (lf 11879456909) (lf 11879456909)) (node (lf 103915728511117) (lf 123159530176596) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388872717) (lf 909834889216999492) (lf 44535388872717) (lf 44535388872717)) (lf 69826438324303)) (node (node (lf 1319063) (lf 868359) (lf 1319063) (lf 1319063)) (node (lf 9002857884217955877012) (lf 1103458883646619656) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 14698569923) (lf 2007229)) (node (node (lf 12819112095) (lf 123156845821996) (lf 12819112095) (lf 12819112095)) (node (lf 35738356211759) (lf 1103486373450989606) (lf 35738356211759) (lf 35738356211759)) (lf 14832853205) (lf 3162407)))) (node (node (node (node (lf 155659) (lf 3408183) (lf 155659) (lf 155659)) (node (lf 10805829789) (lf 8412634130898297126964) (lf 10805829789) (lf 10805829789)) (node (lf 106115691421873) (lf 134704134553680) (lf 106115691421873) (lf 106115691421873)) (lf 69825364451407)) (node (node (lf 81000834017453136398098442) (lf 3342697) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 15637733541) (lf 918844282260521032) (lf 15637733541) (lf 15637733541)) (node (lf 1646665) (lf 828753600967917590) (lf 1646665) (lf 1646665)) (lf 13208400238713586335782)) (node (node (lf 12013756563) (lf 12885426187) (lf 12013756563) (lf 12013756563)) (node (lf 12819243183) (lf 1026938371241181270) (lf 12819243183) (lf 12819243183)) (lf 6375989323) (lf 2007251)) (node (node (lf 120407060603027) (lf 109961632350236) (lf 120407060603027) (lf 120407060603027)) (node (lf 7010591510958326464662) (lf 134702523580428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1827031) (lf 3383707))) (node (node (node (lf 1089541) (lf 3342661) (lf 1089541) (lf 1089541)) (node (lf 11476967587) (lf 136351522422836) (lf 11476967587) (lf 11476967587)) (node (lf 6644392003) (lf 1103512765488545886) (lf 6644392003) (lf 6644392003)) (lf 1843297)) (node (node (lf 385055) (lf 3449251) (lf 385055) (lf 385055)) (node (lf 15637880969) (lf 13422805064) (lf 15637880969) (lf 15637880969)) (node (lf 1646729) (lf 8560054952304818077732) (lf 1646729) (lf 1646729)) (lf 1621353597059760200)) (node (node (lf 10537312389) (lf 13691347020) (lf 10537312389) (lf 10537312389)) (node (lf 106114751783085) (lf 14630600794) (lf 106114751783085) (lf 106114751783085)) (lf 53331750363153) (lf 8121147479)) (node (node (lf 88521223397517) (lf 1035913684658733084) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526453) (lf 1103473178237517846) (lf 12953526453) (lf 12953526453)) (lf 1761481) (lf 3293455))) (node (node (node (lf 11074117765) (lf 3424597) (lf 11074117765) (lf 11074117765)) (node (lf 125905692565667) (lf 125356540198966) (lf 125905692565667) (lf 125905692565667)) (node (lf 97926681079912863791333380) (lf 6493920523659648335884) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 17248821409)) (node (node (lf 1140957193) (lf 963856087935844363) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131661) (lf 9150611993433217990732) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410416439491) (lf 8560081977201117233194) (lf 120410416439491) (lf 120410416439491)) (lf 61030076604459)) (node (node (lf 84023517546408279781031942) (lf 119855223881739) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12282388627) (lf 1117018059967381604) (lf 12282388627) (lf 12282388627)) (lf 1008921229187940496) (lf 206716307161192)) (node (node (lf 2214846491) (lf 109962706092076) (lf 2214846491) (lf 2214846491)) (node (lf 104465551409306) (lf 1103509462792863776) (lf 104465551409306) (lf 104465551409306)) (lf 1558295504352788506) (lf 3391773))) (node (node (node (lf 1187977) (lf 3318163) (lf 1187977) (lf 1187977)) (node (lf 10847144907794593103878) (lf 954868681233039424) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412634141899923931268) (lf 8560081960708442816524) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 6778806309)) (node (node (lf 14026940553) (lf 954862082686615563) (lf 14026940553) (lf 14026940553)) (node (lf 846773498580123788) (lf 126458065109076) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 121509793849541) (lf 1044946176573243466) (lf 121509793849541) (lf 121509793849541)) (lf 13503584176538450182190)) (node (node (lf 12416458901) (lf 136347495776267) (lf 12416458901) (lf 12416458901)) (node (lf 30239992635415) (lf 1103469878763061256) (lf 30239992635415) (lf 30239992635415)) (lf 46734814781461) (lf 1720444884563640414)) (node (node (lf 14966579355) (lf 11543593004) (lf 14966579355) (lf 14966579355)) (node (lf 69823350956063) (lf 1103509463195516966) (lf 69823350956063) (lf 69823350956063)) (lf 15101305037) (lf 3309863)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244351) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813469) (lf 117659824472116) (lf 15100813469) (lf 15100813469)) (node (lf 141300197744817) (lf 1103489673596534846) (lf 141300197744817) (lf 141300197744817)) (lf 105784551419033653416149022)) (node (node (lf 95118293049477) (lf 3162479) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416508041) (lf 9150539933640156676168) (lf 12416508041) (lf 12416508041)) (node (lf 57729796874249) (lf 828750302701420570) (lf 57729796874249) (lf 57729796874249)) (lf 15638257831)) (node (node (lf 29139004465171) (lf 1008916274136809483) (lf 29139004465171) (lf 29139004465171)) (node (lf 16040452267) (lf 1117010363385987158) (lf 16040452267) (lf 16040452267)) (lf 1712335) (lf 2023603)) (node (node (lf 14698111123) (lf 116558702215196) (lf 14698111123) (lf 14698111123)) (node (lf 9076653869361651826838) (lf 1103509461450686476) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1761431) (lf 3260681))) (node (node (node (lf 4630585349) (lf 3195211) (lf 4630585349) (lf 4630585349)) (node (lf 12013854883) (lf 109963377180726) (lf 12013854883) (lf 12013854883)) (node (lf 15235326147) (lf 7674566185375712411656) (lf 15235326147) (lf 15235326147)) (lf 1585320401457250336)) (node (node (lf 1187979) (lf 3187075) (lf 1187979) (lf 1187979)) (node (lf 1044936279761125512) (lf 9150539935839179931724) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 15638077641) (lf 1044936279626416164) (lf 15638077641) (lf 15638077641)) (lf 15638257893)) (node (node (lf 14295408773) (lf 116556688949255) (lf 14295408773) (lf 14295408773)) (node (lf 106114751766673) (lf 1026943867457142880) (lf 106114751766673) (lf 106114751766673)) (lf 12396644407632502259728) (lf 8523800631)) (node (node (lf 103914386186381) (lf 7527082324569524437036) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581241) (lf 1103496267982045206) (lf 1581241) (lf 1581241)) (lf 16711852233) (lf 3162391))) (node (node (node (lf 13221798021) (lf 3359063) (lf 13221798021) (lf 13221798021)) (node (lf 15369347237) (lf 12214681654) (lf 15369347237) (lf 15369347237)) (node (lf 125907840311491) (lf 7453151215494289850380) (lf 125907840311491) (lf 125907840311491)) (lf 6913040483)) (node (node (lf 2214731785) (lf 10469212171) (lf 2214731785) (lf 2214731785)) (node (lf 26941055082509) (lf 112158642618444) (lf 26941055082509) (lf 26941055082509)) (node (lf 981897982089117834) (lf 8781650071668893925418) (lf 981897982089117834) (lf 981897982089117834)) (lf 876621)) (node (node (lf 14429708439) (lf 123153758814219) (lf 14429708439) (lf 14429708439)) (node (lf 169328347856932) (lf 15435907174) (lf 169328347856932) (lf 169328347856932)) (lf 6107619411) (lf 17249018089)) (node (node (lf 2080595991) (lf 8412670155297269645356) (lf 2080595991) (lf 2080595991)) (node (lf 1548445) (lf 1103486373316771876) (lf 1548445) (lf 1548445)) (lf 122610245066907) (lf 3522845))) (node (node (node (lf 106507) (lf 3440993) (lf 106507) (lf 106507)) (node (lf 12282290339) (lf 119859653066816) (lf 12282290339) (lf 12282290339)) (node (lf 14430052547) (lf 1044936278015803404) (lf 14430052547) (lf 14430052547)) (lf 6778560549)) (node (node (lf 7674638256168252833928) (lf 1026919677798285323) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3288719403) (lf 136353669906516) (lf 3288719403) (lf 3288719403)) (node (lf 114912724033677) (lf 1071984267011932264) (lf 114912724033677) (lf 114912724033677)) (lf 16040902862)) (node (node (lf 1319049) (lf 1032203) (lf 1319049) (lf 1319049)) (node (lf 11437512780695877238806) (lf 1103478674856214536) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1531270608053633044) (lf 17249018049)) (node (node (lf 1318945) (lf 7896026217641687826484) (lf 1318945) (lf 1318945)) (node (lf 12953575607) (lf 1103496269324222506) (lf 12953575607) (lf 12953575607)) (lf 14832738461) (lf 3244331)))) (node (node (node (node (lf 1597573) (lf 3375425) (lf 1597573) (lf 1597573)) (node (lf 15101075617) (lf 1008905279691817012) (lf 15101075617) (lf 15101075617)) (node (lf 9445602264933595545760) (lf 1103503967650562116) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 122610245099727)) (node (node (lf 6346382602072256233604) (lf 3482023) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879620745) (lf 123158724870216) (lf 11879620745) (lf 11879620745)) (node (lf 14027399365) (lf 828753601639006240) (lf 14027399365) (lf 14027399365)) (lf 16040911015)) (node (node (lf 46732801187861) (lf 13422911560) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 8412724223781565628506) (lf 1450033) (lf 1450033)) (lf 14966972619) (lf 1108019663920054450)) (node (node (lf 18143888236557) (lf 8412724189696705167388) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416639157) (lf 1103478675661520916) (lf 12416639157) (lf 12416639157)) (lf 14967038103) (lf 3195149))) (node (node (node (lf 2483200005) (lf 3342667) (lf 2483200005) (lf 2483200005)) (node (lf 8338730055520019054755) (lf 8265105215404137693238) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14161633475) (lf 1044936277747367944) (lf 14161633475) (lf 14161633475)) (lf 17248821471)) (node (node (lf 1302667) (lf 3383707) (lf 1302667) (lf 1302667)) (node (lf 90068884478223274941366282) (lf 9150548943038434689100) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1663051) (lf 855785095410728998) (lf 1663051) (lf 1663051)) (lf 16712016101)) (node (node (lf 117110136348821) (lf 117654858416139) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691421747) (lf 126458870415456) (lf 3691421747) (lf 3691421747)) (lf 123709085556937) (lf 16712130791)) (node (node (lf 103914386137229) (lf 8264961094718503436332) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819259563) (lf 1103509462390210586) (lf 12819259563) (lf 12819259563)) (lf 2040033) (lf 3293463))) (node (node (node (lf 319495) (lf 3359067) (lf 319495) (lf 319495)) (node (lf 99517413499013) (lf 7527172407557188288576) (lf 99517413499013) (lf 99517413499013)) (node (lf 125908377215173) (lf 8781316788803793485836) (lf 125908377215173) (lf 125908377215173)) (lf 7181459491)) (node (node (lf 5436088337) (lf 94567328989228) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292621) (lf 117661971955796) (lf 97318390292621) (lf 97318390292621)) (node (lf 5167996997) (lf 1071957878195994672) (lf 5167996997) (lf 5167996997)) (lf 630829)) (node (node (lf 10805764245) (lf 125352782102535) (lf 10805764245) (lf 10805764245)) (node (lf 99517816152213) (lf 16643981418) (lf 99517816152213) (lf 99517816152213)) (lf 14295916691) (lf 2105589)) (node (node (lf 6375596055) (lf 117659287601196) (lf 6375596055) (lf 6375596055)) (node (lf 12685058221) (lf 1103509463061299236) (lf 12685058221) (lf 12685058221)) (lf 999920078253801626) (lf 3277089))) (node (node (node (lf 1155211) (lf 3391845) (lf 1155211) (lf 1155211)) (node (lf 15503646887) (lf 125357211287616) (lf 15503646887) (lf 15503646887)) (node (lf 15503843523) (lf 828750302298767380) (lf 15503843523) (lf 15503843523)) (lf 1099005867797004484)) (node (node (lf 1812127763) (lf 98964502642699) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 119861129461846) (lf 3154468903) (lf 3154468903)) (lf 936861435992506508) (lf 131407076245678)) (node (node (lf 1269787) (lf 94568469331996) (lf 1269787) (lf 1269787)) (node (lf 135802505339063) (lf 1103492968507588616) (lf 135802505339063) (lf 135802505339063)) (lf 14295802005) (lf 3195139)) (node (node (lf 53328528777233) (lf 7896071253637961613364) (lf 53328528777233) (lf 53328528777233)) (node (lf 12819292335) (lf 1103486374122078256) (lf 12819292335) (lf 12819292335)) (lf 53332690034719) (lf 3244337))))) (node (node (node (node (node (lf 90117) (lf 3506485) (lf 90117) (lf 90117)) (node (lf 87046201075363972919820304) (lf 8265042163909842763828) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 175926223028272) (lf 1103512762401538096) (lf 175926223028272) (lf 175926223028272)) (lf 69825498701855)) (node (node (lf 80999653353768227677749252) (lf 3457383) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879637157) (lf 136352327729216) (lf 11879637157) (lf 11879637157)) (node (lf 126458200129730) (lf 8781505944386189901844) (lf 126458200129730) (lf 126458200129730)) (lf 1892455)) (node (node (lf 10403111059) (lf 954868679756480523) (lf 10403111059) (lf 10403111059)) (node (lf 7449600047) (lf 1026938369899003990) (lf 7449600047) (lf 7449600047)) (lf 5436465227) (lf 1666396739890462770)) (node (node (lf 10671595675) (lf 864776897476165660) (lf 10671595675) (lf 10671595675)) (node (lf 100617327796375) (lf 1103463281961631756) (lf 100617327796375) (lf 100617327796375)) (lf 12618104422856248672278) (lf 3350935))) (node (node (node (lf 1597587) (lf 3547567) (lf 1597587) (lf 1597587)) (node (lf 2886000675) (lf 126455917625396) (lf 2886000675) (lf 2886000675)) (node (lf 5033730115) (lf 1103509466014089296) (lf 5033730115) (lf 5033730115)) (lf 1008928926708908190)) (node (node (lf 385041) (lf 3375481) (lf 385041) (lf 385041)) (node (lf 12416589961) (lf 13422641224) (lf 12416589961) (lf 12416589961)) (node (lf 15638077641) (lf 1071957877122252832) (lf 15638077641) (lf 15638077641)) (lf 57731273498697)) (node (node (lf 14295408787) (lf 1026932871938015243) (lf 14295408787) (lf 14295408787)) (node (lf 11215908654132681342992) (lf 125358956118106) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1712209) (lf 2023543)) (node (node (lf 1279038238836817932) (lf 125354795368476) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 16711622839) (lf 1103509461987557396) (lf 16711622839) (lf 16711622839)) (lf 15101255881) (lf 3211535))) (node (node (node (lf 11074084997) (lf 3342673) (lf 11074084997) (lf 11074084997)) (node (lf 12148056227) (lf 8412724203990356328502) (lf 12148056227) (lf 12148056227)) (node (lf 55531042054213) (lf 6051198665889813790732) (lf 55531042054213) (lf 55531042054213)) (lf 123709890896033)) (node (node (lf 1695919) (lf 900805692213133323) (lf 1695919) (lf 1695919)) (node (lf 783720904639398026) (lf 123158993305676) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 113813212455107) (lf 1044936279760633894) (lf 113813212455107) (lf 113813212455107)) (lf 7181459531)) (node (node (lf 10256632915856606773254) (lf 119853881704459) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12148170899) (lf 1117015861346893920) (lf 12148170899) (lf 12148170899)) (lf 941365585509941392) (lf 1117028512710705334)) (node (node (lf 8117414155484147122316) (lf 864785694911365164) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 104466222563482) (lf 1103489671583268896) (lf 104466222563482) (lf 104466222563482)) (lf 1558297154224275530) (lf 3277083))) (node (node (node (lf 1188989884648439812) (lf 3162463) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 1368103) (lf 918839884214009920) (lf 1368103) (lf 1368103)) (node (lf 125908377182341) (lf 7453232280287582666764) (lf 125908377182341) (lf 125908377182341)) (lf 15504007331)) (node (node (lf 14026940557) (lf 864790093830291508) (lf 14026940557) (lf 14026940557)) (node (lf 103915460010125) (lf 1026937270387376212) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436448781) (lf 936856486981271620) (lf 5436448781) (lf 5436448781)) (lf 69826438324271)) (node (node (lf 1237129) (lf 868363) (lf 1237129) (lf 1237129)) (node (lf 9002857885867424645268) (lf 1103463281693196296) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 14698569875) (lf 1810621)) (node (node (lf 14966595743) (lf 125355869110316) (lf 14966595743) (lf 14966595743)) (node (lf 35738356211743) (lf 1103489671985922086) (lf 35738356211743) (lf 35738356211743)) (lf 14832853197) (lf 3211559)))) (node (node (node (node (lf 286731) (lf 3424567) (lf 286731) (lf 286731)) (node (lf 12953329823) (lf 918833287144243252) (lf 12953329823) (lf 12953329823)) (node (lf 106115691389105) (lf 134705074077790) (lf 106115691389105) (lf 106115691389105)) (lf 69825364451359)) (node (node (lf 95118293082253) (lf 3441003) (lf 95118293082253) (lf 95118293082253)) (node (lf 12416589991) (lf 112163608428616) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874309) (lf 936849887629803542) (lf 57729796874309) (lf 57729796874309)) (lf 15638257891)) (node (node (lf 14161240211) (lf 105561572507659) (lf 14161240211) (lf 14161240211)) (node (lf 16040468655) (lf 126458199326806) (lf 16040468655) (lf 16040468655)) (lf 7449731147) (lf 2007219)) (node (node (lf 14698127515) (lf 7822338307344378200092) (lf 14698127515) (lf 14698127515)) (node (lf 9076653869361651925158) (lf 1103489670241091596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16577716439) (lf 3178761))) (node (node (node (lf 872488965) (lf 3375433) (lf 872488965) (lf 872488965)) (node (lf 12013838499) (lf 12080627764) (lf 12013838499) (lf 12013838499)) (node (lf 1614019) (lf 1103512766159634536) (lf 1614019) (lf 1614019)) (lf 53332689952801)) (node (node (lf 647199) (lf 3473785) (lf 647199) (lf 647199)) (node (lf 828759099600830600) (lf 8265096220299510841420) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027399365) (lf 8560081973902582349860) (lf 14027399365) (lf 14027399365)) (lf 1621361843598311496)) (node (node (lf 12147990677) (lf 963886874261880843) (lf 12147990677) (lf 12147990677)) (node (lf 12953460911) (lf 136354072559706) (lf 12953460911) (lf 12953460911)) (lf 101553310987325458780586000) (lf 8121147447)) (node (node (lf 103914654638235) (lf 10469851164) (lf 103914654638235) (lf 103914654638235)) (node (lf 1515701) (lf 1103478675795738646) (lf 1515701) (lf 1515701)) (lf 2040023) (lf 3326223))) (node (node (node (lf 13221601413) (lf 3473749) (lf 13221601413) (lf 13221601413)) (node (lf 125906229436579) (lf 9150611981338590085174) (lf 125906229436579) (lf 125906229436579)) (node (lf 112713432342723) (lf 828743704692031500) (lf 112713432342723) (lf 112713432342723)) (lf 141302345375905)) (node (node (lf 2214731789) (lf 981870486713761803) (lf 2214731789) (lf 2214731789)) (node (lf 3288703019) (lf 1026932873683042380) (lf 3288703019) (lf 3288703019)) (node (lf 8043708269824413548682) (lf 1044936280029069354) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 58830516477995)) (node (node (lf 12282159251) (lf 15033171975) (lf 12282159251) (lf 12282159251)) (node (lf 1466531) (lf 125352782151780) (lf 1466531) (lf 1466531)) (lf 1728595) (lf 25233924214)) (node (node (lf 2214846487) (lf 8265060173910305767468) (lf 2214846487) (lf 2214846487)) (node (lf 1581245) (lf 1103473179177041956) (lf 1581245) (lf 1581245)) (lf 12765570287405265141786) (lf 3440925))) (node (node (node (lf 13490069641) (lf 3342687) (lf 13490069641) (lf 13490069641)) (node (lf 10847144912192639614982) (lf 116561118134336) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8412670170696942895236) (lf 882806691430170636) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7047258181)) (node (node (lf 11879587985) (lf 963869282075574283) (lf 11879587985) (lf 11879587985)) (node (lf 846771849111306380) (lf 1035944470984310868) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 112713566560397) (lf 999913478834339920) (lf 112713566560397) (lf 112713566560397)) (lf 13503516619794991923246)) (node (node (lf 1319061) (lf 16643981319) (lf 1319061) (lf 1319061)) (node (lf 34638307581975) (lf 1103472077786349576) (lf 34638307581975) (lf 34638307581975)) (lf 186922681647172) (lf 1720444884563640382)) (node (node (lf 12819095703) (lf 1116987273641803820) (lf 12819095703) (lf 12819095703)) (node (lf 11732417495893667069982) (lf 1103512761730449446) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15101304989) (lf 3326247)))) (node (node (node (node (lf 1138821) (lf 3277119) (lf 1138821) (lf 1138821)) (node (lf 106113677893777) (lf 8486484157588052852788) (lf 106113677893777) (lf 106113677893777)) (node (lf 141300197744801) (lf 1103509464806129726) (lf 141300197744801) (lf 141300197744801)) (lf 105785658228184424664121374)) (node (node (lf 112710479093893) (lf 3285391) (lf 112710479093893) (lf 112710479093893)) (node (lf 15637880999) (lf 117661166649416) (lf 15637880999) (lf 15637880999)) (node (lf 1477237857751474244) (lf 8781370839695903424538) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 16040911075)) (node (node (lf 46731190509587) (lf 109958276907015) (lf 46731190509587) (lf 46731190509587)) (node (lf 12819226791) (lf 136353804124246) (lf 12819226791) (lf 12819226791)) (lf 14966989007) (lf 1859795)) (node (node (lf 8043492070650799079562) (lf 117658213859356) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9076653868811560468630) (lf 1103512759985618956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14967038163) (lf 3293449))) (node (node (node (lf 1409392645) (lf 3244363) (lf 1409392645) (lf 1409392645)) (node (lf 15235080355) (lf 8412634131997808754742) (lf 15235080355) (lf 15235080355)) (node (lf 1663171) (lf 828753600028393480) (lf 1663171) (lf 1663171)) (lf 193520556703776)) (node (node (lf 1302673) (lf 3219847) (lf 1302673) (lf 1302673)) (node (lf 1044936280432230536) (lf 8412679180088710447180) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 14027399305) (lf 1071957877390688292) (lf 14027399305) (lf 14027399305)) (lf 16712016103)) (node (node (lf 14295670933) (lf 116556688949259) (lf 14295670933) (lf 14295670933)) (node (lf 12953460881) (lf 125359358771296) (lf 12953460881) (lf 12953460881)) (lf 12396644407632368042000) (lf 7986798679)) (node (node (lf 88521223348365) (lf 8412526040109193527340) (lf 88521223348365) (lf 88521223348365)) (node (lf 16711688377) (lf 1103509462121775126) (lf 16711688377) (lf 16711688377)) (lf 1745097) (lf 3211543))) (node (node (node (lf 7231862348606289805445) (lf 3408215) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148056197) (lf 136351656640566) (lf 12148056197) (lf 12148056197)) (node (lf 125908377182403) (lf 7674512144379207122956) (lf 125908377182403) (lf 125908377182403)) (lf 7181475939)) (node (node (lf 3288473609) (lf 85770362912779) (lf 3288473609) (lf 3288473609)) (node (lf 3288703013) (lf 136353133035596) (lf 3288703013) (lf 3288703013)) (node (lf 1679437) (lf 909828291610361904) (lf 1679437) (lf 1679437)) (lf 876589)) (node (node (lf 14429905047) (lf 15301640199) (lf 14429905047) (lf 14429905047)) (node (lf 169328347856916) (lf 136354877866086) (lf 169328347856916) (lf 169328347856916)) (lf 14430150867) (lf 141303956185273)) (node (node (lf 4228112411) (lf 954857686116761644) (lf 4228112411) (lf 4228112411)) (node (lf 12953559221) (lf 1103489671851704356) (lf 12953559221) (lf 12953559221)) (lf 122610245001371) (lf 3178785))) (node (node (node (lf 221195) (lf 3490145) (lf 221195) (lf 221195)) (node (lf 15503515811) (lf 8412724209487914467392) (lf 15503515811) (lf 15503515811)) (node (lf 15503794371) (lf 1071957875780075532) (lf 15503794371) (lf 15503794371)) (lf 13134550210374361710628)) (node (node (lf 1204243) (lf 12080021511) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 14228111444) (lf 3288719399) (lf 3288719399)) (node (lf 121510062301325) (lf 8191291228506517274698) (lf 121510062301325) (lf 121510062301325)) (lf 16040902830)) (node (node (lf 1515681) (lf 8412490002516081475612) (lf 1515681) (lf 1515681)) (node (lf 105015777091763) (lf 134702523547656) (lf 105015777091763) (lf 105015777091763)) (lf 186922681532436) (lf 17248821441)) (node (node (lf 53328528793629) (lf 8043600170231632674868) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575599) (lf 1103503965905731626) (lf 12953575599) (lf 12953575599)) (lf 1826911) (lf 3309867)))) (node (node (node (node (lf 1204363) (lf 3408193) (lf 1204363) (lf 1204363)) (node (lf 8265006124671624773776) (lf 123157382692916) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 9445602264933595480224) (lf 1103509465208782916) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 122610245099679)) (node (node (lf 7526974222789667537028) (lf 3359091) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 15637815461) (lf 8486529204579442917448) (lf 15637815461) (lf 15637815461)) (node (lf 1646789) (lf 7674593220167616217120) (lf 1646789) (lf 1646789)) (lf 16577781927)) (node (node (lf 10182836931262867980292) (lf 963882476215304203) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 35737416622125) (lf 123159932829786) (lf 35737416622125) (lf 35737416622125)) (lf 16040714443) (lf 2040053)) (node (node (lf 15944730714125) (lf 123155772080156) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953526455) (lf 134702523645972) (lf 12953526455) (lf 12953526455)) (lf 15101255893) (lf 3244301))) (node (node (node (lf 4630683653) (lf 3178833) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 117659958689846) (lf 1351717) (lf 1351717)) (node (lf 15235375299) (lf 1071957875511640072) (lf 15235375299) (lf 15235375299)) (lf 15101321377)) (node (node (lf 1433739) (lf 3408255) (lf 1433739) (lf 1433739)) (node (lf 10994736874783047434250) (lf 8412697194487219961932) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 58829979623499) (lf 882806693175001126) (lf 58829979623499) (lf 58829979623499)) (lf 15638241481)) (node (node (lf 117110136283269) (lf 117657073172566) (lf 117110136283269) (lf 117110136283269)) (node (lf 3557187603) (lf 15033253984) (lf 3557187603) (lf 3557187603)) (lf 114912724066449) (lf 16712130743)) (node (node (lf 6936696433977169445004) (lf 100067101294636) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819259547) (lf 1103472079396962336) (lf 12819259547) (lf 12819259547)) (lf 2040009) (lf 3326231))) (node (node (node (lf 1122313) (lf 3391835) (lf 1122313) (lf 1122313)) (node (lf 125906229502117) (lf 109964048269376) (lf 125906229502117) (lf 125906229502117)) (node (lf 125907571875973) (lf 828747003226963980) (lf 125907571875973) (lf 125907571875973)) (lf 15504023779)) (node (node (lf 5436219409) (lf 11543085067) (lf 5436219409) (lf 5436219409)) (node (lf 95119232770189) (lf 119860995244116) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 936853188446388286) (lf 42336231399437) (lf 42336231399437)) (lf 1639368545190641708)) (node (node (lf 1237141) (lf 15435874311) (lf 1237141) (lf 1237141)) (node (lf 9002857885867424759972) (lf 1032298) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14698602707) (lf 2105565)) (node (node (lf 6375858207) (lf 119858310889516) (lf 6375858207) (lf 6375858207)) (node (lf 12685058205) (lf 1103512761596231716) (lf 12685058205) (lf 12685058205)) (lf 990912328639266970) (lf 3326241))) (node (node (node (lf 1269899) (lf 3457381) (lf 1269899) (lf 1269899)) (node (lf 100617059360931) (lf 9150611986836148224064) (lf 100617059360931) (lf 100617059360931)) (node (lf 15503909059) (lf 828753600833699860) (lf 15503909059) (lf 15503909059)) (lf 1099005867797004452)) (node (node (lf 10134659219) (lf 981884780365135883) (lf 10134659219) (lf 10134659219)) (node (lf 4228243499) (lf 9150566962934502342742) (lf 4228243499) (lf 4228243499)) (lf 990906280989769868) (lf 974931)) (node (node (lf 10404098780955983101962) (lf 6715425576528734748700) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 101717107859607) (lf 1103496267042521096) (lf 101717107859607) (lf 101717107859607)) (lf 121510330671253) (lf 3227907)) (node (node (lf 53330676293661) (lf 8043645206227906461748) (lf 53330676293661) (lf 53330676293661)) (node (lf 12819292319) (lf 1103489672657010736) (lf 12819292319) (lf 12819292319)) (lf 53332690001999) (lf 3309873))))) (node (node (node (node (node (lf 155653) (lf 3522869) (lf 155653) (lf 155653)) (node (lf 10625756967207516225552) (lf 109963242962996) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 175926223028256) (lf 134703329247300) (lf 175926223028256) (lf 175926223028256)) (lf 52232909938767)) (node (node (lf 81000833945388945089052676) (lf 3228009) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416508069) (lf 8043699260418551283784) (lf 12416508069) (lf 12416508069)) (node (lf 126458200178888) (lf 8781343815899115896854) (lf 126458200178888) (lf 126458200178888)) (lf 61029942616103)) (node (node (lf 12013723795) (lf 981890277923356683) (lf 12013723795) (lf 12013723795)) (node (lf 11879702699) (lf 125358687682646) (lf 11879702699) (lf 11879702699)) (lf 6376005711) (lf 2023669)) (node (node (lf 120407194837147) (lf 105563585773596) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015642742935) (lf 1103472078054785036) (lf 105015642742935) (lf 105015642742935)) (lf 1540295949585891350) (lf 3514795))) (node (node (node (lf 1597603) (lf 3195205) (lf 1597603) (lf 1597603)) (node (lf 3422871587) (lf 1035926878798266420) (lf 3422871587) (lf 3422871587)) (node (lf 5570601027) (lf 1103512764549021776) (lf 5570601027) (lf 5570601027)) (lf 1008928926440472734)) (node (node (lf 647185) (lf 3408249) (lf 647185) (lf 647185)) (node (lf 15637881009) (lf 109959619362888) (lf 15637881009) (lf 15637881009)) (node (lf 14027399305) (lf 828753601907441700) (lf 14027399305) (lf 14027399305)) (lf 66527500755017)) (node (node (lf 117108525670547) (lf 1026932874555457612) (lf 117108525670547) (lf 117108525670547)) (node (lf 1369129474381430800) (lf 1026940570264436826) (lf 1369129474381430800) (lf 1369129474381430800)) (lf 53331750412361) (lf 8523817079)) (node (node (lf 1279039888305586188) (lf 9150611967044938924060) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 16711622839) (lf 1103469879702585366) (lf 16711622839) (lf 16711622839)) (lf 16711950551) (lf 3244303))) (node (node (node (lf 13221568645) (lf 3375445) (lf 13221568645) (lf 13221568645)) (node (lf 15369281699) (lf 123157516910646) (lf 15369281699) (lf 15369281699)) (node (lf 55531042086981) (lf 6124985642184786214924) (lf 55531042086981) (lf 55531042086981)) (lf 17248821457)) (node (node (lf 927837191354318986) (lf 918820090991050763) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 1417261) (lf 9150593979034708475980) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 1071957877524906022) (lf 120410416455883) (lf 120410416455883)) (lf 7181459499)) (node (node (lf 10256777031044682629126) (lf 14630469643) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1499315) (lf 126459138850916) (lf 1499315) (lf 1499315)) (lf 1008921229322190992) (lf 2039929)) (node (node (lf 8117414157133615890572) (lf 7527172396562072010796) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 104466222497946) (lf 1103496268653133856) (lf 104466222497946) (lf 104466222497946)) (lf 1558297154224275482) (lf 3326235))) (node (node (node (lf 1188989885118226438) (lf 3211615) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 56628540203047) (lf 112163071557696) (lf 56628540203047) (lf 56628540203047)) (node (lf 8412670172896167502018) (lf 828755799320117260) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1876069)) (node (node (lf 10805715081) (lf 900818886352863243) (lf 10805715081) (lf 10805715081)) (node (lf 846773498580123812) (lf 125358553464916) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 114912724082885) (lf 1044942878038360132) (lf 114912724082885) (lf 114912724082885)) (lf 69826438291535)) (node (node (lf 1515671) (lf 1138794) (lf 1515671) (lf 1515671)) (node (lf 1499191) (lf 1103464381204840456) (lf 1499191) (lf 1499191)) (lf 8043744303020015894674) (lf 140753864720572)) (node (node (lf 10671579287) (lf 9150611975841031946284) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956087) (lf 1103496269055787046) (lf 69823350956087) (lf 69823350956087)) (lf 14832853149) (lf 3227943)))) (node (node (node (node (lf 286739) (lf 3522871) (lf 286739) (lf 286739)) (node (lf 10805813393) (lf 112162266251316) (lf 10805813393) (lf 10805813393)) (node (lf 141300197744825) (lf 134705745166440) (lf 141300197744825) (lf 141300197744825)) (lf 69825364418639)) (node (node (lf 112710479126669) (lf 3457387) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879637129) (lf 9150503904843137646664) (lf 11879637129) (lf 11879637129)) (node (lf 44535120437257) (lf 999900282413105174) (lf 44535120437257) (lf 44535120437257)) (lf 16040927463)) (node (node (lf 7748434236364146507923) (lf 963880277192015879) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11745452199) (lf 1035945570495938646) (lf 11745452199) (lf 11745452199)) (lf 7449862223) (lf 2023651)) (node (node (lf 120407194820755) (lf 918820093004709916) (lf 120407194820755) (lf 120407194820755)) (node (lf 9076653869361651925142) (lf 1103496267310956556) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14967038103) (lf 3211529))) (node (node (node (lf 1409359877) (lf 3457353) (lf 1409359877) (lf 1409359877)) (node (lf 15235063971) (lf 8265006136212335362102) (lf 15235063971) (lf 15235063971)) (node (lf 13624713411) (lf 5460866824533992112136) (lf 13624713411) (lf 13624713411)) (lf 193520556818512)) (node (node (lf 647215) (lf 3506553) (lf 647215) (lf 647215)) (node (lf 1044936280432230564) (lf 8412670172889455689804) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 15638012101) (lf 909828290805055524) (lf 15638012101) (lf 15638012101)) (lf 136904835916005)) (node (node (lf 14295474325) (lf 981901273039798283) (lf 14295474325) (lf 14295474325)) (node (lf 12953460909) (lf 14630764634) (lf 12953460909) (lf 12953460909)) (lf 12396576851988690042896) (lf 8523800679)) (node (node (lf 86322065875085) (lf 136349911810076) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711622837) (lf 134702523662358) (lf 16711622837) (lf 16711622837)) (lf 15101239497) (lf 3195157))) (node (node (node (lf 11074183301) (lf 3490133) (lf 11074183301) (lf 11074183301)) (node (lf 12148121765) (lf 126456051843126) (lf 12148121765) (lf 12148121765)) (node (lf 125907571876035) (lf 7010429357724455305228) (lf 125907571876035) (lf 125907571876035)) (lf 9445746397716005126304)) (node (node (lf 3288473613) (lf 1008892084880637963) (lf 3288473613) (lf 3288473613)) (node (lf 24741897609229) (lf 126457528238156) (lf 24741897609229) (lf 24741897609229)) (node (lf 927853687049044106) (lf 1071957877793341482) (lf 927853687049044106) (lf 927853687049044106)) (lf 13355938164155175485482)) (node (node (lf 14429642899) (lf 15033171979) (lf 14429642899) (lf 14429642899)) (node (lf 1466515) (lf 136354743648356) (lf 1466515) (lf 1466515)) (lf 5839167571) (lf 25233924200)) (node (node (lf 4228128799) (lf 918828889097732140) (lf 4228128799) (lf 4228128799)) (node (lf 1548469) (lf 1103478676735262756) (lf 1548469) (lf 1548469)) (lf 122610379350171) (lf 3473693))) (node (node (node (lf 1646729) (lf 3375457) (lf 1646729) (lf 1646729)) (node (lf 10847144912193109417990) (lf 8265105220901695832128) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8412670172895966150788) (lf 909828289194442764) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7047258149)) (node (node (lf 14027071633) (lf 981883680853491723) (lf 14027071633) (lf 14027071633)) (node (lf 846773498580074636) (lf 14227947604) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121509793849485) (lf 1044949475108126800) (lf 121509793849485) (lf 121509793849485)) (lf 13503584176538449985582)) (node (node (lf 1220745) (lf 16643981323) (lf 1220745) (lf 1220745)) (node (lf 11437512784544503578662) (lf 1103473177297993736) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 186922681647124) (lf 1720444884563509310)) (node (node (lf 14966579351) (lf 136350985551916) (lf 14966579351) (lf 14966579351)) (node (lf 11732696719620923834398) (lf 1103478677137915946) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 14832804045) (lf 3162411)))) (node (node (node (node (lf 1204357) (lf 3309887) (lf 1204357) (lf 1204357)) (node (lf 123705863938193) (lf 119858847760436) (lf 123705863938193) (lf 123705863938193)) (node (lf 7121298999747529801888) (lf 1103492972534120516) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 123710025195735)) (node (node (lf 112711552835717) (lf 3309935) (lf 112711552835717) (lf 112711552835717)) (node (lf 15637733513) (lf 9150548940839411433544) (lf 15637733513) (lf 15637733513)) (node (lf 1477224663142137864) (lf 828753601236353050) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 15504007335)) (node (node (lf 46732801122323) (lf 13422362631) (lf 46732801122323) (lf 46732801122323)) (node (lf 16040452263) (lf 14362329174) (lf 16040452263) (lf 16040452263)) (lf 16040730831) (lf 1859763)) (node (node (lf 1286173) (lf 981870487788011548) (lf 1286173) (lf 1286173)) (node (lf 106115288719541) (lf 1103464382010146836) (lf 106115288719541) (lf 106115288719541)) (lf 14430134423) (lf 3326217))) (node (node (node (lf 2483134469) (lf 3260747) (lf 2483134469) (lf 2483134469)) (node (lf 12013887651) (lf 112162400469046) (lf 12013887651) (lf 12013887651)) (node (lf 1728707) (lf 882806691161735176) (lf 1728707) (lf 1728707)) (lf 15101321437)) (node (node (lf 1433745) (lf 3416479) (lf 1433745) (lf 1433745)) (node (lf 1044936280432214152) (lf 963882477557563468) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 128107132035209) (lf 828755801064947750) (lf 128107132035209) (lf 128107132035209)) (lf 15638257865)) (node (node (lf 99516339626117) (lf 981902372551442443) (lf 99516339626117) (lf 99516339626117)) (node (lf 864788446912544912) (lf 9150612004428334268512) (lf 864788446912544912) (lf 864788446912544912)) (lf 114912858317001) (lf 7986798647)) (node (node (lf 103914654638221) (lf 810742498040643628) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711688377) (lf 134702523695130) (lf 16711688377) (lf 16711688377)) (lf 2040021) (lf 3227927))) (node (node (node (lf 73735) (lf 3424599) (lf 73735) (lf 73735)) (node (lf 15369412773) (lf 12214845494) (lf 15369412773) (lf 15369412773)) (node (lf 117111747322053) (lf 8191020978444014092300) (lf 117111747322053) (lf 117111747322053)) (lf 7181492323)) (node (node (lf 5435957257) (lf 864785695783780396) (lf 5435957257) (lf 5435957257)) (node (lf 3288702989) (lf 13691240524) (lf 3288702989) (lf 3288702989)) (node (lf 44535388921925) (lf 936849889374634032) (lf 44535388921925) (lf 44535388921925)) (lf 827469)) (node (node (lf 118209782145171) (lf 15301640203) (lf 118209782145171) (lf 118209782145171)) (node (lf 1387137825643986964) (lf 15436071014) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 14698586323) (lf 17249018041)) (node (node (lf 6375596059) (lf 116559775957036) (lf 6375596059) (lf 6375596059)) (node (lf 12953559213) (lf 1103496268921569316) (lf 12953559213) (lf 12953559213)) (lf 999920078253867210) (lf 3211553))) (node (node (node (lf 352267) (lf 3514795) (lf 352267) (lf 352267)) (node (lf 12282355879) (lf 8486511185782886891584) (lf 12282355879) (lf 12282355879)) (node (lf 15503843529) (lf 8781325800401094754324) (lf 15503843529) (lf 15503843529)) (lf 128108474425541)) (node (node (lf 1543675923) (lf 12080021515) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 8412697199984778100822) (lf 4228259887) (lf 4228259887)) (node (lf 121509793800333) (lf 8781650092559614853200) (lf 121509793800333) (lf 121509793800333)) (lf 16040706222)) (node (node (lf 1515657) (lf 8486276978811053899804) (lf 1515657) (lf 1515657)) (node (lf 101717107957927) (lf 1103486371437723656) (lf 101717107957927) (lf 101717107957927)) (lf 14295916741) (lf 141303889002688)) (node (node (lf 53330676293663) (lf 8264961099116549947444) (lf 53330676293663) (lf 53330676293663)) (node (lf 12953575583) (lf 1103509463463952426) (lf 12953575583) (lf 12953575583)) (lf 53332690034775) (lf 3178801)))) (node (node (node (node (lf 1335435) (lf 3440961) (lf 1335435) (lf 1335435)) (node (lf 1335331) (lf 1026919678201331764) (lf 1335331) (lf 1335331)) (node (lf 9445602264933327044768) (lf 1103503968053215306) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 1008928926708973774)) (node (node (lf 7527046280383705464964) (lf 3391859) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12416491657) (lf 125357748158536) (lf 12416491657) (lf 12416491657)) (node (lf 15638012101) (lf 828759099197227040) (lf 15638012101) (lf 15638012101)) (lf 9076870068535266394278)) (node (node (lf 10182981046450943836164) (lf 981896874993221643) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 35737416605713) (lf 9150593986731289870426) (lf 35737416605713) (lf 35737416605713)) (lf 1827023) (lf 2007269)) (node (node (lf 18143888187405) (lf 9150593952646429409308) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526455) (lf 1103486372243030036) (lf 12953526455) (lf 12953526455)) (lf 14430150857) (lf 3260685))) (node (node (node (lf 4630814725) (lf 3211601) (lf 4630814725) (lf 4630814725)) (node (lf 55528894341157) (lf 9150548930943806783542) (lf 55528894341157) (lf 55528894341157)) (node (lf 1613893) (lf 5534689831825006821388) (lf 1613893) (lf 1613893)) (lf 123710025113761)) (node (node (lf 1695883) (lf 3441023) (lf 1695883) (lf 1695883)) (node (lf 11745468587) (lf 119860458373196) (lf 11745468587) (lf 11745468587)) (node (lf 99739700883462732043010058) (lf 909828290939273254) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1117020816129425608)) (node (node (lf 7822230220957683957892) (lf 14362001419) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282405043) (lf 1117015860944126048) (lf 12282405043) (lf 12282405043)) (lf 123709085556881) (lf 16577781975)) (node (node (lf 8117288054694580748428) (lf 7527136367765052981292) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819194011) (lf 1103473178908606496) (lf 12819194011) (lf 12819194011)) (lf 1117015867253227720) (lf 3162395))) (node (node (node (lf 1188959098322862084) (lf 3440987) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 125905692565637) (lf 900825487046672448) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377247941) (lf 828750301761896460) (lf 125908377247941) (lf 125908377247941)) (lf 15369789635)) (node (node (lf 9731940489) (lf 11543863340) (lf 9731940489) (lf 9731940489)) (node (lf 103915460059277) (lf 8412724220483030745172) (lf 103915460059277) (lf 103915460059277)) (node (lf 5167996941) (lf 999903583229689918) (lf 5167996941) (lf 5167996941)) (lf 1957999)) (node (node (lf 10805764233) (lf 15435874315) (lf 10805764233) (lf 10805764233)) (node (lf 9002857885867424759956) (lf 136347898544234) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 14430134467) (lf 2105533)) (node (node (lf 10805829787) (lf 8412724198492798189612) (lf 10805829787) (lf 10805829787)) (node (lf 12684992669) (lf 1103478676869480486) (lf 12684992669) (lf 12684992669)) (lf 999919527894007962) (lf 3227941))) (node (node (node (lf 1400971) (lf 3506533) (lf 1400971) (lf 1400971)) (node (lf 127005875298467) (lf 1026926276613275712) (lf 127005875298467) (lf 127005875298467)) (node (lf 15503909071) (lf 8191120062033862934548) (lf 15503909071) (lf 15503909071)) (lf 9003056068993060733092)) (node (node (lf 10403094675) (lf 1008906378532012043) (lf 10403094675) (lf 10403094675)) (node (lf 7449468971) (lf 8412724221582542372950) (lf 7449468971) (lf 7449468971)) (lf 990904631520952460) (lf 974899)) (node (node (lf 85232590831888008332066826) (lf 8486313007608072929308) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 135802102669479) (lf 1103503963624030216) (lf 135802102669479) (lf 135802102669479)) (lf 9003002017000365523092) (lf 3260675)) (node (node (lf 53330676293649) (lf 8265006135112823734324) (lf 53330676293649) (lf 53330676293649)) (node (lf 864796144030826654) (lf 1103496269726875696) (lf 864796144030826654) (lf 864796144030826654)) (lf 69825498701911) (lf 3375413))))) (node (node (node (node (node (lf 286725) (lf 3359031) (lf 286725) (lf 286725)) (node (lf 10625756967207516209168) (lf 900818889976905780) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 175926222913568) (lf 134703731900490) (lf 175926222913568) (lf 175926222913568)) (lf 69825364451415)) (node (node (lf 81000834017446539126980612) (lf 3309929) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11208532105) (lf 8265060189303468556360) (lf 11208532105) (lf 11208532105)) (node (lf 126458200178882) (lf 8781370837496880168982) (lf 126458200178882) (lf 126458200178882)) (lf 13208400242012188368994)) (node (node (lf 14161207443) (lf 1008911876090232843) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 9150611998930776129622) (lf 11879702695) (lf 11879702695)) (lf 7449747535) (lf 2007267)) (node (node (lf 10537361555) (lf 7527172387765978988572) (lf 10537361555) (lf 10537361555)) (node (lf 135801968320663) (lf 1103473177566429196) (lf 135801968320663) (lf 135801968320663)) (lf 1761491) (lf 3547567))) (node (node (node (lf 873787397950750852) (lf 3227973) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11208532131) (lf 12080463924) (lf 11208532131) (lf 11208532131)) (node (lf 6644342851) (lf 1103509466953613406) (lf 6644342851) (lf 6644342851)) (lf 1004422578034032798)) (node (node (lf 385031) (lf 3424633) (lf 385031) (lf 385031)) (node (lf 15637815433) (lf 136352864600136) (lf 15637815433) (lf 15637815433)) (node (lf 1908937) (lf 828755800930730020) (lf 1908937) (lf 1908937)) (lf 66527500738633)) (node (node (lf 117110136283283) (lf 13690830859) (lf 117110136283283) (lf 117110136283283)) (node (lf 11879702701) (lf 126458467762266) (lf 11879702701) (lf 11879702701)) (lf 53331750395977) (lf 8121147495)) (node (node (lf 88521223397525) (lf 126454307012636) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953526453) (lf 1103472078725873686) (lf 12953526453) (lf 12953526453)) (lf 1843415) (lf 3260687))) (node (node (node (lf 10000375941) (lf 3391829) (lf 10000375941) (lf 10000375941)) (node (lf 99517413499043) (lf 1026920777712959542) (lf 99517413499043) (lf 99517413499043)) (node (lf 97926090784102505085681668) (lf 6272559594774731063308) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 15101206689)) (node (node (lf 1187857) (lf 954848888546885643) (lf 1187857) (lf 1187857)) (node (lf 26941055131685) (lf 125358016593996) (lf 26941055131685) (lf 26941055131685)) (node (lf 120410282221763) (lf 828759099868315690) (lf 120410282221763) (lf 120410282221763)) (lf 61030076801099)) (node (node (lf 10256777044239291965446) (lf 14630871130) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12282388643) (lf 15301689444) (lf 12282388643) (lf 12282388643)) (lf 1008921229322158224) (lf 206716307161192)) (node (node (lf 1302559) (lf 900814490588217388) (lf 1302559) (lf 1302559)) (node (lf 103366039781530) (lf 1103503965234642976) (lf 103366039781530) (lf 103366039781530)) (lf 1558297154224209946) (lf 3375389))) (node (node (node (lf 1122437) (lf 3277151) (lf 1122437) (lf 1122437)) (node (lf 10846928735012479320070) (lf 8265096213702441074752) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 7822338331541218279556) (lf 8560054939110678544396) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 7047258211)) (node (node (lf 11879456905) (lf 918833285130780683) (lf 11879456905) (lf 11879456905)) (node (lf 792728653582860428) (lf 9150611997831264501844) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082829) (lf 936859785516154954) (lf 114912724082829) (lf 114912724082829)) (lf 69826438291503)) (node (node (lf 10805747849) (lf 136347495776263) (lf 10805747849) (lf 10805747849)) (node (lf 34638307680279) (lf 1103466580228128776) (lf 34638307680279) (lf 34638307680279)) (lf 1744981) (lf 69826438225983)) (node (node (lf 12819095707) (lf 126455380754476) (lf 12819095707) (lf 12819095707)) (node (lf 69823350956079) (lf 1103503965637296166) (lf 69823350956079) (lf 69823350956079)) (lf 15101305045) (lf 3260711)))) (node (node (node (node (lf 548883) (lf 3162431) (lf 548883) (lf 548883)) (node (lf 12953329821) (lf 116560312827956) (lf 12953329821) (lf 12953329821)) (node (lf 106115691323553) (lf 134706147819630) (lf 106115691323553) (lf 106115691323553)) (lf 69825364418591)) (node (node (lf 112711552868493) (lf 3178861) (lf 112711552868493) (lf 112711552868493)) (node (lf 15637815463) (lf 116561655005256) (lf 15637815463) (lf 15637815463)) (node (lf 57729259970569) (lf 1071957876451164182) (lf 57729259970569) (lf 57729259970569)) (lf 16577798375)) (node (node (lf 1220629) (lf 981894675969933323) (lf 1220629) (lf 1220629)) (node (lf 12819226795) (lf 14362165334) (lf 12819226795) (lf 12819226795)) (lf 14027448523) (lf 2023635)) (node (node (lf 14698143899) (lf 112160655638556) (lf 14698143899) (lf 14698143899)) (node (lf 9076626847213796245654) (lf 1103503963892465676) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 2023639) (lf 3227913))) (node (node (node (lf 2483101701) (lf 3162443) (lf 2483101701) (lf 2483101701)) (node (lf 11476983971) (lf 105565330604086) (lf 11476983971) (lf 11476983971)) (node (lf 14161584323) (lf 8559955857719852957704) (lf 14161584323) (lf 14161584323)) (lf 193520556818464)) (node (node (lf 81605370723245044590002182) (lf 3539321) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1044931881714614408) (lf 116561923440716) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 13490495625) (lf 936849888569327652) (lf 13490495625) (lf 13490495625)) (lf 128108608659657)) (node (node (lf 12147925125) (lf 14227767307) (lf 12147925125) (lf 12147925125)) (node (lf 11879686289) (lf 1117012562812010586) (lf 11879686289) (lf 11879686289)) (lf 12396644407632502292496) (lf 8523800663)) (node (node (lf 103914386186389) (lf 10470015004) (lf 103914386186389) (lf 103914386186389)) (node (lf 16711622837) (lf 1103489670912180246) (lf 16711622837) (lf 16711622837)) (lf 1843413) (lf 3227925))) (node (node (node (lf 13221666949) (lf 3539285) (lf 13221666949) (lf 13221666949)) (node (lf 11611185285) (lf 1035927978309894198) (lf 11611185285) (lf 11611185285)) (node (lf 117111747289283) (lf 7231790286609372577804) (lf 117111747289283) (lf 117111747289283)) (lf 1859683)) (node (node (lf 5435957261) (lf 1026906483658555403) (lf 5435957261) (lf 5435957261)) (node (lf 3020251173) (lf 13691076684) (lf 3020251173) (lf 3020251173)) (node (lf 981897982156300426) (lf 8191291210914331230250) (lf 981897982156300426) (lf 981897982156300426)) (lf 876645)) (node (node (lf 12282224791) (lf 1117015860944044043) (lf 12282224791) (lf 12282224791)) (node (lf 1482805) (lf 15301853284) (lf 1482805) (lf 1482805)) (lf 6107603027) (lf 16712130793)) (node (node (lf 6375612447) (lf 112161729380396) (lf 6375612447) (lf 6375612447)) (node (lf 1548461) (lf 134702523777060) (lf 1548461) (lf 1548461)) (lf 122610245066955) (lf 3490077))) (node (node (node (lf 1138699) (lf 3408225) (lf 1138699) (lf 1138699)) (node (lf 88859811120685952352403462) (lf 117660629778496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172896167501956) (lf 936849886958714892) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 57731139018789)) (node (node (lf 14027202705) (lf 1026919677798285319) (lf 14027202705) (lf 14027202705)) (node (lf 1433647) (lf 1117009263874359380) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 1071971072872398928) (lf 121510062301381) (lf 121510062301381)) (lf 13503584176538181550126)) (node (node (lf 1515669) (lf 16644137080) (lf 1515669) (lf 1515669)) (node (lf 11437512784544503578646) (lf 1103475376321282056) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 1531270608053633044) (lf 17249018081)) (node (node (lf 14966841503) (lf 11543756844) (lf 14966841503) (lf 14966841503)) (node (lf 11732696719070564040734) (lf 134702523826218) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 14832803997) (lf 3195179)))) (node (node (node (node (lf 1335429) (lf 3350935) (lf 1335429) (lf 1335429)) (node (lf 123708011454621) (lf 981883683269722164) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933595545776) (lf 1103496271069052996) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 123710025195727)) (node (node (lf 112711552966797) (lf 3342703) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416589989) (lf 119860189937736) (lf 12416589989) (lf 12416589989)) (node (lf 1477237857281671176) (lf 936849887898239002) (lf 1477237857281671176) (lf 1477237857281671176)) (lf 16577847527)) (node (node (lf 29139004465157) (lf 13422362635) (lf 29139004465157) (lf 29139004465157)) (node (lf 16040583343) (lf 1117010363788755030) (lf 16040583343) (lf 16040583343)) (lf 1695947) (lf 1728691)) (node (node (lf 18143888236565) (lf 119857237147676) (lf 18143888236565) (lf 18143888236565)) (node (lf 12416639157) (lf 1103473178103300116) (lf 12416639157) (lf 12416639157)) (lf 16577716439) (lf 3178765))) (node (node (node (lf 4630618117) (lf 3293515) (lf 4630618117) (lf 4630618117)) (node (lf 15235113123) (lf 116560447045686) (lf 15235113123) (lf 15235113123)) (node (lf 1859779) (lf 936849886690279432) (lf 1859779) (lf 1859779)) (lf 15101321425)) (node (node (lf 1695889) (lf 3359103) (lf 1695889) (lf 1695889)) (node (lf 10994466657705893576714) (lf 117661435084876) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 15638012041) (lf 828759099599880230) (lf 15638012041) (lf 15638012041)) (lf 136904835899593)) (node (node (lf 117108525670533) (lf 1008923970718318603) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466419) (lf 1026943868799320160) (lf 1466419) (lf 1466419)) (lf 123709085573325) (lf 7986667575)) (node (node (lf 121506840682637) (lf 98967589650476) (lf 121506840682637) (lf 121506840682637)) (node (lf 2039993) (lf 1103503964831989786) (lf 2039993) (lf 2039993)) (lf 1843401) (lf 3277079))) (node (node (node (lf 188423) (lf 3490135) (lf 188423) (lf 188423)) (node (lf 15369281669) (lf 1116992771602710582) (lf 15369281669) (lf 15369281669)) (node (lf 125907840344261) (lf 8559955859918876213260) (lf 125907840344261) (lf 125907840344261)) (lf 7181459523)) (node (node (lf 3288604689) (lf 94565113888775) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292645) (lf 1117004866230616140) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 999900284157935664) (lf 44535388921869) (lf 44535388921869)) (lf 827437)) (node (node (lf 963870386419851410) (lf 15301959780) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 169328347742228) (lf 1117019159881777254) (lf 169328347742228) (lf 169328347742228)) (lf 14295916739) (lf 9445854497302812360888)) (node (node (lf 4228112407) (lf 9150539918246993887276) (lf 4228112407) (lf 4228112407)) (node (lf 12953559197) (lf 1103503965503078436) (lf 12953559197) (lf 12953559197)) (lf 999920078253867162) (lf 3244321))) (node (node (node (lf 614411) (lf 3539297) (lf 614411) (lf 614411)) (node (lf 15503581351) (lf 123158187999296) (lf 15503581351) (lf 15503581351)) (node (lf 15503909065) (lf 828747003763834900) (lf 15503909065) (lf 15503909065)) (lf 128108474179749)) (node (node (lf 1812111379) (lf 12080734260) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 981902373625217110) (lf 7449485359) (lf 7449485359)) (lf 990906280989769924) (lf 131407076245678)) (node (node (lf 828750302433935496) (lf 774704904928591900) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015777091751) (lf 1103489669972656136) (lf 105015777091751) (lf 105015777091751)) (lf 14295916693) (lf 3187075)) (node (node (lf 35736342732817) (lf 100067638165556) (lf 35736342732817) (lf 35736342732817)) (node (lf 106115691372703) (lf 134702523875376) (lf 106115691372703) (lf 106115691372703)) (lf 69825498701915) (lf 3211569)))) (node (node (node (node (lf 1597579) (lf 3506497) (lf 1597579) (lf 1597579)) (node (lf 2617548835) (lf 125356405981236) (lf 2617548835) (lf 2617548835)) (node (lf 9445602263833815416992) (lf 1103509465611436106) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 8265145767599913156766)) (node (node (lf 7527046286980775231620) (lf 3506547) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 15637880997) (lf 9150611991234194735176) (lf 15637880997) (lf 15637880997)) (node (lf 13490495625) (lf 882806692772347936) (lf 13490495625) (lf 13490495625)) (lf 1908841)) (node (node (lf 10537312403) (lf 1008918473160097803) (lf 10537312403) (lf 10537312403)) (node (lf 11215908654132681342992) (lf 8486529214475047567450) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1958095) (lf 2007253)) (node (node (lf 1279039888305635348) (lf 8486529180390187106332) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 136902151184567) (lf 1103489670777962516) (lf 136902151184567) (lf 136902151184567)) (lf 16711868629) (lf 3326221))) (node (node (node (lf 9463472261) (lf 3244369) (lf 9463472261) (lf 9463472261)) (node (lf 10773348923200854310916) (lf 963870384271835190) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 46734412161093) (lf 5682263784414951669772) (lf 46734412161093) (lf 46734412161093)) (lf 141302345490593)) (node (node (lf 1433759) (lf 3506559) (lf 1433759) (lf 1433759)) (node (lf 11611234467) (lf 8412724216084984234060) (lf 11611234467) (lf 11611234467)) (node (lf 99740291179273090748661770) (lf 936849888703545382) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7449960523)) (node (node (lf 1237015) (lf 117656200593419) (lf 1237015) (lf 1237015)) (node (lf 1482931) (lf 136354475212896) (lf 1482931) (lf 1482931)) (lf 1008921229322191048) (lf 16577781943)) (node (node (lf 8117414157133615939732) (lf 864785693569187884) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12013887643) (lf 1103478676466827296) (lf 12013887643) (lf 12013887643)) (lf 1794139) (lf 3195163))) (node (node (node (lf 9740205138888510980100) (lf 3490139) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 125906229436549) (lf 7822338327135587500096) (lf 125906229436549) (lf 125906229436549)) (node (lf 117111747289221) (lf 8560027917512914272268) (lf 117111747289221) (lf 117111747289221)) (lf 15369789603)) (node (node (lf 10805715085) (lf 94566456066055) (lf 10805715085) (lf 10805715085)) (node (lf 97318390243469) (lf 1008922871877861460) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436448837) (lf 1071961177267748926) (lf 5436448837) (lf 5436448837)) (lf 69826438324327)) (node (node (lf 12416458903) (lf 15436177510) (lf 12416458903) (lf 12416458903)) (node (lf 9002839869819446395028) (lf 16644030584) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 14430134419) (lf 2007261)) (node (node (lf 10805829783) (lf 1008900881645305900) (lf 10805829783) (lf 10805829783)) (node (lf 1564735) (lf 134702523793446) (lf 1564735) (lf 1564735)) (lf 15101305051) (lf 3309861))) (node (node (node (lf 1663115) (lf 3539301) (lf 1663115) (lf 1663115)) (node (lf 127005875364007) (lf 1035933475868033088) (lf 127005875364007) (lf 127005875364007)) (node (lf 117661570236610) (lf 936849887495585812) (lf 117661570236610) (lf 117661570236610)) (lf 1099004218327990436)) (node (node (lf 12013707411) (lf 12214255627) (lf 12013707411) (lf 12013707411)) (node (lf 4228243495) (lf 123159664394326) (lf 4228243495) (lf 4228243495)) (lf 990906280989720716) (lf 811059)) (node (node (lf 10404368998033136959498) (lf 98966515908636) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105015642841255) (lf 1103509461182251016) (lf 105015642841255) (lf 105015642841255)) (lf 1761367) (lf 3293443)) (node (node (lf 10625612834976808796176) (lf 8486367063997741006900) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1581121) (lf 1103503966308384816) (lf 1581121) (lf 1581121)) (lf 53332690001951) (lf 3391797))))))
set_option maxRecDepth 524288 in
private def p29589 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d5a681c07b1a05064e03d81929a7b1c8469e4d39886634e202ece1100b939ce03980f7032e05ea0dec7750ec906ee0de8763037539c617a80d708020c7a737c6230c4a156c2ed4e6d81da150a40ac869102910763ad8763082d105620e875d082920e640b88388f7b22c43de4e6b81ea050a734c1df01891e9e0a5810c8df30c4437c426980b209a2057c7a7015d399e0778db69ccb03bc7274e639bba021a730c32b0189397e20081fe9cbb0cbc0624e5b894638f272cc51f0189395e0028e5580aa01723d4c0af0f5221a444a87670ddd394e3c580649b9f373c0574e5181de1e82418c8b310611e8603e83050189133e03f84ce80c3015405787a111621e2c03080071b65393e28980c49ba302bc6e8814489a301fc2684e4d860e0312725c48d0a5539261b587e89c8f01fc28780ef0189391601580869c8720ec2964e41862e1bd271fc3110de938ce06080b31c6538f632385468f571eac0574e3b80aa0512260c6c90981349e3158d269c731e3c41f4e378f4202ba6d9cdb304d138d606080bf0de9227645a889d0e0538ce3238e318942151a717c4a108fd388e02a8e229c5b1e3c3fc4e2b893611fa714c42b08fd389e068806580aa0192712c16f037d388e017805c9c43034417987e89c3f1a0c37c4e1d80aa372a6f7c0551bdd386e20083249c331a6437c4dbf8c5614c23f4c0551bb621a43f48267001a001c6df4ddb80aa1e4c3dc8dda9b9f373c13648139126204a70bc7b50f81370e00880af1b861de23f9c8690fe5209e45088269c2b0c2c37a4ddd9bba02ba3d1c7a3015d349e05785311a4e1e82709ce05080d38466f481fe9c1f0154064808300be38363c7879a9c1715442fa85c49c1317d459b42b780ea0ada703c843102e1e7a6f2c07901c20b7c6f24e05914e20723c1c783108536c60578db100bd1e163c2884c9c0715243174e018e4a1d226ffc8bb10b722d442d4dfd8946150a453c8a9114d37ee3d480ae9bf3215c43a88be908f22d44234df781ae1dda6fac3a1071537ce6ce83509be31cbc2fe876c9bdf123c01880609bdb201441188af0e9536be06f8dae916f22e445b8da09bd71454062497d81ba25f23f6c8b10fd91f9645087e49bd31f5c3c7c8a10f1d379e02b80af1ba205223fbcd9d0e911fbe3f787f70641367e6cf87488f3322cc3cc4de5809202623fac07500b2088c3fa82b90fc6378e45987ee9b9f373c3f24de180b21fd26efc1c9033202bc0428ddd8f4222c43cb499f819a0b44190497d80f200fc04c497592ea25f411e899e8f0702bc3c187aa8f4b1e9405747f5844609a23bbc0af0f421ddc3fa83209bb7017400281429bb31e643fbc8b30fed375e03f8dd58a1e03126e9cdd1015d1fee3fd80ae8f6b22843da4dd18f6a373e45087a48ff71e9c6a181428f031e043fd4daf80f206cc6d747b191621ec26e6c057005e03446e5c05d1b9302bc6d8cdb10f1536ee1ff83248f87224c3e147e19b761f826e3c1d10285371645887e08f7f22cc3df4dc391661e8a6e0c7d304011ede3db88930fcd36fe0a1805d1b7b1ec46ddc8b10f1536e63ea87ad91661eb26dbc511018936d63c087e89b671fa405787810f5136c645887a09b5f011c04c4dad9a121d1a686c2551a9920363928d0c8f0f1e1c4064233846208cc38c4d6787ae17c46b34dab8ada36a6426874b0f0b1e144564da78e4a36843c4c789116d36960a9838e9b47023427f4da18e4a1db26cfc3531b3b22943ffc8b50ffd366e452874a9b2b1c846ca47898f12228c3a54d998a9a15b26cbc7330b01365619e835c9b27043c1a94d918e020d4a6c7c7250e95363611680269b1707ec3174d898c5e15344388d87909215b26c2c54f0b89360e398876c9b030f440958d7c9aff10141b78819100f22e44034d7d8e360cfc1d7835c9af707ec2024d79916e22e43fe4d7786720d4a6bac7cb109322a4424485990b222e43e34d738216042438c4d71908a35be45c88589adb16044228851917221426b5c3c3078a0d2c1614801915220026b4c5f1011a08540e04d67842602340e04d6587ae1d926b1c30d058535862f6845d09ed357e3a38d5d8c5a152645388a910e114fe29f80b70a9119e638e86789ab71cc41f2836c9ab315342b54d57845608a41e34d5587860f1c03e8229061e0b0a6a8c51d1aa1354e219864a9aa316246994d4f80fe145c21984d09a9b1c841d383d306b5352e19087e111621fd26a4c3cf078d351e28e81ed0b32187a407c8b1101d3516240873d08fd350e44987b69a83120469fc68b0d1e1c6269ec3cd067e0d6a69dc0bd004d08b6115822d0e3134e628b847e9a6f14840624d358bd213ea699c1e30c3d34c6281852e90c722c44314d2f8bd213fa696c63d1a57144c2a34d29817e086a693c8b11075091e0908247004d349618586f68c9701fc28b84ca8c87192c32187649a471c8412a86809a43144424c86218856120230ec6210182187268fc5111a39129628884a508fd347625285469a37097c12580269a3317c41ee87649a2f17c43b24879916a21e268ac5e90ec9344e30485cb0a161da2688c69919f5343e080810b037d34363a48d0b8ed634264518d07917222da682c7290e95340e08581929a031cac3a54cff8aae15640134cfd99fa1b4c12a8a2699fb094412a89b699f708bc186828099f317d467bc5510b85) (ReplayFast.packedGroup 6 0x3e9e07581e301893e9628f84849f4714442a14fa18d4e2a827cfc6d7169d3e7635286a1153922de45b88a29f37156c78e4f9989ae13546274f979e0a34027cacdff0b893e4e07680df18a53e4636487ee9f1f00ac26b80849f1b170425e4f8b8d320a023b7c76f0ec93e260e880f902f53e1e71c852c8ddb1b243764f8580fa0c3c0624f8381ea03e461f4f81805a39526e8c0571ba13dfe02880269efb19847bdc73f0e313de62c88f7783ca040c0ab4f758b123dce28e84849e9f145c7a74dd38396374c0a345a38b36168c2334f71900220727b7c3f1068a0f02304c6090dc21da27b6c5f1012e07121d7c3af06b93dae68387689de30f7c7784f638a9a3d8a7b4c5fd1be23d9e3178f6590e622fa7b1cdf10ada212445e4f61865a107a7afc12b06b93d76126835a9eb704cc1d4835c9eb31dc43b24f578ab6175a7aac7130cf13d4e18783fc9ea31ae433c4f4f88661202237c09705d91196232801908dd3d36071809c9e97012c2758f49885a119a7a3c7150cfd3d162fb862e9e870cfc1e345cb8c0e172a7a0c54d108e15aa79fc5550af93cf612d83609e770ea41b14f398316070a79bc74107193cd62fe862e9e670f4c12a83629e630ce41f2836e9e5f1c4c33d867900a210bc2334f2d87a61d92795c33d06bd3ca622e867e9e4f1d040a9838c9e4b17cc2eb4f2387be0f0a790c5e51e393c7e42385fd10de18b278ec18b0bad3c6e32f80269e3317dc2e34f178a9e361e6c3885c9e2b178c7844f0f9e1e0d4a789c1370af93c4632f865d004d3c3e37e874a9e1b15b42b5810f087a071427f81f10a4618ca785c5550ba93c2638e87649e0f0f3c3b24f059c0a1012781c13906c13c0608c81a29dff0f7c2024efd84520b0a77dc32d082d3be603980711def07ec0d04ef59c163bce777885c9de307c420c4eef914e1d2a776c54f0b913bae03b850b10e93ba603c80df018938ae2f185da8ba310ac71545938096026a10ac51d03ba164c76c85d1042a187a773c1e301da393a772c7b10f2d0fae17a840107d53b8e01880d3091e017a770c2f5080237ec40a83ea9dbf17ac0e24edd807e026a76dc6190ab6175276cc5d11a053b5e05b80b50de93b5620081cd00b93b4e0eb836b02853b462ad85df0c2a1752747c42b0b323a3a767c0cf006e138404347ef858e08843f741b5836a1d92766c02f00bd3b2e01180ff0202121c764c6930d2e1c62763c5ef0ec93b1618483349d8710dc21a87189d8317a427b47e18fc209a275fcdcf08cd3af628884809d7712842424eb98bea080275bc21f1c461f841334eb58e1a1d5a759c33d06b53ac624e84809d5f141443a4ead83d60312755c02b091a138402f8ea99c1a0212753c30b066937063d88dc09d430ff41e88ea09d1703247454ea58b7e05fa751c5ed0ec93a861a283c69d3f0fd40624d3783de34da3eec22105721f7411f4e9d80a2119a74dc201010a1e643ea4e998056066402e4e978a421bda74ac2f30d0a1baa69bc3171a6d3a4e3d7879a9d231edc1364e8f8a3a11fa746c4e101093a2e0158e549d13144423f4e8786a21ffc40d84028efb05146a1877c9d0b14442a04e8385c61d92740c58908fd39fe21584669a970bcc3428d4b04d139f643a8dc09c8721d472146f7862e1bda73dc42b090d39e6162809c9cef15fc34184869ceb08b41304e6b8f1e017a731c51f0c41392e18b8e588fdf0bc43f782b89c8b10ac24e846a9c77160442b87029c6f22e43cd4e218f1e019270dc0071171383e215846a9bbf36f472a4dcf886210bc38c4dcd9caa36f46e34dbf862e0ff26d9c8070ff922e63c78e548fbb1f743f843918b2211fa1c4c3890e220e4245ac0711cc522ce02c8db2916301646e748a98196377a450c1cb1b99091e0978246913f0354725489b8a0a36fa44cc2f51c35130603b84c0912f01c47074895839639aa449c1cb1c7522460e58e20911f01c472247f585f21fd2031c05500c5017e02a805e82f701cc0bd426780b2099a043c071010d0ae603a82b882fb01cc0be417f80e605fa041c071010512fe03b84be84d70164135426f80b209ba136c05904d9052602b8148828b015c0a2414780ae051a0a1c057028512f603b84bc810b01c4042408980e2022215dc075057521564548854901722a440547c9916a1f223bdc8a10ef5221645088848fbb22843ee47af91421eba43ac8b11c6d20be4588890904722c4417482190462082402c82310091f4641187d090e721d4439485f90ea217a42bc87510ad213643a884c8f9f21d43e7488d91322232441c899110520b644c882c90f7226443d477f91721dfa440c8b91101205e40b88969113205c444486b902e21aa421c817108520a640b882890d321a444a488790d2221a3efc8690fbd219e44988668fb3224c3ec477991661de2412c8b310491c0e44f87028eff226c38146db911e1b6a008c77f00211df63be80108ef71dec00847798ef2004202ec0d100aa01726e3c0f900ae371a739c1c91ce535f61e68d7c9ac701f46b14d518c76354268fc0e91a3d34b60768d2c899701fc265409f80f2027a04ec079013919ee38e867a86bf1c841af43618e420d82266c07f09990b0e03e82c2813701e404d409980f20262340c71d0d0119f638e867c8cff1c7433f457d8e3e15f21aec72106b90d8e390836286b71c841ad47578e36)) (q (ReplayFast.packedGroup 6 0x446e12e867ea23326b408c8af0a22f0774062511588c213fa889c2510cfd44461288680a21f094433d510d84a20bb2885c11920fb41f42b951098232441c6ba8572a20f07ec0cf5105a1f62a02881c6cf1609440607e813ca1ff07ec54150fda1f226aa87dc6cf14f10cbe19782eca1f31b3c4d150f78d9e2cca87ac6cf15c943ce51186df145543c66c8856ca1df287c3678a26906f142c41b42b980e20ae284cc0d721313a6e0658e9aa1db036c1924faf80b23eba765c51f1d95431e39490c6a10700d4841509380b2424a875c1d520493e863508fa09d1b033c74650e981de3e8a7d5c3091f553ede0f18fb68b9715442e54eab819e3aaa44dc0d91135226606b88988983142c26048978056225a86fc5e521bd43662f090d8a173140c85c50b383d242ca873c1e921413d7e1ed8f5ea12300cc84850558be241527adc3d31eb53e2e18a8f8aa1cb0f946c14dbf83de36fa7a6c0e31e993e6e2f28f9a9e670e9c799489580ae2252447c0c9111d3fa61ec8fe89db307a476c50dba1b6438c04e4f1d899e133421c8f1ca1c7005c00c90e18586030c26650df8316176286ec18b0bae1c5c1e350db816a02dc16180250999250e28e85890ba124e603b893919f2250a86cc18b217d435e1a2838aa1ab36f402f50d3858e39c273cc51b0df10c8e41f82f70f4a14c429681f509a639e419150d18a4207bc311501d84464072867c04d027943366748cf10d92332a865d0c9168e1b5456750c98da21b3c56350c78a9a16125abc7330e521cbc5ab50c58e821cfc2414f9d82323d8a54dca9f1f3a2a6a861c7b7028d430610f82ff04cd3b7606e8edca17f15542eb50bd8cc6009a6d6c7251b5a1da285dc42b1d1142e621184d5097942de1fe83cb078d42d634690289ac708bc6b14449807a122c3378448a16714642e98622a16307ac1fe46f3844e0a02378c6f101861bca857c6d90a59385e70b817ea15b012c04c50ab8be2071284cc19d213142a61798dcaa14f17b42be50a58a9e15aa3c4c7890ed13a6e0198e9aa1471f8c13450a18ba6064a84fc1cb01ae374284ed0890a8d318e038807718c5426e3a6854f0f091f7e2698466847f1f7c11f509985a2020a724c2f301a6392284bc1d720c942263209088a12b22e43eb5091833a4242849c07504461de2848c0cb0109423e3d787c09d37067474d4e938066032c749508d8cf2422e389857ca11319143b2508786d62242842c78b1ca9420e1688086a103196c33c47bb8c2221ac3dd47838f0614ba83fc21f04cd41f6427880506ad1e163c2856aa0f707ec3194e5781a60bcc43a8dd10f16395a83cc2231165378617c8de09c93075c72448b7916e380283bc72b20eb1fdc6bb507383160d141e15071a0da1d32837c8a50ffe35da836c8a520d7211c2b950698e8e1dfc45150678cb619ea454c0731151419617f8e48a0c71ffc1ab50619882072c61e505f8056372a82ec8b910653a4e0ce8e92a0b71e146ac50598f62050a82bc7250ed1374e1b582ff1ba5415604b84fea0a7087c81a50519c061d327dac1d11f69413e3ff83509d270214749811ca09b07c40bb503b87a240ea825c03100be1124412878ca09315346cb50478e760e7c7f550459c461e2c13288749d0f0ce474350439c5a0c82820c3df07253dae13787b7029121b67b5886ca07f0f946c1903d8806230641088c09edb0f747b6503b8bca062c0df50398bca1d9281bcf4706b50fae0e683eaa06b0bcc4594d7f83a2074c6bf50338e261c5c11c5031868a40be1e783c2a05b087c18082689cd739ac41f502b9a761202814c51f0901409e21684ca8fe303dc0cd817c857300d417e8221059a1dec3f882b8906f12fc3758869106d345e1e88d16a04b17040bf502380ae07646fd502188761c6280fc5d31aa5407617c826ea0370c1c16c9019845e0b0a80bc1070b2a055a80ac1d70291404e2f184c51db53f6e7ed86ea9e0b3c143a650118da228d2807cacf0db227a2806c6d11599402e36889cea0131b4455750078da2263a7b7c3cb1edd216642c81a0a00b0f2c3b250038e821c627ffc5a91ffd3f4e37d86fd1fa540062f5864c9fff156c7a785d49ffb07847c24ffb87663faa357c65b0d5d3d2633d867900a23d227fcc343024e0d827fbc5f70b853fd61ee809705d13fce226845b004d3fc61f284049fdf32d465e86c919893fb639c8feb8ee21d5a7f3cfe711b93fa603c807d04b60baa7f3c07900fa0cb412682e69fcb09341b147e18fc2017a7f1c8510b051abe35786789fc30f4c1ad4c6585a231927efc07f00f617942ec4e9983923a627e2c0bd016201fc03c8fc49fbb086420f47038e0621342b54c798be213ea63bcc7918ee06646254ded9bda0d4a7edc8691bf53f6634f867a9faf12ec2e14fd58a9e15b27e6c07f00f617847e64803900621346cc4fd38ada3f461a98fcf900a213a7e6c5550bb53f2e03c807d05d523764b286d311b93f2619682e892af255c36789649f8f0dbc3c388ae9e5b1c847964fc58a8e13ea7e1c5f70b893f06015805f1c1a223a7dfc07900f617ac10881c09ec30f547b04fbd9b7a050a7ddc235046e1c627dcc07505e237ea7a6cf4d07ba026a7dbc63b0c493ac62158eb09f6b03e46e84fb3899a13442f18f569f6301dc28488749f5f0bfc0ed87a49f5b038416c809c9f5703ac7d4c1e10189) (ReplayFast.packedGroup 6 0x45c86c85ef07a21c744f681bd099e26ec89a900a9e271b4c08b4d938bde0f4438e845d22121d943a886788c97364c2be44cf9ede3c4c26791b10c9544d66f991098e264782789c45d23423dbc0c3912b016a030c16084d1087210ec78986791fef12c42a34f178da627824eec1790b9113a61f88f6f0e82277213dc6b30ead05a63598fec822f478c807816904f610f408b84b909d22cec5768b5b226a335c4d58f1716b23fdc0fd91091b1205e47ab8b0e9e2f1d1478b416984f610b421e8117097205a450e8b3b226b2bb45ad8b290a9e44d20b4c64b0bca05a478e4f179356465c5ac427ba01e2cec78b827b022e178c5768b5b21ae2d6484084c91356335c54081fb1b123ffc58750d795da335c8aa4ff789922a0278bc27b022e12e459d8b5b15da335c78b8b2884f709ec779c5e51e3a28740b4427b822e09ec8078b3b07a21c742f8876515da3bcc3b88b589de72d6c3ba908107a212e45948a8116a217dc7fb872d10be22fc3b690e507be29441a2873b0782358c86b427b822e2cec25c8aed16523bcc5ad4117822e16d45ac4117a3c6353c86c85e10aaa175c0bc9193201e01fc2638b3b0bc2155422e857d09a62d6c4d5811702621174013816f0cbe37cc5288a811ede04c40ad912b04f6009a8f3c58110aa21728f2cb470d4e2a8a8f1cb470dae27a28f0c5ed08ba15f438a865f0876474c26880fd0182143c7898192a3bf15f433f8679021e08ec34f9179a2f20d5a8eec047013137ce19c845d1e5219e411d869f1be50b5656086d913bd045e39281fb0e96229445787c910423bdc20382d511ae045a13dc27b07f20e2257ac5f715e9435e1d290d6a3b70f946f851d98e7e198c38c51d7808e038404c51d58c0e17dc5804f138bda01fc7898027085a13fc0d6857ca3a70f1c1e191d1861e0b0a8e7c3391bd94736293862ca397043c8be513183f644c28e4c60715f9380e701874aa38f197c122867aa2bf1cf438c411783f61c943a588a5115a22bc3e488731042441c77b862f0c6635ec08b85050c06033c8af51c5868a0fe41e051c381ae414a519c6d1146547062fb885d117a3c64791cda102f23c8a895d12b0585275e36989d6a37f357470051bd868a0f228ddc3e51d0d436e18c90da9b4717c46d15181a3021d1a895c65f225546e6221856aa36f014423551b5917e46ce36f872d0ed1366e19c889d1b35467e13c919e95af1b4456b51b18186009416151af81be02627e8cfd10ae546b62fe8768a3571cec1cf838aa3531a943a588ab234f220c3434eff83e23bfa8d2c3390e6a1dfa8d1c6550dbe1a1a78dc6810cf6118478d49d193a2468c36b8ae2a3471b4c4e8c9d10d9e274a8c3c8570e5e15342fe8580943b0f442f184c503163c742eb87130e2e35541e1867f09d6070450e8ffca2a71c546aa50e3868a437639f838e934315348a98d7692e725cc36790dc92e725cc4d050e1a30e340286ec6d712ed25ce3698972943b023410681c093bb358c4ee41a5810206924eec39b21ad26d636989dc936726cc4da86d71439436e0f88406a0430e8c3ab49b38d9e1b4c4d9409f8092027a7acc33906a13c762f283d121b926c621c902089930f2c7ac42358da61b444d84169a1c2438c86d8d6300fe3c741e8818b0382030c06084c91a76175c0e18d6b046a1c3c0ac8169041e0e3c1fe51a187960d141f883c2a33f1cfc86b519b821e4552870c02100464382505c9b50db2282a8cbc11922a921fe19c919690fb1b443678aac909b21f443f8805109a466c1aa51559fa645528ced19916621b54560519b8e0215c28ccc6d10d9e2afa8cbc23b06a146563868678a327158c0c885d6a32302041764d919b2215c26c4c5fd1b11463e1a28f7ca31b10cc28b84cc9be737cc700518b8d3e22da8c4c25105c9461e19c8df2a30b258c8c1c6cf12a94606452885b19f145fe2878546a24b0f54892517da2761d2a092c125004d45ee89e880ca2f336743a651778d4e28128bac6a7131145ce268850f09fd1e9e09187a6a2e303041fe45498c5e15243a34af58bfa2bd2789c5ed08be3c4a8b7c7251ddd45b655186cf153944868908b589f2f0f947cb4f0d812e0f74786874c963f1b7c58f516b8d9e2c8a8b4c6cf169d14ee29d80c48edf1c6c3b751678aba009a709ce130e9545862a79160a2cb1cc41f2876aa2c7082406251618e962294423885b0ada3bb4087817903853c362f888a5115a211c4398f0ca0d319543939068846f08dc114867a9de71c947798ff6a2bf0f9c45a515d9af21daa8adc4570d5d45661c6915783ca040c0c951558e9643c645287ff108e43c28a9cfcf0ad9454621e867ea29f03b42a3514d8d6219e28a5c8a70e9945260fd81a4a28f1ae48884f179e2e3fda840c6ad21014436196910ca28b0fec1c64cd7935604645764c9d99aa32743158cd6a2871b7c55051418dbe2ce289fc6df15d144f636f8a22a277418c4524ff78a9e3fda7b8c1191ee144e6013834d226f157c38c4d718a9e35c477651359fee35c66b8856a9ee307ec6bb8f71080d44ce06d8e42a263101c70287489b5715346d5512f9b5215ca896c33105d93d6638d8f588d9b195436f86cca25708a433f512982323662893c84d115a3802892c32d05d936ae08c8daaa2471ac433d51218d9e2d326d5c7291b55447e329889ca0df41bc680511d88c2))) (q (q (ReplayFast.packedGroup 6 0x217442490a484270d3c1fa84e90ee2084a42fc04b038513a608b83d1241613a42f2818b1de63c4c4eb885f1ea61c5c2ed807f1e5d217e0c583d11ef513a690584e910bd44d61db875690bf217c4e74dff9fe619e242fcdff241644d408b89d702f2217a8dac58b23e219e26ffd20b1bfe44d2274c9cf0cb617c42c5915b0cf23f142744dffa36a273c08b89d702f2104c4f791ed0bee272c6ff9214a36b273c1e88345143a05e42c5900f022e104c4f791ed139621748f888490cf210f48524f53878e3d4c1e1485f882627bc8f686d3139617dc4f3885f2369485652890e515013fee35c8ffa9c4b05cc7124f7b868a2872797d1d31ef63cba905c6b907e947ce35c89d78be20f44884845708c23f144eb5115860a0f02836c51909993f0e21f8d589de7062c2f28ef30bb13d262ad900a9e5f3d2479785da9ef72874884834b069a3fca78bc3a11b4936b611491f89b53196c33e4d6b873a3c9a6aec72b1b524292505cd5d0e9508d611a8a0a9acf005c0128466943b474c6aa867a942f1c7432d8f7a87eb0fd44e749cb8a9e3f0a16ac9cb05a91d0e12b868089d31144274456588a219fa274c6b11ad619ea261c11708272bb436989d487eb0f4427491d307ea115c8f943f5a16613a46b385f10aca3f141fa8f9b0ab6404c30d85db0a8e131c3c28a1d07e603121fac5f121663f1427491a11b26045c1e8858b13ae1a7c358874307ea10f42288a1d082606fc0879153149e41b43a343f58be23f142c589d71ace0f448e9867f1aaa0a7c14d920507ea083c20a43f587e60fd406284c324311d0e3a1915293af0f448e986790cf611449028d548e871a7c35887428f0b17c4049911489d301ec0c5858b242213a433d867908a235aa2c5c5f10032024c230917289d31a7c0c590b30aca045c90887850b1610f435884e922a61d0c5278747114a211c85291ec8e871d0c4f78aed227e36b42fb8ada8e873c5c56f458b80f617c433f86bb053e0a6c1228415241606a43a1858a8f0b484434f807b2166045c1ef83bd0776285c21e84510cee1ac490b82630f0a289c90a91528f0b0fc41dd83bd07be062c4eb9153149e1d1c45188070f0a45842a78a40a42f08e490549d793ae01ec905823904c6485a3c2c7850e99485e3a688a3100e28dc8b0c3390e560db250bc3bb21660fcc2b292110d3e060c03d871d0cfe08ec35882452416157438c8723242e486427385f107a2364c8598413038a043c1ef84b9031617c408b83d12436289c5078a2922f6458450b521ba2f2454a90cd2170be213f40468db6a42f17c46d184f709860312908c07b23e3197c32e920aa3a71c5432f91d2943b0f441e1912b0696482a4ebc9d715dd15961e885650316045c50e8f130be218948f892109e2702e478952118a26131427b4a1d943a437a2b2c1170aca47c622b85bca25701ec9074237846e482a86cd205078142ce3ba8d92a01f01ec00e91d29ad70914905474381da368a2c5cd6b243613fa2b2cd93022e162c3ba900f0be245cc8ad90b30e861592807c65d23e515962f891730aca01e404991f1241535ae2f883d109fa13dc0d48547018635aa527c7250e561c9c5274f558cbe091433f456587a21c4c38b85650cfe061c6aa458b8b7a045e80781168427364c4e741178bde0f4408b85551f9a43640c5857d0bb63c4c09b85190c4a162c8f889cf23a6131c9024117822e084c4e747518976477a109c5ef1b263d5409b8751225619e208bc9cf22a617bc90885530afa16746c987750426486433c869f1e52045c09c86b1242d084e6d7821309fa13fc8b9921b8986151a90cc5ef0aa615f409b912aa42f0a6c14f841507be289c90ad17b1455286678b8a18a42348444e7521383c206fa908cd930eea17bc1e8812d041e15f485581bf0e263ca433c82a121663ddc14f8176a1670e74859520f87860f1403e9204a41b01ec03e83c4a4170f449029209804e061c8e95207816e187a902c34b069a009a901c07b00f2070a900c65f047144ae2f7865d225601e48b951ff825a15f28b9d17309f947f628784d0a3f7038c2a351f9860a0b0a8fbc2570cf936e608e8db9040147ce35d8678822f27bc08b85550bde062c2ed90d90a3247dc2be83d11f9a3c4c312858b23e2043c2cf915323a60cdc8f951f788ba47d621684cca3e71c946f651f18e3a0d2c32f8718822f045c4f7cb5b0da627ba08bc117201f11744e7d00f0da21b4c4e751ef8a4e2a5a160c5271545045e08b82c122a547b659486d313b50b062f7871d07a21d947aa813711ba0b028a9cb591ea31b4c4f642c1a2563d4208bd135022e17bc1e8871d0e8a1d943ba91530582403c8f5c6d115790b062f782c109f947a636989baa3c307c420a51df8a4e33ca8d8c73f04f237ce32d86b10d390b060498079058244ac6f98a40a2a717bc1e885f70e4a1d2c45288a30ffe216c683876d07be192c2e2817907861c5c38a91de8c97152c380864aa26b3c5c59d503da07a1daa895c5ef0e26197c32e81250af9442633c91530d010b0603c85ef23423dbc0d6912b0afa0b0467f4f558afa1d447aa50b3a3423dbc1f881a922560c1420a49cb8da61b444e5500b8d3a188e28f847e822f0f4403f81170a3242cc3118f13817e07bc6b54d938e3a345a267d16507ca40f208bc11721b23c4c2678d932015133e78989ef1e26) (ReplayFast.packedGroup 6 0x449e2a691270ad910c612a91c71a4619ec1af8431009e0484013443b8e26175c2ed843b20d94976390925c90cb18440be87bf10c94ade1e992b69b2b05a41d986b9208e33ec1564395872a365295bc3951d654ad60289256a0b7416c6c752b3a41e040c0134db38e6236ca6eac5c1192906de0ee807b01da37520dac1b703694ac606d852c9b6301546d852af8d223ac2934c02d01ee065c068817d24d2017a727c0e903de393a956c07d061a0312955c0f7039205f286ac10321cd42fe2f090be8fbb034c02f46c581a2225401690d48cd31e4402f42cf8d8a0b3c33487dca55307f472152a789a61332952c0db080d4a8e1e883c2a54304646bb529f8a9a16026f4c0d103fe37a402f529d823215ca94dc23b22f14a662f08764a52f422c33f529587b20cf41cc835ca21b0f54886509980664262876c2f721d948ae04b922aa4630f6c9185083819a420a949c4a321d128962ef8a24a44f17949135217879a485a191c7f90645411602c90449ba701646e947fb80ae1fea6bfc1c91afd3b860e68ee0a523072c92a528f891a00c402f528d8fce1e4472a800704d13ed60398fb48087010c6c6433186620ca4062528b84a2419a7aec3d91eb94a2633c91c71fe54a1e0278466a50b0c2c7d351f786920d1c32d84731fe647dc91f528396b21b44569512d8bee360a045c08b22594a0603c807f09f949fe03d807f0bb549f67a78ebd09ed49ee1c682850725491e91f9246a4f3052c1c7512b88ba19e2750c3d100f601f405c80bb1d4244aa5abd205004e047c0c3855f16ad49de39f8279201549d606e809ca4e719742298678a4e31a0433d865d08cd49be32f824504e20d1c11c526d8e2a1c341c6526b84e208e2934c7bf0f193b7e1eb82171dbd499e2a78570a4cb05bc0b682b2a4c717bc0969202a477197c124867aa3ab062408f81c2963b475491d8b1ca4c3009c0c3920e96af0534086455d8e821572586cb5716193c8e2fb8f22a4bf07847a9525d867a3df2512c6151ead26f636889bc940f28943528a06a26f114c2ab857c94c71b643698a62998f1cf489b4ca780f601f41e34c65998e3194653525780fe495a92dc1ef07853d2628986248e1f1c3c7a452278312489a801c55b20054966911847e9cdf39bc2ec46b781661ada746c0371d19485e19f835c95f72bec90b8b10a4af10b4013525581ea0512265c4390995403e059900ea4a714742404181830206fc0ef810c9e631cc47984c9d898e13da3a9cc9d08021d4a914c5e50ac606249149251a0da176a914c5e52452175c26681891a7536ce7ac8db31e6106160c285d6a49f061c0868161037d3f1e3928fc71b1d493639f923f0e31492e183869ca49310ac9224107871e041c38c52478e8244da922c3410686009a91fc347247d490e0a68176a483156c914523f8692009a685c7251a151e2639287889caf016472b523d8a4e18ca91dc5fd15f548e60c485daa46f3fe41b08341004d48d63a0855f06921c626d2c7411b4931e604b8c78a467054c1c4523182560d8a917c80b117948b607f81010e3128f63928a3ca2c708348b1522b8be213f2914c5e50ba9489e2b185d6961b1c9c586522587ba025c12882ea9d3f0fcc74f52238e7a1a72910c7250e522c5290fc7250e56295290ec6a1144532b66538cb30d9232b290dc42b090548663518b52a0831cbc820521789762ae290aca4f0e8d48462a7854d15f13cb63b98f2ca4173dec1ad453d87ca100a222c4450a7947ce30a8f9aa3e3381c29750df93da08f451447698e5e37e43b44a3d8e5e1cc451e4a8d87f20fec5464f958e5e181c2a88f950ed1403e05b8626951b0f448078117031635a406284c50c2e437a29ec443151914de29e85370189478e3618d9aa3a717dc6d351b5895a0aba85ec73d0e32198633090bca2df4764013504190a2341c2a886070b061db409f9040a283181c7915109889e15f26fccdf90b0542ce2a78f23914a228c42d8d071e461712838cdf122de22f27f1cfe311453dee1218253004d3c5e3a08f1693cb27943698b489ecf381c29549e98dae1b3c4f44f5f90461e5a4f5c6d70d9e27aa6cdc72b1b353cbe2228443151526d64da8b3090cf02bc43386109e3f1cbc2a886071f2a1db2049c09321553c4e8a08b409deb05e40df4d859ece1db20b4c3b302d1045e08b8d81a3c61b4c36789e290db21b43174d558bee17f457c4d0da1ca35e47ac47538c56336a29dc443214914d628c861e89d314d429d44c389d236121fac5f50c5d084e7618486822f045c2614135816e189208bc117031604d41fa91f3042604d64e7811703160f4419f8d551a7a34346c981350ea6454a686c3d1022e062c8e9874507ea0cfc6aa8d0d139d342e685874a9a1b0f4419f8361021e04d433f869f087a41c250ec7291de9084e10982348d6f03042a04117822e273c22b858b0d6e0fd435d813494330ea47af46b787a21adc88492110cf108de12a867c822f045c1fa833f1a1a08da2aec55d0e31275e25c84f6846f045c85989ce826b0f4419f8a1d030e04d480791f10cf219ec2288d1a822f1ae41098d810be2162c7e291b508a208dc50c8117082636042f88fc5236a10f48f6854f0ad621146b789ef139605e44eb4237846e0f4419f83c7030e346c78d4d818426360209ac13504be0d82779cf1f1ab136066c0823489d3)) (q (ReplayFast.packedGroup 6 0x88c81a461598b202d4283850d0a16314c62a8c5108ee353c30a8d2aa6fb072c0e68385987a0e14626537b84420be41345379881636fa15bc2f1058e0ada693c5051a4d4dde2508c52a6eb312c1428c42a6e70034134537181ce03129b7c1cd05ea21d29b6c07505f61e920afc15f18954dae05280ab0a0614142838c5118aa316403f92c30a4214cc6244e5185e60be46248e51188d4da628a86370c49394e72982669eff373c7bf53679706388c72a8c430052089c01880271b9e313a9b2c16118794d8e017935ea6c30034133535f81aa017a9aec2a318954d6e06d8530a6b305c46165349858e0c82966c377189541e605b830f05ae0cd27dbc07520f1393e0ba8c4a9b77139496647f5858e1fd26a5c5d31a9d1ba605086851bc21fac40b86e90d9231447db8d4e8dd30f7c342895705e63a5437485070a1a314c62a81ef1a96001c1118c47061e393c616935900be09b43c983650f0236ec1fe4d4b8d0a0bcc6a582690fd622249a453598fd622246d386aaa6af1a148e8935580ea01cc623934d877a30fa8e8c2f300b222cc3bb821d04460b148e88c46a66b1a143f093349f6f071c7db852326a63e4c62081c9039e4d329a9c5170d0a3e1462382231bc2352c6e282c70f16310c8c684e5189e3b8c61692a7853a312a7dbc6850156071c62985170866353c9a98c4d1f6e3e146238de10fd6210c95392b0a6a7076c0e9934d98aa174c61f4fb798a60c6434f82f304c63edc61f81c903a2310461e80e502be0aca7dbc6850156174c62a83bd188e37843f58843102e14c430186ee9dcf314c34182f30fc2255c02d831917060184283850518b231542998c4101e234dc6269087187a07b42cc934d1a711f86001800b0fc114ce34181e30a3a1a643468c4518ae0bcc4ab85331dce031462980e5185a12449a88c511f6e4bca9a8c0770a0601829a6c4770d064d341b292df1ca737147294fb788ee14747db45338d32311417986830622311c03a82231bc222cc3f588430a6634b4629850325e63142299c1e30a3a122423b86250c5218f462985030a6631449a7c4d323194d360ab9017020a3b229a5d34318794d2636b86a8a68f0a1462553458526312a9a1c165189531de1548c4a893b127485a4c5d98ba31da9a0c58f0b0e1c6299fc6f30569457e1e7915ea67b2dc42008b74830b17940c2533b8be213da735c0d51cd63ad27e0c0c91f814ce6023813c88db012c38e871f08d94cde027813c88db10b42364eb589aa3ad299ac30100c13ae60e88d430f861f640a28eb902f94a2e02592f48ddb0bf4376515f9a92079c1e04d878a9e361c2e14fbf8aa216024b7c017004a11aa2a9c55322bd257e09c933492af255c4af88dc92cb0f447df811692bf1a7c4af82510d02115c4b286d11251257e48c896f0d3e1a94945895ea66b0f6c2f792029e570e64795533384aa428a1e4c07f00fa01ec1e283c90ec61c5c2ed53318bda117494048c191824392997c07f00f213ea4b7d32f12dd39be05e80b900fe01ec737532f817a007c2dd85ab08fd4cb603c807d0eba0baa995cfc508ae4a02994c345194d4c9e03e807b068a3522992c0bb01620cd2991c4af0d014c860cc82009f9301e403e88dd07aa3f2277dc3d51df54c7e03e807b079e0f127a1c6371a550f3603e807b079a3d0a98ecf4f1d7a13ea98dc24d2461422e2f6845d21163ca298cc3cf241e0afc86c520f804e06449074617898a185c2ea511b88c6446a19dc65f04923ca2088c33b02220d4a98bc2d912f93836706888ea617123498553158e3a1c6c13c86bca43b487450f531381ea07640a2504f82c20e3243cc879209e1bfc33953118ba634ca987c0d501a62ff2986ce4d0d39089610f822506a109ae10f826a8fef1cac3fb8f58a5a7139c07192d2a617306c02892f4a6130c041798c02a60f087c982c2f304d14c0e14f8b7288db13ac236530189e2164a97fc65123494bf63cc8084a5f7075c92a52f981aa4a3a583c6cf160d4bde0228e0ea5eb1c7438f8e0e9d8f1c7c1ee8ec6a5e7162469c44398872173c26852f1a45a009a977cfbb05854a160698e22a48f491c01345218a424a12810c73b2041496e0f4925a9863034c06b80db1861080e3158202a5db015406982f1015d38b67168e228f4f15541a281910f4d4a6638f9298a5d717dc82b4d5f8e5217d46af4df98e5e37e43b64db981ea072c6dc52e38bbe17ac0c942e98ec60ba293ac03f24e935b66ac854d1ad93f5e2a88fd6992314847204c5da5c6324462e52e981fa04042eb52e78bde15f2972c3971d654b8e0ce8c5ca5c31c8438c52df85fe09b296ec0c900bd3fc62888484918323047f84c5d98ba065c62d4c9183363242041c02b01054b6e07c8144a5b303e40be52d787ae070284ac5190ba6409a103d095040d01761ff805ca5ab072c6f44e2d9c5a0c7a969c50f0a854b4624c90baa59f02cc0608542a59b143c8fa52cb8f7e1f52849c2f921254b26341821f04d14b1e2728542905320a43cf52c58cb61ab433d52c38a2e10cc24351238a1a141c31650a38cb6448a1b8c05700b20dc2849d09321454b061e585d70bb614642168e9f241d4afe0998362a087034c821805ea57b11ec91f8da49d6b140c29643ad875a095495e835b0eba3ad433d52bd8e2a19ea218c3ab08614aee922802702420d7295cc3cd06c1) (ReplayFast.packedGroup 6 0x1dc6238c51060a08a428b8c4326e230b473cc2691c8f37143c58e229bd70c042838265043a22ca6e9c01d03b2072c0eb8c551882313428e8faa98ef141c2858c531c8e3142542c50706061e920f1c30b1bd502e61b590c325bd003635b80b909120034629826503c63114060848d0922313c62b8eb10ba2250c341868d0afe164462a8c59187a38cc180826f1f6a31340f38c3e8173003462982650172141462a8a8526b230b2542c00d18a602e42818c510a0a315425492f2817302e435bce4f185902e605c8c41001a314c132935918aa181603285dd8f2a210c44d40b9801a314c13280b903c631140e3817103ba07846168c3f189a01cc17f806084cb035406c860481731a0c05c8c2d095205c4620800d18a6078c62280c1090212147a7842b086a15fc62884f900ee3e640a88c3d1ba631340f381ef187e177462a85c1150902e634181c7018202e463b84811e9e10ac6288c4f00ee1ada05cc1e3188a0bfc1328c4d01724ea263bc68303c631140e384a70936315c6279335006231646d8807500ee311c73c8c508d6f00c46d841ed8b4e151a006c1ed189200349ae8c2c83db078c0068c2d03da4a9c18c8175055907b60068c77185900360f18c4500b2071c0068c5703da31340f081eb03ce07bc6208c3d187e3e0c62a80d100e6128c71986b71a86224c625857f054a42ec6248c4f05e63ade0188dca8d6f003462b81ed189a07bc62a81e703c2310406884a31c6630fc03981e3188a01640e387911c46310c35b80ae9c6714342848c591c66314235bc1e3188a0bcc35b41ed801a315c0f693869c6710cc85a41ed9c6630f40ef8c4101a2003462b81c7018202cc20081ed040a18a47fb41ed9c6630f40ef8c4101a2079461f807303da31540f18c4505fe01640e387d30fb221d494686831ff93a5671e8c409c67078c622836b05fe003462b8e95273a310406890871d6e38ca74ac7b91b6a078c622836b001a315c0e390652182034c719cc430d6f0a6c624400d801a03447198c40817336f4032400d8d6e314403b81e3188a4d6462a800d038e030405c8b831d2a31648128def1caa313c01485d10856348439e85870d26481438c502580ee078c62281c70f161e3c3de8faf189a07ac0f38c3d187e3e0c81246b789421ada99ac30126691ade2199359018234e46a7818f1f65003606080b3014a4d6462a850918a20034244848f258e313a006c0a526b23154006878b0a123144219805f005200c42508c4f1a7213942d186b6a6b3078c62281c703da07bc61e9019a0ca3132006cdc50f7a1ec405681e3188a4064341826904da00349ac8c3d06d631340f081ef1882315444985090afe31449c8c4a11a714d660e380c103ca07b461f8c550a1231442198ea59d4a134280cc7b1014a078c62281c7203231347fe8c5503da419461e501983c207ac0f381ef188230f47c18c55112614242bf92c318a13ff62848c511ce312847a74dcd89224e7a0f1d08503c61bce06b80d30c0b4d6462041e3817e312c1488285185a310c37987930f024e4462681e3187a077c62090d31ce2311c162901883c7312c1489391189a0bd461686f30f261e040f18c550f1e01546e6828518864eac3de87b11ffa4e6c62c8c410c0a0c7c1638d11188d4e469d587b11b9a071c0f581e7187a3e0c7fe814518b24e447c54605838e077c0ee81e1273a30f461f8f83189a0f840a2807302fe18143d253ab8f161bcc9d153a185ee0c92379c6f318ae0a3c1448c49250a310a379d0851b9a030405f80d31dc6388c6278c430de61a642e88c590b223ff461e4dcda68e310c6e69084a73b077c0ee939c9b9b4e24616802f06ca034c72a878b0f624ea4625837b187a37349d053a983d6079c9ced39d18794e9e24880d5273f14146d841e383de078c9cf53a5852631122f3c5e70af94e3628685070a1631546298c5109424bca7fed38d03c23ff462053a3a71230b29c6d389271a01cc9d0cc3f03ba4e7e9cd8c40a71b30b46268303273631040ee81e3187e3154286939f005e310c141938d01a631229cfc1e318aa14341818057038e372c0699085a72e31227fed38903de315428681e7187e071c0608c2d01a23ff4842539ba72e4e6a9cecdc7187d4e6e05f8c49273330b4626840105ea03449a38c431c5a0b141639019188d4e5e1458c4aa71b01cc0e39353a71a38727fec0c101660bf418182f7188e31346248ffd03d60a2c0bb508580e63ed470e857f006217446274e9580aa0c043428e4b916621d400390848dd3255c0628f8505de0c4c1848c47188a312403a82231c9609a406990350fd61ba440b84911d2a314c364935318a14e5618085010a3a144428b86ef18aa314c628849101aa4d443018530a72703546d853918d3215fc012851f090d4e3e0f58156a71b00bc9ba4e6981d639a29c5c503084612fa9c4c29118954e1e6249385854a312a748ce91028d4e0e244848f090210ac6274e4b92ae1a147258c58a7030c346238075060e312418a8c5900ae0bbc06180bf01b6141c3d587a3102e1efc37586ef0d921d9c6288c550c4e16fc2e98c3f1f0605fa1c8cc590a0e036c34182ef018615fc23b8391187a015c0eb826f188a0c346238fb910d21bbc3b3937f8b123152137c1d700ae0dac7b587a51bce1f94006826e9ed700240058f6a872311ec1c84d2b80ea)))) (q (q (q (ReplayFast.packedGroup 6 0x189c6248c4b08720a4c622829f01d230b462180b50a2a387c34b46ed8d1a3ac485a86bd0d6f10dc33f4697843e0bcc3798e788873312c62b93a518ae189c6248c4b05520a7c6168c4305e61a5c62085150962151c31b8c550872059461e908711424d54626469781da145472d449d88561272313d38518ad057e0688c41017305cc62540a1985a0344620815f187a1bcc6248307188a0c24626836b061631643428305188e37846e2878b0fce350c1328c53014202e40a1857f000a018c244848f2176313a30ac00d255a311c3c987810f1620bc02a8957018a393418a83131892316462686f30a163bac9d083e90dd917360e78fb0890f10041024439894638ca0f1c0ef03c510368328c44814b103400680a506163992206c061003a004c00f895718ae1a34251902a814b31046168c49014a31142068c2d08164e62206cc41185a029462285010d321bda052c0a5015602b40068891210e312c1b28c4d1b7e0ffc20684391f0630fc2438629040a3a5c3ec86832519121e05585010c4a43442bf85bf1c2e224a21ccb83077610e486885cd200910e676f8e971db23b22205c315062e31148438c4c828b14649884061a68630f402b81451706121c0308c45029230fc0e886f500e6102c3d187bf0d361a540798023002a006c010800d240a44e480b856302fe49646a786271ff9102e2438061188a09dc00d800d018e0994062851118a50526084810b202d018621c8c2d090e1a0c0a49343187a008c1b58061189a02840ec81d118aa30fc28e83bd188e37846e2878b00ca122474040618046006c00a9343187a05241b58c4d0dea121c3418145087230b430a800d18961a5c624840b240a399c62982651f6e311c1de8c3f021a01cc2af88b300c2087c2448c4320f211fa34bc6f50de6051424386831f6e311c9a18c3d02920dac62691d100e64d3230ac309061e312462386f31f6d10e60a49343187a185421c800d090e05149a18c3d02e231040e586b71f76314c13286831706312c151829d055231246218c5720a64d5c0398c59187e1a5c3498d728d6f1a0c1848277061e31246228c470de634aa30acc4d06d610e69c48c44828b1adc21c80a5015614042438683268630f437a80f300460194244847f0afe05146a1928d188a1a649c68c588873016c055850102920d949a18c3d01e61e2c3d88dc5028a15fc3f58c530a06141c282936b18a2316462a8439188a0dac30a8c4d18964de407847eb8046140407980ab268630f43c587b1028a15fc7174615890e1a0c0a49343187a00341b58de1189a3e14623448780461854240848726ed19a66a1879100c5121e0118615090e19a49bf47dd80620994735852d18a2134c80f466984ca008c30a8481268630f40ec85050cd212a46164669804618542408489090e15fc9a18c3d0dea03cc0a28dd11a86000c3344615a68630f437a80f30a02147428b851118aa314462981d900ee09946e8851118a609949a18c3d00ae140428e8c5503b21bd428b8c5100ee21d43c580230afe120c24d84a9189e4a3c61641498292147462a9343187a14040ec851118a6099407986f50a2e314403b87fa82934d0c61e86f5004600343ee847f090215fc34187eb18a6052461681711f7631040e582771d2231120a4c6151892008c3ee847f0abe15fc2409343187a03cc2c48c5503b205246a186f30d064d0c61e86f517064a3462290170d32042462c8c3f0a1a3ed230ac7eb18a6008c3ee848108fe006c0068d4101de399c0f186148fd7008c3ee847f26fe099401187dd09021a0c23f855f0afe4d0c61e86f501e62e0c0ec85051bce01cc7b58c3f188a042480b47dd8fd6350c3c884a9185a1f746228db51892126c25390c3189d38669578c5688734d0c01085070a0a316462a8f8b0692352c21c810c9b6b00346a0830718ee38623eec4a9185a1fac6a187910f7236d424486f50fba39dc62480a51a8139de24486f51cee017a3eec7dd1cef001c13347eb89124d0c61e8023001a2e0c73b8c4d203a028405581d90396074462a8c41187e05c4084810b185a4cd46228589090e1fac7648c531f26316425186e918ad1fae37a8023001a121c341826d0fd6210c29886290c494cd61899334a03b4d0c61e80f3028539de9a18c3d01e6075c0a14d41a68630f402b86f501e6008c6a0830706120c146228c4d188e075c03a8e770f4a099462984a108fe12042bf8683202a1edc80e4d41a68630f437a80f30046006c0068b83018a399c9b880c701d6314c6168c410396050c3fd8d4300e6000c3c88c3f00be042408584890922350462b5335803600340629343187a008c5c181d90396074462a8c41187e085408490170b12121a953d3971889386670c8c589cef1ed43f281491cee407292cc51d0a2e31542e08c50a1873b8c62b502586d6099a80bc6950d361c627ddc01b01d236da37ac6f51f76316417b90849ffb31548758c509f77147c37a82ef1c311bd61778c45060231647dd86f49fef15fc2e84fbb988a0c0428f8c589ca30c0462c800d0a2a3942693c1cf1a4d37ae342830104d21fac42188172729374e2518e888467198c34186dd004a00840068b8304ca374c61e8157202e11f439e84771f7608b41199259188e310c62282a7185a391c9bd4dd38d06374c1398c449ba7374c132821d003a00341808deb00ea) (ReplayFast.packedGroup 6 0x57c0048365268630f40eb80a104ca3e4c62081430f7220541f5426586ca4d0c61e90591c9e30b43c592f882bf0d949a18c3d03ae02840638e4f185a015443a878b04ca057c97c8c4e84cb02840638e4f185a01546298f9301de31047708c4882bf4d0c61e81d71c9e30b405080c7016e02c40308b8318960dd41be815f188600bc6d884911c31057e1138f7e82af4d0c61e8c4d03ae02840638e4f20ca30b205dc03125f212346d8878b0016371413340a184de028428e86f718a902867278c2d014202ec622826f02ae30f40eb8c4d061200340e88c3f00f6076462a8d3718b21ba462b8f85188e0bcc37983150f261e049a48c4b053e310a0abc2bb04ca314c05080bb188a0bcc7278c2d00c200340ab8365062a1e2c6e2826704da001c34192c31cf631440af8c4e862b0aec1328c531c9e30b405086f325f2019462784891c510aee1378591187a07649bf426f84ca314c18480a1017631141798e4f185a1bcc1378c4f006212346d887e100ee1a0c6288f4f0b524b0a137c2bb188e01f41328c530612028405d8c4505e6393c61686f300aa0034215826f0f4a01dc62885171f0a0314626831118b20c5434183910fc2102e2448d38862b01dc628851701763114758895d0d0a315a137c2bb188e01f41328c5301420034137831509023e14062847f189a0c441c8431584de145c6288077062a120c341840a862b028405d8c4505e61bcc7278c2d00aa0c2428b8c5100ee1ddc16280c30576311c5c185870b1e4bba15dc26518a60c2405080bb188a0bcc7278c2d0de6015403a82231f6e3ee43d286830fe61e3c97c8c4f085609bc7a7902918a2316436482ba84df393c616826518a61e3c97c849b189d099618480a1017631141798e4f185a1bcc02a800d0a2209bc21c8957018a0c44623807504ca1e947db878f0d063b8c6908c4e84cb09bc288800d0872255c062831704ca3132137ce4f185a028437986150d063484627803120ba128428886150d0612042108ff104de314462c800d0a660c547c28c470d920c240308b83098212fc2df84d31d0a166462a81cf03aa310461f86430356064a2ccc5990c7a418230ac26f18a23164288800d094214cc18a8f85188e1b2405d8c45044602841798de10fc6378c15d453384de314403b840b014202ec62282f30de609bc62880771c9e30b402a83090d06348475b8c4e88170c2405080bb188a0bcc7278c2d0de601547254315989a076c0e68c551a5a3102137ce710d06128405d80a118b20c546268309188a0bcc3798d390afe09bc2c88c3c862b10cc28883091c9e30b405080bb188a1bcc0068f850dd2311c62b84a31ba63d3c3418d2b0b224bcc61e81d918a90c269a18c3d0a0202847278c2d001a4e3462c830918aa14142848c5318a212846eb840b1d290c269c68c59268630f405580a10de6393c4a18589189e0c2462984a1014a14cc7d243099c9e30b401880ab014202ec6228503091a4d7c628878b0d2e4b0a132c1d7269502ee9a280bb04ca02843138c53061a311c3798e4f185a315c248830904ee310c7a786148177099418a8c590142189c6298507061a311c03a8313189a0bbc05d86f31c9e30b4030800d09120c246218227094e315c37a8c55070e1a0c23b827f02ae30f40eb93808deb393c616805500c2076c6e68875005220ec4084309805e017c3c987810611189e132830d188e0c5462c80a10de6393c616934518ae4d1c62187ef06121b243fc8c510f1e36ec7718c4e8c2b089c0508e4f185a099417780c30176018462886151dc6313c02883858856009a132c26518a6003428880c5003e255c62b869109463af2132c0a1063200349a28c5712ae03141c28e4f185a315c05086f300c2003434c851d0a2e11f462c8c5518a209e4139815704ca1bd2184c2f1269109960ec8c3c846700c40af40a198920284313415f891a39aa050d2a70142255c006868511223162050cd4118b2255c7278c2d001a08cc622815f0f42031462380a1061201d46f08c4d0fca37143c580651c9e30b42478c4f12864e347d78c54846735cc6a08c5912ae00347268501060e255c030800d1cce147428b847908ea314c62a8c5104ca00a469d827d0465099603b8e4f185a0c1c4ab800d1cce314c248826500aa2e0c9af8e6b0f261e543c78c4f110e210c354889b0a5a199462084d308ca15d480b8161187a07646d88a8505fa31341dc8c469ae74a9c6a08c5912ae393c006815f0f42031462380a11bc237143c58e4f185a4e0c7278c2d00be00c4627842b093612020afc30112ae393c616800d0186057c733851d0a2e314c62a8c5109224d446f581d503b6088c61f8c4d077a311a0afce4f02be30b26a0c957001a22461858e589023009c2158433189e31443f5c48b1d691e8e17b87a48def073c0ec936518810e1662486f30a3e145c62c8c51070a089c1178c431f22311a1c2c51718a2147462a851f18b21bcc0308281070a4e8c37ac4910de90e160ec81db07091bd602a807705ee14048998db11f3200a42158d3a870f250c1c38589189e4b0c0188e6b18a10e1e244849118ae1a447ba438398924b34626838300f646f21c1d37d06ca1bcc030834507d6204440a878f1bb64d9c1c38c3c846308c41c182808d2f148c17986f300aa1a0c9a887e118a221d4773850718ae1a3462c443998ae)) (q (ReplayFast.packedGroup 6 0x130635d84c098a73f8c3a345c58a9e3f542e2810f1de9314622b8c4f8d764442626c6bb0fe5312e69c84f698931c7468a4c478bd23c1a622c2112001310e28a80b898830f541969188833f04640cf4c3f999a31cc1648cd8987b2d4c36f8b58985b178c263845109f92e0e03880550192417a5a1c5150a8d2c863f287f9133d2c7e131831905592c461558aef86260a02111c22321252a6e1f883451e4d20a601b844710520212448cb110b422bba436c1570d3920be7978a8f08822aba408c333083d203e0e582008fe7115c34047ef9d8611fa3f6c021004a359c78d846a8fd31dcc80247e18a123e323eec1c1008e06fa3dcc05521511ede08091668f470cf492e916e8e871b543688b4a8def3c4412d867e8deb03f40c946f381fa07740c946ef81be1ba6023809a8d2f3b0c24146858b6a2d0a15dc25b0ec60aec7a383608c7b17dc4364627a3de2af230acb1d1685002e00586150d4e1a945a24615a4322d322ccc06d0d6a0ad22cbc3ab246115ee788867c8a6b2c9458f8b208a670fc48d0810307360e32260d289238e3c447f98742897f3d646bc9164829f053c1a2914488730f649228360881b117c85343ed87a63cea1cac3d3256e01341ca43eb867a0e64097835e87b70f740df4391867a0e646d2438787b23cf21c2c3d9049a4b92050c0a118d2317c1638c66870717d458a437d963635545964379967217dc5aa4375879610621b9c1e90a690c563b8904723560a3c20b430980e20bc41648776859b162428e82268577114c231857b246d0ade6c7826f8aa24502134c3db1e0509962f791fe845f10f482d422d84763ca2113c1ef0c49085612c813b06c1057e3ad84f709fa038c04c41578e2a1c341c5414784a2428a05dc50503b621d205cc3171f5102ae06b87a2814b0dac44a87b725bd02860508cc9059a32aa050c2d1059232a2006c0d91d5d002e54d8fa1154d002680d8005800a31149cb800918910016625800505fe31341808c590142394462982f31892393c61680b91882031c0058c431c461e5442182a518ae1244006937911363152006c005268630f47278c2d0142031c0058c431c461e2c6e287b105fe313405480b717060d941bc8373028e09ac2bf86830425002e00282f3052e3122004c00505ea31341788c4705ee31641798c45259a3442002c0a1001200147c9936b0a0a4dfa002c0091c9e003405080f1001631446209343187a30b40558c45000a1e2c3d88dc5094234e47a7857f0d064dcc449400ba68630f4727850b0a120292002cc41015631149a18c3d1c9e30b400680a101e2031c72a800b094200146278d2121761a0c2bf928d1a86224a055d3751c9e30b40068c490142031c711878b0fda02ac0af8c4681571e4c3c0800d189202840638321058a358a006c157001202ac9a18c3d0142031c05a8e4f185a00340778c7718a6316428280bb18aa311462593792031055e00480ab268630f405080c71c9e30b41b281570fd231120abc36501564d0c61e80a1018e393c6169347188602ec6298f9301de31041368ddb07063e0c3c080a10176314c0778c491f26310444c83bd189902ee7278c2d0a0a141c62a8c590d320e1a052cc59014a3152030c33f257100260ab822f0f161fb49a18c3d03a230fc0048061188a4d5405d8c49077a311c9ba815f84420ada0abc00900c231149aa80a1018e393c9a98c2c80c3393c61680611886087c05080c70012057c3c58dc504ce1fb40ab8c49056e311c1349343187a4d541de904503a230fa0afc0a1018e393c6168e55045e000c0af406180124d540af822f0f161e546e2884301424d0c61e81cb18823e4c0ec8c5503a230fc05b80b11c9e30b40308b83042a089c11687dd189d08b6028842b004e087411682690b2e1a0c73d422781424d0c61e81cb18823e4c0ec8c551c9e30b42468226845f02849a18c3d039631047c981d918aa031c7278c2d251e089e4a18c4e82bf055c6249343187a028406380b71c9e30b402a88750f4a372c72b878b0fca001c2bf806504d21224341848482af00249aa80bba68630f405080eb1882072c06380b71c9e30b402a8dcb000a00c46e88ff7189d00269a18c3d0142031c7278c2d189a075c20690850142031c7278c2d268630f462681d7081a4d0c61e8c4d03ae393c61680550142031c00488750f16002c62780bb005200bc6218227014202c4030838481774d0c61e8c4d03ae393c61680550142031c0048dca8017393c6168031017500266269343187a000c0058009188602ec3c58dc5204a4d1c62240bb8142031c7278e551859002603b8c5100120c649a18c3d189a075c05080c71c9e30b411d815f18823e4c0ab8c4506d6430405d87e7055e313c6a184ad202a15fc69c4157814231340ab815f18823e4c7278c2d00ea311c00180c719f61a0c625829318ae124402f878b0f2620bc3c088870d320c943558c590dde3e5c47f415f9c9e30b40398c3f00ee31440048003268630f40eb80a1018e01842008ed51c4606543c5879121ce203c3d887d918aa224c10285fd07d9055e9a18c3d189a075c05080c71c9e30b4030836502ae31140af807500ee00246238c51045e099462792b504da310a0a2c63b028909b60a18dbd1c4509960af800900060d949a18c3d03ae02840638e4f185a099462480ef18a612347de805e84cb) (ReplayFast.packedGroup 6 0x3eca050c287051a02844158d6281431a6c34a829100ce0a1c14a8699051a39ac23f85ab110209cc013855f1cee09c46d482e701420ae46588c3f106e1a9c46b89c8987f0b9c4f18cad187e31941638cca99630a1c13882951b5239ac23f85ab19622d32665c6c919a532c61438271052a36a41488e6b08fe16ac34c86950d36019c14682731102028415c80270abe39dc41b82e713da235e11e8cac857347945ac40a185ce009c07980a119ca31c466590cd19d232c467888d708460ae273bd24525c1220603e807f110139c603d91169cdb1c24385810c9cd709c414a82870a22145c6d484f92195399638f8e6499e71d643b0841e91b3141c286850b19e509c60b1849f008a10ac14a828704e2236490d8481017a030c14085a10fd9236624f804525ea10ac14a82870986236405e82731ccb33fc0e9901691b310ac26185a108fd22064ab82e70142433446c482b879e0bb2261d06708d509c6022849f04e24bd4215827920560d2400d921b1cb2193c2af8481218a10f4131805b0b4205b42d585a71d7e043480981791cca20ac5748b2706f2130a415ce6b0d4a1c9c24b8689110220aa735cb3f15e22cac26185f716bd399654b8a8f1532130c2fb8aa88a334a7408c83548997173c28c84ca8647141c1914e5b879e0f02214c7290851381e28184d70a56381c043457d99fe15f272cc55d248d39162b18e449caf08442f583da9c8b15840134e05a00e26aa6ffc5070a61376686793370cfd18f6396863c99272ccc58285fd169d321e52d898903f62a62642cc93190e07246424c9383a2072c6494dcb87b23f926d0cf131675146e28d84cc9a13158c08647eb81b61faa67bc0b30182151a59bd1c9166d33d638f8ea299a334046849164808301049784b5d831a2d2e30d8f56967b047c0dd4b078a0e44ca225c44b19392c0601680d11ca92bee03a82f10f492b5e0778546958b30f45af4ab98e221c5434e4aa589f642b427b49eb812e45ca4f2c9eb13c92a560a983a11e6d267e8418dd9133d295e8048aec947f196c33f4a3d8c9e19fa4b4c07905cd259e2028e051c0124e63688a0c9227008c00c813c913b05540864891812a34ba127c0510cee3912120c241049e009a40ec405103620743ff88a71e1d20de8bb8a28902f1c541a48dfe8ea345a45ad46cb94921b3c52842fb85fe0bec65a46c7967e43fc4d643559f9e0d52342c9a3143e2b948cb8b4c869705e47924105820a4e3a0e9c34b03a5194e2fe91cc8c4f440c58744298e561c9451f41d38c4e16bc2d985a10b6a11fc05e8e5103a61a142a887290852147406186230e2a0cdc38b86c70bea1b2c2c08cf50586214c902889d081a446c3298ac68d8f189c2d785b30b4216d423f80bd1ca2074c3428429066e2d042a887290c0e1604429885710b6227445f90570d8e33da342c42915fe11fc28e8e891a721a142fb8b148d0b2a4c3a88ab71ac2440a214cb0f1a7211fc28e8dcb09061a0c2808e89066e2cec2a887290bea1604429885710aa216c44e88ad117e21c467c8e0b127210a43a383f50c5a072406c8685154a1a9c8e68b4b1ac22b42342cda11c960c0c41b86eb0a4e205c48987aa83a7120c341847f0a02159c34289691122259c59e8b5d0aa217d4397858110a6215c42a885b117e21c47058df11c963d14316830303a603647ed46859a7211fc28e8dcb1d120cdc52b8551147a1854342872f19ea160456288531ac2447c59a4a3d9a723a2423f80bd0a3a295c2fa8a3d19ea2a546b08ad2947b1c5c3978a3d247e103456b4a958bea154419b871719ea16044299205113a10343298ac894af372c5808a951ac22c1a51eca3d0e6e295a365c5510bea1604429885b113a33e436386cb19a12a5657d8b17152a2ae458e91de99eb15448f38fd68c4f16842d9847f1a7214743138dcb152d189e2d085b308fe34e428e85af0c4e372c58d46278b4216d42d98d3908fe14746e58e57165a34e423f851d1b962cac69c847f0a3a372c06180bd0c463a243138d61199f45ac59446279b961c543138cf319ea2ca43648ccf0586481488d91bf0d4e2c8a72bc5a10b6611fc69c851d1b9616bc1be4b2f963a2cba728c1230262009a664c1c91991310e0768c428a670d242994e4f839249a2726c1ef26d1392e39791ac8aa71c7c2a94e3380ea4bb2717c0d300c9387e28392b09af300846bc408b87ae022a387c7130e1d35062508d409c3313549c54deb89224d8a63bc70718ed378e0778b42842b0f6410a4ddb8bda442230bc5df0c2d375e1d5931a9ba700ac96e4dcd832e4aaa6b9c01f1ae52c363a28b0c9b97178478546ef83661bba379c1a70de50eb635c83ac9b77038c980432381ae0c8a3a9c1f10ea536d61e89260820f0d240834d8d8e5246a26bcc01524511c3e2b0870e9ae7004c7504c9d8bc63272586c7251619359e1a391d89a83144473647bb8f76495269dcd39217613ea695d33f0565344606f85928ba7126474243738ba60dca666c04d1b19332606593209957074496d47e58f6a1f949b08ed281070b240414ca98a1e4b1a208c1e71f09102620484110ec90c461888efc8f53076c3d44c778e1a1c5434b4c698bd214e422b84f698cf38146c745c38c5a170c29184b92675317e22e91469017202c1b64c598bfa476c7b28d8a98af129c85a423984fa08e262ac2bf078d))) (q (q (ReplayFast.packedGroup 6 0x2cf45ae806d0426273c260814b102e443c1ef926c902f205c5878b371675205e36f8d0a84270e8491081f30e3a255c34f87f318a2115c8e38817098208ec12b867902961c4c386927b071e09d410984e903ce472c0864213a586084c99d84f9016e02625aec6a515322a4c55186df1d212cf61bc922103e61a7c5858b390bfa3a5c1288681087a35b252ec1f312ae46c476b8e350a3e0314185869f0e7e09e432d89570742278c1568aeb1d69281e7488ad893530954972481d9c062832207d197134d0de62d481f306f209447578e970d4a0e5e55186d313910de62d481f306f20e5c79581211bf10de61d0815303e61a7c33d926d07be3abc2d3865d0e2a1a048e387410e3a255c2078ebf004e20741bc86a515322aa48e98a9686f32d5459383791b4d20760f9869f0cf61c5478b82750742054c93683df1d5e169c38e89570bc6404c5ae8fff018a17cc0348da7056a281c07580e10812490c59e8a5d021e26a440e86a5190d103e1ef869f0d021c743a2895700ce013c23082b502ee07c47d5840f1ad21dd45488da115521a945aa4da19b1e342c6d388ad1b4217dc4398a97247a2af2757c71d0cb611ec91a8eae9d6b095c12280269d5f255c34f90a3238e095c0134ea38d3e1a02750c65d0cbe049a74bcb510da6279a74ac65b1fb1390e03683a105690e5e34f91c712ae0e5c19e82551a4619ec1af865d024e4a1a575c42b0cf110c619e843093532bac8cb89a89c071b445134df992ae1a7c6c3c68108a23c6a6c2c9570d3e49cc22e81850cf2197c7284a7f9d7a13e252eca7f0d4a29726b4c0b70182086a684c6071b0d19ae3358836966f17f42a68df91ec63614087813f2099177e2ef8764941717f45054b19966e2c6209ac0b30269341638f85550e31319e7a088ba943b1d0c565413b87f20fec06241278276049a312c62503d2176a436c7250bee282a3d1c6a715511e266c7870fa30e22b2372c1ef01890e2e2d4800a83e707cc353916d0b520e2a335ceff207511ce353916c871707cc350838b0e8a002c58586a11a0a229442384730b662ba21c5c1f30d4e0e2c8b64617868a0fc48ac91a088e719ac6ac438b8e7e09e41d089e312ae11cc34f806d0dca0ac20f9c1f30b4e1d141c5886c824f049c013438b8e7e2c145a782790742185c59183450715185e582878904f2185c4d181f312ae1a7c38787a3143e36ac2d78ae486eb0fc41ba47a38e7e09e41d089e30e420fac3d1438b8c0e15441c5838f07be04fc6fc49e3869249e230bc6170e8a21b600587898b6e07ca373cf6d2195185e13c8b050e7e07cc1d085b7153a341445288a3108e1b9c59185af0c2e2b947e18ac68dcf2d3c1a290408c2f09e40f989570d3e1c3c30b83d1106e438c0c583f91ad23ab20f9c1f3166506260c48d0883e71d14373800b03e61e242d48b048f130d143c492a3169e0f7c838478982f2062c50e8b228dcf07cc13c89570d3e0e843c48b050dce48cc6d2820d1572147c05c4789874209e434f8b4f0e7e17f43c48da70dba0f7c43646e784f2255c0a992bd0252019c0bb46e5848236020f9c1f3166507e61f8839b233d07ce4d1874518ce002c5a28e97070a1c9c5a789a313c61b64244895312aa380c74a81f303f21e2450586e70dca390a701ce951c053a5e4d18c670e8a3a5c0054c678742467c1ef83f114f22d3c6338d7a9d2f16cc1cc43558a9a04641aa856c9d2b16a464943eb84a60faa748c5fd0f110e664d18ae5232e287a123c3d9067a4a541cc824706b51ede3db812121793a061d889dc9cf70cfc1d38f5c836f17c40db4e5d9aee289a694c0970be207024eec7731fb921662f889dc8727455c1c945c990b21722173c13305cd33861938e5c98db02d46944c6b98da135c26a8c6a98db33842708c6c9cf308ec7354e779eb235dc11d810f1cd73db486d846e99a70f746694e6583ce484a730c3331cc136a619f83ab1eb9340e1fa88710e523bba678c54d0e66194438141b7812e3db482a922b036e070a4eec3dd012e48ac0e184b913b933a61ea832d1b9605ac20f4cd3812e0baa665c6cf154532c60708334953f0eac69e4a9187a240e2222ca91088a2a7a656c3d11e7131961d88414967b061c59e4c459e3a3c8415f8e4484db034c136421987520f4c3b98219083130fe2f48f2c91af0ec41554269827209a438b92e691031534381485f8bc23cfa41bc3d120e511be1ee846e9057073c100469b809e217a34ac5551a05186e1df871885cf3d6c1f68fe706863dec7ad87171bb6432a148c13304e70ea46e5418588ba17b484641818e1a19f20a4c3491529028626b888e808309c405081811a7211fc252851d00821c7c38d87590ebe13dc76e8c450b7901060c0847f0a3a34e4252806704e6028403c802705221a5434d8271052a01040a4818505ce05c473285bd26761d5c93a875b07b50b9e69c869b094a09c414a8edd09ee1d6c2f687570b7906160c2818d9d823b720c2c211200217ac3ae81be8303019c13980a100f2009c13b80690d2a1a6c138847d018a061417391390abe1d84385875f0b4e06040c642e780f2010408f875f0b4e063676e8d1f09ed0616033827308fa028403c806904ee03140138d4f0abe2d7430d81850bc63b72050c27304ee0a34034806705221a6414a82871cd611fc4408027018a02846a7818d0c36) (ReplayFast.packedGroup 6 0x273a0c2c23704d206121afd2bb0042482a134cda91b0108de34f8957008608dc0c2425f8eba0b92125c6d114c908de12a823707560d7c09084c0827304e413492e704be092a505c6df19a1281e8798a26846f1c541a083431fe608da342d0f515d906963a58e13114a0c643e481a505d90fb6129812f07d9167655e86d1165111560a389ce830b010c0c2868508aa281c2ce915b25863582503c6850086115422c897387d6010a22ac68500861a7c22a897319fa1fca4b9c455103906860bc81a088ab1a14021897318a211524fecd59132525ce0f987a320de295c08c8e048f4728d43688a508d0b010c2d986848c9715344c9445583e627f20c2c64b008625cc34f87f308aa07cc5038185021e1e8c8378cfc940f192c02189730d3e1fcc22a81f319fa27f686b89c7938e1b4c4bc49c788261b4c08c906f137525ce22a89ce8ccf293451b464b9b021156021864b0cce1152325c04312e6192a336c3d5065a3a02325c4550086192c333cc4f1b764432325c64b0b66010a325c64b0b52010a325c52303e60e64214864b143628445058a2a8c9707cc33644558086271c2d6804313fa31444e389fd0a4607cc021859d085211542f690ef220a07cc3a588a5115a1ffc439864b140e1b3c3338d9b14a1281e599907b134527f64fe89c78086281c4e34a89a42215aa526d1971301281e628868493fb010c86589d188b2313a4e3c043219612ac62749b3956e1b4458749738a72432a342c1f30e8a43bc342866d8cda1b3c8708a5091df0bcc82147a995ea2c6212cc259025e0182353c97313a2465c4d946a5a1c227f22ccc50d0f5110c636986d7148d084e0268026824f0ec42cc40438e8a255c34f80430426002c21888ef0e562a2491d910f1a461c5432e843d070e043c093912f151d10c602187450016084c0f989570d3e1a9452689c72476443c69187150cba10f41c38d01021e049c452906b15d1084e021869f042610c48b686a704a2281c340470387ba493a353c3970863010c35286a7168a084c34f89c704a21a0422e88168427010c34f8a890e0645b42188a8f04a21a0421e8c6913122ae418c832d14b6010c8b682510d3e1a0421e8c69131223bc3958e1320de07c40878f6d04252ae61ee8ab898d323bc19c8c688e072a24021869f0d4e1a945a28a232476094488786810c9e197421e870298d304647e8470383e6293419c872b15d2255c20787030e9615342a788a516162c9c42385e50ae6043c5ab809119592ae623782ed012249c2544c397138f1a940218e9691df07cc518440f881e2ba2021c8ef028e010c8b6424b849633fa4e2c5591a350a4614889c50da2271a148c6d30db22a22021c0430b5e0a42477c9cf0d3e010c6c0865b22550a4614881470d3e0a44021865b2256273a2cbc2550b2d21fe12a92be85231a9c0f98a49166636041488a791a0222bc41088a50ffe0b144a989551b52287c7ac8d770476043c3c489a3100739ac86547899a0222bc41088ad10e61cac6bd81fb07c20f8c70986330a5214943bb429180861a9c19681f314921cac1488a1f0e960ce445288a30ffe201c43f83b10d3e0ad4156826306da0f7c0b884148087010c0a387890476010c0f98cfd0ffb43843d1d1e914a11e2674a804288e71ff44038d5a857304644014043808607cc3a2916d05721a9c5a78b0515ca29244aa89531b020b142398a7907ca33443d18da688e70f5419687891d022cca0c4c3390e5634048cb90e11bda22bc4d1823b021e208473590c88087062423980431b020b140f98745057229244aa89531a02228c6838e7b14f2334487287a38dc63404457882119a214347cb853d039e37da39ec43f158d010e02181898f462d3a021cd81058a15fc23980430312363c45288a3115e1ffc6838807104229e48728cd10a1a3e5c29e81cf01ae0bdc19087f90f6a1cf447888ef0eed1cf66bb92551e6106260f98a4880870f3c39e81f312ae1a7c1d8832d13ba2ccc50f8a4915ca0ce46c788a3232e341c40389a3041e105467983df1a1645847e3912d0dba098c09f8b2308f62ae415982ad0312156c0214b5d9a86495259ec16b02de106259bd16303892bae32d842b201529760138f110ab90dde15a8377055d281e22e8213902e1a941094817a01a2d42218ca050d4a288a1f5cc4f139d084e59b8aa283e7084c2d981f286f3156475a41f386f207cc3528aa915461b7c54982131d2216bc54c41f394ba084c0f98b5107d6117480643eb94ba07cc75182511d2d0de62d0821383e6084c1bc8a070d4a10c41f581f30426116c22b881d12ae1a7c12a881687d707cc1098379140e1a942188c4f07d6084c513857b8da626da1f5c9570d3e09541f58f2b024215ea218c9570d3e10c45024a0792ae1a7c2188a22902f3cac33d81211e21062608f818886f307cc1bc91b10d3e1cfc13c851f1c82255c8fb8df486f307cc34f865b06f22bac93b422f8bd6205a109ca5d06f207cc109822f15d21a945478b3d14ad08be1178b550d4a16dc554422f940e16dc1174b3da58631a2117c6a5152608bc5514b378da22a2a117c1f30d3e1b4c11789c8940f2c2c0f9869f1d2e08be128822f0d01205e3b98d64842729741bc821315c22bcc576913f140d084e52e81f304262d545ad86a5155227bc3688c5115a9084e1d0837914ba48840f989570d3e)) (q (ReplayFast.packedGroup 6 0x5fc4c5437986de0de42d0811286df375c49c804302260dbc2d08d01114a211c45187450fee08ec52b86d1079a196c33f843d214a0da455e43cd8e8a205c32a91a506d2153c55e436f822616841258d01114a1ffc021887d0da21b3c8cc8a0906721fdc6bb8039021e04543678921124624940ca8d01115a21cc452885b11461cac0c48abb0a9e1dfc32b86590d861dec77687c11afe05ea1b4c71d0eea2a4210ac1330429044e08981a184d2061612a8a9e82ff0f34030810f025e04842b981399e224542089c1130af6061408981a1028e010c1b78a0e8227044c0c281a10272010c3fb823b02fe104c851919706d105fe0bf9197028e0da6395874911462144455888313260da44d3417f828e33f2089c113027205fc0ca86290e56010c3a488af1042228c68388f3142223d45158cd121ca1b843718f970a7a183c1d5c0d71cf90dbe395874911462144455888314220da4511417f822608440bf813906de1cac0218749114a1ffc6bb810f115e208473b85e910b6211c36983d1207627644ed85c50c0e27ba1b7c17f03421cac09c80430e9222943ff88af104239dc209417f830a04e402189cf0e561d2445788211146341c16281470da2256c56a4113834204e4021836f07560f8c2bd84d3058a1cac3a488ad10e6229442387c911e625fc50d8a11141e23d40fd8d8b1b3235647828e130c66340c28285ff0076044c1f080db015e22d43e1817f1ded0f8e1d5836f0342061409c8043138e1cac3a488a511461f2468582c50e56201c19c8371028e31442078655234a0f8c8cb864a87c726445708789151d0eae1b781a100860eac08b8a1b1422283c2a68f0c87570dbc395813900861d244578821114a1ffc73b811686df06841b7837992721b4452b9197131d0dbe1b7893884cb193c2b48d9a834316bc0d081850e5604e40218749115a21cc45287c9127217b422e826512fe286c5088d8b0bea28542aa885f021e0d2a132c93908ba4cc409682652116155c1bc434b9b160d2c88341a18b5e1cac09c80430e9222943ff8d77021e06143fb823b21160eac02187f70e561d2445287ff1aee00e4451880706720dc44578821115a21cc3e486d30da226cc4c78ac30282362c8988d7b03f617cc2fd85f507c218cc55e80db217e22d40d043ab8e56010c3a488a50ffe35dc08781850fee08ec845836f8e56010c3a488a50ffe35dc08788ad10e6216c36889cf13662b0c4948189157a15448f18cf8830b0eac1b786cf030a1a9a1d5d0ef0e5604e40218749115e208445287ff0fee35dc11d810f100636021b7c5af1b0243bc395813900861d2445288a3100e0ce41b882c50f920eac2d9916d21ee0e1c87c414187c605041b743ab8e561d2445287ff115e208473b90c8870f3be43c44139938204e4537425984b60964030810f024215cc21e86f68273441409c872b00861d1c4528387108e29ac6cc810f07550e1e09983868b87117442f4387842a1b4c4de88d5057711746228557138a429a10ac2bb1fd2096c10a8387226e118c92243ab8756372a09cc139008643ec2b78a010e561d1c45287ff1aee3d64087823b2116092a2cbc3df151115be500872b0e9222943ff8985254229aa09cd0fb0b2e04e22a5ceb5214504e609c90fb0086152c2b789c104223db4125456f8e561d1c45188511156220c45288470ffe043c094811f1aee27e4471854d1e2215bc21e83690cf21ac44ff454b8b5e29aa09cc139008643ec2a58a67022e29b4395874711462144455888306d2051c53a454b808604e4535824b14de153478689c0827343ec096854b04961174845813904761a922a5c0430e561d1c4568873114a216c096824b08ba422c132813910be08ec2a590e113f627e42fa85c29acb155492890be94671b3c5194d2388a2327268dc23b021e422a2a9c65b0aa5342e4a68ef911a1282e82a925718f127364ef923d139926f636989bc92b743946688a0b1f2e14f437086e3039e25744ad8df699fb2bcc5058ae8940f281c8b28a2a93831b4c4e04cad99f60aaa1b4c54d0e560da2183c30705010da632a90690d120da48634137857e40ca092c5ef0cfe4a5c7aa865d026e0492622cf2926623a84845421587b23fe437b867f0e2a085257acfdf18891fb606d8dfe81070324041401d803a1fb24afc48915e9080e06c820285cf0f4c173413992be04e2590c0231af104161c081048aaf155c6ed439f85e62c8218ac39f0629321e93f92c08ea717cc3a94309819a0c223dcc0d30f711bb628f86ec98d303e475c4b0785ee2c1a103c0d1040d21960ea88648fdb005c3f64b1981ae4dba006c1cf00192bd6248930a87930f249074ab981a638b2101c1cf04052ade90692b285773fa415d46f79fd21bda544d31f263121fe90690d885cf0e9c43f82e692e736a44b9432f811e0cba532c47b2489293613b83270559014e048805292e74ccc6c0485984a6013c1b1435f875649141af47f3887a21620c4c5e5207632b40f880910c5e17cc6224185968e29e45728189143d010e0f981850d9607cc0c28a5100861b443698a3518a226ea0c2c1850fe636046eb90ef1b02432c04b872b0e9643848e788af0476043c41091251cd644123f9c043030a1cac34f89730fe608ec8708cfc92e7010c4ab84c1004616cc4b98a571af21d2c21e88a5108e16a45444237865a) (ReplayFast.packedGroup 6 0x19b4160915284330ea41e982d51fd605b438883ae826304c41d3822d04320df495b8d4d05620d044b98aee845b16f41d6826882630e9c1e981311fce0fb41af812f0cda08b41c189ce845b0de41c3413187fe0d3c116825506f204c21c3c34f045a0ffc098424b8d1e1fba116c24b045a0b061d483d305820ea43a283d305320e1a116c3a907a60df47f08eb3068208b44b982b505620cac140438793ba16f21c1c451206d08b61258379070630fc11689ce87071d142de437d84aa09a21bcc74512e61af216bc2d71b590dc62888ad6800b00b4015800486df0acc577841686d30344102434b9622105a16ac3d305420b060b6836285771474714412d825a0aec248848b18690aee61c848d19c90a465898b2b0c0e2d7a12dcdaf102202620c2c21f073e4c12099c133030909668a18aa8849704bc2dc86cf169a3d44116c3a904b634f2097c12f0b7908562938ad2837f043c6be41a595ae453c20f41898bfa26ba0c2caff1682181c1be41339aaa0e0c1be4131944e2a045ac812f875a0ea43b88ce91b0104b66768c37091e338a095c5e51e110486845933108ba17b489b9173009215f419d8099016e038c2688d60822715546b2842d0bb504467be8661249901860308a51025a0444098812b00c2010c8f483d9202206942148121025e1d2437b88a5087a211c51b8d591475044603081310222260451b8a3b1b5627da088c113022204c40308211008647a47b6810f146e29548938a3a826316bc089412d8b4e044a091d33121163ca409181311e21044e03080430222044c09591e902660f640d2810f024204bc37b843d0e9a22944238573146d044e0308a45030a01844fb804300c204440898a2f0cce1d344578821114a1ffc51b812d13ed061603091e8825b3c348aa8701021e39e41a8411380c20444095933108ba17b402186d3025a27d44dc833b0226043c091813122f23c44116412d80c204ac8f4804300c21d344568873114a1f24088933108ba16842f6833b025a0614089810f024604c40c48f1113e24a6c794411382264a5a0c4c729266217b40878123026215dc7888f29047645f44bd81fb0696340c4f9418580c228ba096c45d0bda04b49159055226e217c8fe412b80c21b2a088d01100c304ac0c2812b022201843958043144e0ce40c482150fee1d246cf823b114a043c84587ff08264a844d5418980c2289c088818902560854540872b00861d2445788211146201c68388a510b60ce46cf810f0fee08ec84585eb042225941e8903b037e024c0bc81871e2219fc8f689ef082610f42a78eed07ca4594798853d20b6344c08a8077080a0bdc84f42158222273a0c4c189030a04aa099d33102660aea0c4c061022204ac513872b00861d2419c8d9f021e22943ff8f590476045c0c488ad10e6085436c82d30496422c4d592a122622b7a125c04305aa44c44c6421593be25dc8cb81fb13a6422c2d989cd052106264df8983232e29a48458a6282573604088cda9022204ac030872b0086289c19c8189042a335c6cf421586721cac0218d9f1a3643820c4c061144e0ce4095872b00862a046cf8cd70b6626ac2d78a2700860ce439587491146201c1b888a50f920b148b68387167504466d4872b00861d2445287ff00c2289c0c485af00860184513872b0e9222943ff8111031306249508a568313018409589aa82230444030812b0b662b3c4d58b3b0e56010c3a488ad10e607ec91e8aa282570184395804302221d2445288af0ffe208409581891cee289c7b68173242d0626088872b00861d24452818900c21ffc0958e570c5222bc41088a31a0e06544b0896316b6062c1f2916521ca14f459484050a1a035c17b860b1cf906266eb90cb031201840218745144e1fdc11d8215079a0da459442158b42295a0c4d0cb042a018459d872b00861d2445287ff025622b443988470496289c3fb823b079a096457b893b031109662a683791ab1092e39580430e92229442382588257043c0958e5c842b04440308a570e56010c3a488ad10e6228c683812d0b6608541ee9263008626cc59d82c10312357c594421595822b448ed8ab482ff422c22e833b022709742be411195020186088818502fe018408985a10da6271c4db417f8226169c030811682233604030c061079e092c10a8043022605fc12585a106de1cac3a488a31a0e04442bf83e3028e281a1f1c72b0e9222bc41088a3100e341c45287ff1aee4a8408a88d1135e0f9429e896722ca3cc437183e2822315fc4c8872b0e9222bc41088a3100e341c45287ff125e2bcc50783e50a7a259c8b28f310dc604441f1c6e1213d0f362a78d5d06f3366c21e8a3c86df0184089824b0b4e0f3c2f88f090e8a1dd21b0cfd5214a043c3f9424b86c236a4125872b00861d2445287ff21f24a8487743618226168487a424b80c205fc6eb80430e561d244578821114a1ffc73b90ee82ff2704030817f079e43ec10acfe9034a04bc09086f708a20d7a0d2c25b06c2069438a8564834b096c7f4836108721c5488e417f9382044c02185a10ade044c030804302fe025c1e782112156043c2d08a6b23e61cac3a488a5108e3f54538417f8e8a018487d85f1079e1dd478440618226169c4e7824b1a022294423872b079e0dbc1bc90c904b6085436883cd02fe07ec0d2810f00c105fe0bf8aaa879b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c496b8577077a0cb47fa457793d215be1968c648a930ef47fa453d8252024a260c6652195116e030804308b50d5611e833906a9116e22d86650ea1118e33290fd232e2bb222dc6cf034227a470088a50ffe199451389ab08b61b2c9508aed0e4a2cec2d0832d07622c3c2fe90710a920f7c8f0445b8cda27a2093c3b100da0cb41ea82e5024e32b222cc97f142a283c50d8fd51396065c7a2445587be11361a28a94887704641ab86711b2110be04890ca881f04ac50f43eb9226120a0dbc3dd036d07161b581c48473198c11c4383a4062cda1a3c1a11ce90bfe181859885d7036469341c585fe1f920abc6d515a904ae36a8a0c824b0bdc3c140499de23d1200dc01b0091044e1eb903881231154029408b8e1a278c7884053868e014c4e783dd0116116493181248117273c0298c4f068e022c4e7932700a61304010845b089a10f40218b570389014e04883470226022c02982eb022d014e048804300a62c343a688ad10e622ac441840f02ad014e3a280910226010c3a688a5108e0d1c6b9808b068a1dd40d089cf07ba04ac40e8a5722aa043c2e2843d0cfe1a0432f865d1e2e2d5c14a8052812316bc04842eb868a35cc092846308a6099432f82bf24d507160e2874c82970f441a28187023e052c687810c846f033c70341c5914a211c11b409182260d1c6b989cf0bd6022c10882eb0cfe197c32e81c50122047c01342eb8b4e2c340218749114a211c21e823682af2b5456791a31599024634083d101221f7417582ed077a0a940ab41c587a20f6c0e2818701223c421a3c347070611641f543838706044c02183470e3a10bc56a8817139e1d143ba874d1146341c21d85e11e0d10ee56786df15864bac55e442f8706010c3a688ad10e60d1c2d0840f8da2170c4d98aa30ca62cea1cece5110bd0e0e2d783478342010c52b881d0aca381211bca571ab226ca089c113011608dc35d839b26460ad2089c2370225055e33f8681051e055a11cc3470471044e0898383085e273a1c1c1130116273c1ea82ed07e20e6c20e84151a221bbc94b411382261d141c185bc87270bd455c438381160d141f88d6a8227022c1ce811301161c74340867f0e2a1c3432f877307960fc42998383081e0e4c14984168227022c089839d87ae0e72089c7730116044c4e7439d873a27721c1c34507961fa48d0838325c5044e1cd83d505da344420f408b8f4614f44e780610116044c217cec7265a0494229846304ca0afc6204265a40a17bc67f80270af21c0a089c72b0342010c3a488a5108e207483a81a1103a295c2e2843d04ca19fa045c9cf0a7a01842b785e501160f740c58577087619fc34d811308ce10bc643456f8a7a15bc03045c594ae42942ce45c38da22d6a2bbc5e5164239bc0c5843b0cfe116c2268ff315ea2a2490282bf03de0fcc85b456f8e3a08ba2b2c1191fa643c43a3453d80c2273c8928c41028e0cb476e8cfb11ad13667068e8a888b07a40624439895a16f21c9c393205d10de3b281c504221dd2207c7730bbd0fb60ec87ba87c71ca462943d98166481a1e9d15f03250f3655786d913a90f1e4dd86d9146904862e18120875f17c44f543ad8a6e34d21d3c9b109f90e7e18c919087130a1c1c4439584aa11121c8c4d91d350e161e3836f0de90e0e05f82c306df0f040f383c68503030c140436381de3b1488a833486bb1dd467a435b936a1b5c4f04359895e0b9a1a1cd69229d0d068bf84fc867b20bc0964307818645c2174caf3227e2bb2139c7310ed6202c45e425584aa09cc57342e7856a0c1c1584273887e110c56442558882110c55842538bd21dba126c0bf01660cd2121d1f91ac60aca0d2ce091649057e36b8b4c825f2c7430a8b2f0bea2c5a009c12f002605b4799412f9b02004c0b6827280270cfc50c8012825b1cf4572404995ba10fc55f401b8882110c55540138026169c0974013825e16ac009838500260f4c4d48d8080270b9c00d83a707a6004c09682e91e9e0694121836306ba0e7c27c804907a60e9c1ae83411e6609cc35e815e834b3d3c2888d21034a151c3ad80e309f9090e7a783a707a60ebc12a824d0486094c35e8e0f02bf057c1b742e98036004c19e812d80fa01e446e82e91f89004e173801b074e0f4c1b88013025a0d8c1ae8de506860e7c27c84331ef504b600d82e706e2004c19e812c8027004c03c807f11ba13e47f48e0e825b3d3c195832d23ae04b412a82531c1e13e467b8e66825b3d3c1d383d31fc204b41cf8a7e867b04bc1d383d3067a0d6c121825307590cf6097847b07da4912096c3a707a60d8c1d7838306561af41ac401b825a0e9c19e812f0e821c847618395256e0f4c12183912056006c1d64391825e09e41c8412d825a16ac09743ad8e424d0421b92ba825b08dc09643599fc20ac41a08280825b14fc1d382e706b20eb4799916d08ca1af409643ad874e0ebc12a86bd1a560acc18983ac875f0e9c7f082ab06822bbc1d6c16b08290d667f383a7025e0f4c1ac836306ba094c53243599fce04bc39083ad009a0d6412187b6875b0e9c1d4c2b50d220aaa1cfc85924910e1e844853e86fb1a2c9a043799b7a49521afc02308d50b562888546825f0b9c097425984b22a8a160c5ed09f909a69c98db1019231ba116c04f08d5086634c8fa482633374646836b198104be0988219025e) (ReplayFast.packedGroup 6 0x10e426d8cbd21aa065404183ac8873021c16483ad877a32d21a5c50b1a9632f21a4d09118f509b60778cb705ee03a461980e318c200ac03880ed1932031c4a18cc1041314340e78e1c82cf30cc65f848d1d6232ea0aecba30ec905567229239004d05261288090821b1a7428f8e3e81170f3c128810d0d021c743b284f5075a178c7e58c4902aa1184887870d09a60b1404591350291022e02180610742022c146856e82ab0f5419683ac821b09440a382090e1a197c08683d5221a0cb47e580951e2214cc1d8878902e20d2a086c147041219d432e8c51021a178c93e410d828e082433a865d18a204343b1927c821b043462486b90293051c0c38ac50abe2cfa086c251079e3f2c104865f0e1a1c5438981470292443419680951e22043429983b10695052638e815d079e1d942f182511f960cbc67a8c4904121c3438a864f0e261a7c0c38147034201840b382e505da0254788810d029201840aa80f306ca1bc409d8d69077a0d24087816f071e1d3413188a51156211c441826d05d215b47ea86fb0d124554509426d991e321461d8cb304da33620b3c2a5051e36920aec14718a2082432e8482821b0aa414a89e300c23bec3c48c41077a059c0ae810c8413094433f871d04120f3c1d643afa23228a21d6c76509ea0bb2104c2510cfe1144794911d0d721c741938209075e02f406083ad087248149a043ad8e3a0eb41708d14875f094433f845118a2051c240420998a2051c7a74187a44a0ebc0c38f6d07ba34a407e807b0e3a0824298845124560efc4d84209830e3db41ee8d2901fa01ec33b858b1e22082233bc3dd030e062c69443afa44a0f740c38d2900f63db407e870d223a0944104c67f08a20afc013418784121e140b5825107ba17c404b81c319a60afc0c38a0a84131eec10482110be24cac04b83dd0d76047c0c381c2841308442f8932b0f7608241d78cd308de0c1473343af812e17c41ee86770a6247541d747bb88a21974889439f83f620843e88407073e45223dbc0d11cf91da621184db0fc23d7c04246d981a23844713466b865a045a333c48925e5160e529857714910eae2df861c872f03dc1c6c5c110c90dd611d8b1e84b309641ba8043154d0cde1698406856f1c7452e4259955245b415b8a5b071a262438e822f04b20e344c48251022d09661ba8aa7056e296c70088ab110622944238725066e193c32d8aa104b21a1a19bc38d13120dd455380911e5219fc547843d0ae642940878a97041e40ea15bc375154e0e344c48919066e45b41d583df07ca28c41a283d1106e0f04951818703060adc0488397057a0afc2c5853714150ade1c6898907be0f9451883452546061c41b8a9707a20f0438e8375154e2464114839704ba3c4472c82b715250eae1c683370c520dd45538e01115e208448b8915101a22dc4b3840305ee14340e783aa866f0dd41ff877515322a9c70088af104222943ff838d131245b40d08a050b06199c1a883570e020cdc08783d10cd63c8c54b466786ea2a9c1c689890476364c048458387fe0dd40308aa6871b1edc1ba8aa7071a10bc54586d50db22a7412889c8871b0dd45538583151e15941ba8aa70b0607cc1c68a308b070dd45538043032a332c54e8375154e0484087917907d308ec091438d951e04641ba906f154d0dd68b683b70cce1cec1c68a5b0ee20dd21c6c6670b722a6455485ab152617f439787bb07be1cec1db8917122a0f9c1f48345071a04fc2da8a8f0a9a160c3b4885310aa211c4388d590c5e18b489184df25511eee2d58aa90b722a645498df1117a21542fe872f0b6a4a7c547466794621eec55483190cce296c0d08a050f8616ac54985b90bfa2a623e1caa907ca0ce41db836d1a1a098c11d86b90559199e0d083b70ee216ac1e5841713ba107c1ef8a99041e199c2da8a8e8f770e5c12887ba8dc31ce437047bb94621eec1db92c504b21bc41968cd88f7706845028aa90e62296c1f291bb207a08ec962825886db1cc41b6922f1b051ede0d08a048f53211c3ff843a8f470974544453184ba09240134005800a395213ec0d90a61069653c89a303f62cca09bcd6704fa04da097c12f0aee06943d48b088f130ec47b0477f9a723fc490d84f68ef71dcc62447418d1a3e9239ec50309aa227a395c51d24a635146f94703904642e237bc03100be4be40688c9a834b1ea40d246efa4be40ba1afc01506bd014e62680528dc7422c02946e18d5a1d5a361c2bf240108e615f82388d7748ec013825d1b0d18f6389911b19fd185e88680950e3a1d042998f11068a400c30b455f96be2cac5a986c70c790d261a4855e8d4f048c0484671898e19c2352cc77243619e2083c73b0d5a4204833865b0e3609e4083842b1d6919c62b08c9d0bc63d242ea4341868214fa18ac34507e20f2c18a466d865a27921bac34507e2413c1ba4667952628145548f9d1311198e6338e4a8cc334e469d84fc8cb310b404946578a4e3bca10acb3f042a2a9a329c27921b9192e0cb8e0a82231c7c2aa8111231e359c72841118e3e155420683450221185689e8a268abf157c44e44418886110452f460f8cca4412305c07d12d1177e71c8064812711ac11680928b8b15dc03045c382e205b47b6456f9872136463843e38bfa0f8a2a4c32d0a9215ba2ccc0db01a630da2bbc45b041e116c26089e9012e)) (q (ReplayFast.packedGroup 6 0x1c4438b8167010632fc0638bdf0ade30cc02a86f71d561e3c63080e1011a32dc30d901f196a32f42818afa8adf0654104c9431976000c2c483471932146c0b38083197e031c07380dd196e31842708e8d0f3a1e7c3ec88431c3e331464882088a3707340e58cb909c70414644424b833a092a265ce4f19290d1e2658cbb016202dc05a8fa7196e02cc7748c6101ca30cc0418cbf068e134c26b8cbd085a41b21a3c1671ba61e343cc802b00061c4438b80c701622f7c7e09083010a0b141d68ca5032a3254028834703364814229833f122631ea265c0b1016e02d47d38cb701663ba463080e51866000c388871702ce020c65f80c717be13842658c951d563f040cd82c505a231ec65280ff009a33341a384210cca412a265c0b3016a02dc7748c61010632fc27080b11f4e32dc0728c330b120eb44478797104618ec1ec8373087316fc21c43ad80061c54388871717be0b241d64439a17232f21d6c61b19690df661981671c4d0d2e0ca81a102790d262818cbc84db020c2718cbe849709b463d42138dea325209ac16d18f503c664a9095197902a61ef8401163210544804003800602dc5ef82130152318406e80e1056502a605b8003128632ec2c48167010632fc06384e101e232dc0738c33015208cc66281351a4908ce283852c826b32ec0418cbf09c202040018167018e2f7c7648233197a140c2958629026908ce2e784cb1a5e0f62078c003128632ec0418cbf09c202045ef80b70b12059c18c8259095230cc07883490c7634cc1198507197a331496185cf1d91084e2c484a704963dca001c083197e02dc05980b519821414001862b193203947748c3318c2084c1a4c167010632fc0638f871ba5084e00180b3016a02dc0418cbf198218ac64c8ee918c2134c26b918d197902a641f806b82ce0c22001c083197e3304282800300d632f421980a918c203740708c33196e0bdc1be8cc5107e146c3c784eb075902a66608083197e14140b380a90f361e7c3c7884306fa32dc073834a81533304001806b197a10cc05880a91866039c0728cb719320bdc1788cc5196a146c2698d4f210642442f18ca518f64ba4114821286131e3c6e940a980d632f40548083197e14140b380c7016e0d243c5879510c6210c29584d309c2354c1848cba8693059c6e9406b810632fc282816700d620fc41e878f10621e641a48cb701c2039c1a58c608693059c0418cbf17be0bd417b82f11972331465a856f18c2135c8418ca5045210e465d80511ba630cc07285870692326221cd0b90b8210e22c3c0b7016210ac24f802709023514349922c8adf059c06e8e2f18650eb697c8cba80d7059c0418cbf018e14ac26b8c6101c24d6c65b4003810632fc660850500d6318406e80e101be32dc1be8c331932020c65f8167018e015441f883b0f1e0034001805e86fb059c041935b197d01ae0418cbf198214140b380c7016e01c40358c8900ae076443a87ab107621ac29584d309c2135c65d8cbd1aa60c262df8ff70c2101ae0418cbf198214140b380c7016e02d4058806b193203947348c33196e00ac02f879510864d6a035c071010632fc660850502ce02d4184857f06fa003402a80011866039c65b806b197a08dc16282d10592329477e8cb480d70154619806b1a710df60b38083197e031c05b883b0a5613842e88cba861333040e78071010632fc2828167018e0df443a8867107616fc29584d309ae0c221bec16700aa30cc03585911219059e2448083197e02dc5ef8167198612442458c331976039c06e80e5085617444a18cb718c23264240857f0b22161c660862b039e322402b837d05ea0bdc1788cb9198a32d41dc8ec886fb020c65f850500e2031c3c1886709a6135c2df83099aa632f20b3c489010632fc05b8309093a1d0434685910b12059c7a78c891982039c06e80e518d6318c02b8cb718c232641d68797001a0bc437c8cb48613020c65f80c7016e2f7c662856f1982162c65d8eb108561744341837d0afe164464481d9061232dc07080eb18c23264315865f18f6013c2c6465f833a3704948458d81624812184c0b10612318402592048613020c65f8cc51982076402b8507018e01c417f8cb907720c2465a458b8ade33040418cbf0a0e031c2468c3301ce03740728cb718c2326427083ad0c5647c22b7c083197e141c24480c712864bcc65d8cbd091a01dc26a8c3302e2039c06e8163193232dc6308c89075a0bdc02b81cb1bb9157e0b18c888a67020c65f80b709a6135c8fa8cbc875b420c1508ca48107038c0748c611866020c745426d832a066464a80fd2141020e0418cc501d203bc25083ad197a09b466085890e820aca1d6c0ef01d2020c66284a1086642d4159426d81da32640418cc504da031c0778cb701c631840748c330f221f643c580550b9a0bd41788cb9196a0eb40ff819908730ef464a43ad81de32dc0748c3301c6318418d84dd09b109b60e781cd0396330465c8c890b1a3932104ce5f1971020e1048cc104da32ec0778cb705ee03a4619805501c6318401580ed193216242508d39197a142c26d88a9192a020c745420981de32dc17b80e91866038c630802b00e203b464c80c704110d2e6e98c3281071e343cc878b04da32ec0778cb705ee03a4619805501c63184015807101da3264063834b163221d465c81cb1912) (ReplayFast.packedGroup 6 0x374c65e84d3091210b42d18d3882cf1ef47c44037806e03240594037801a056c644816d006e0654314800118663aac65f86471932203c3eb87d50f1e1e646f780851986134c2888dfc8253374c0648ea8814301b4619400d801a1284050406380c630ca078c0d90056374c3c687910f321f640428f8f1992134c07840f981b2177a043cee51955003665f80a1091200042d4816b02da056c64c8c331912015424d84a71976330c97c89570f161e4c3c788230f0203e4660804d192a01cc0068cb7010e22646308cb9008e0c8c69b8cc481f34be43ca88430f221f6406c862b0a0a203c44f81950211013628e837303d232f4104861e801b4be43c688250f161ec44ab80310396015406c800117be01cc07c8cab1b8e1cdc0b3800d10ea33042838503198a32f469b8ecb086632e41b3817b0ef20874013804d02523294084844882f710942138e3a82cf4be43c587b11b8e1e54421803100020bbc0568167197209f43158cc10a3a1b920b3c00107c20bec96a81950332318416c91dc826b010c4f2411f9c4230ca084c00109a613843748c608143028465d8101197e02de05b82588203000416a40df867211cc6bb40bb89a63a12050c04f01422f7c70780bb192a037c07280f301fe03ec64480eb0cb6331c91687390b7903ae0e8842b1e9e120c9298cbd0afe330465585c11c2d038608080ff08562f7c33a8d3f01c248b2072c1a1266d037e050804f0856119c70785f12656047c06f40e18b1e120a06fc0a1009e383c21580271e2202840278e0f032a02ec64a8bdf128605b40ad816b198230cc6448c9901a231a406e824f04564d0490d85bd0e722baa06ec79101a2388c65240bb8142013c707807b01fa3c442158467017617c40d6854b263902ee0278e0f03423762054ccab191102862d980a1197e02a40508cbf0af232ec05b85670b4205b4619803125f21e344128447084634e465e40b7891a02ce0b68c32815315e426f8cba8143000425082d4811b0bec9d340899f560aca043c4e10f3620fc44790831c3e0b141648ca5198a0c4465a408382c23222035c5070a0a33142908cc08007138441440018002318406e8c33011a33040018c99010632fc0b385dd1c4d00d602a81cf0a0a2bec3c78e268003023466080031932020c65f862b0a0a059c063807104da14ac41e883b10821e643ec806b040602140008035005600346528c33053232dc18d808880d701ac63d8003193202a405981950332084a035c083197e02346608003193218ac2828167018e00cc0ce80bb197614cc7b380848007023466080b7016602d477480eb18c232dc0018c7b00d61f0404383ad192a07540cd80f702f5021e035879b016602d405b8ee918c20394619802b0152020c65f80c71d9e02840438cbb197a134c813406b816602d405b8ee918c203940358c32800702a40468cc10de632540ea8003016602d405b8ee918c201c40728c33005603ac65b8083197e0234660850502ce09a417a82f1016332e41dc8cb4815316fc05480b1192a037c63081990336326463d80e501d6038402682aa81c3000c2df80a90162325406f8c61033631ec07f808d217e0d2a06fc08d000616fc05890bf192a02a40ca80df1932065c63d80ff067e4ce2058c083197e0234660850500060eec65c83bf03b632d40588c6101ba038406f8c33196e3264719862b08021f641b440b180060eec65c83bf196a023466081db010632fc28280c7016232dc0738c3300aa01ac9b640b180060efc65a8075077632e417d808d1982076c0418cbf018e042461980e5193218ac05884868213020c65f808d198214140b3802b272502a60b380a918c2042464c80e5186604d40b08c8903264b640be8c9483270c243e0417d81d632dc0728c3302ce0eb444b4135811a330400181d503b2076c64a8c8919720e047bc4109815231840418cbf011a33042828167018e18ac0e780bb1976042405b8ff6817713847b38e8c8163023466081cf010632fc31585050fa6218c30987671dae3312054c083197e023466085050006059c06380dd01c2037c6198cb71932015431580b1026a32e420a840105ea080c3e980a9017616dc4834135839e04142bf81098c2221ac3ed82008163020c65f808d1982037c64c862b01ba031c644880f0fae1e3c1be408d8006059c0418cbf018e16241a38c990a36250c65d813518661bdc018878b0f1a1e443de87990fb2042464a808d1d1a37a41008c610c5203841ec8cb70b7e10040be8cb901f2138a046c589201e092c63083471932042464a819718f6011c00180ff128632ec09a8167010630cc37b878b1046023465f80b10b7e42e465e8433248a074c99c4109928632ec0b38083068e04d461986f70f16208c0468003197e02cc084819321ce10e2125c9431976059c0418347026a30cc37b878b1046023464c8003197e02cc0cc824b192a32f40848193041316fc85c4135868e326406e8c610412067409a408d928632ec1a38c9902ce020c65f8195011a039c06e8cb718c213847468da30f3e210c70f8cc5192232e420a840109522962046c08d192a06544a18cbb000616241a38c990a36059c0418cbf018e30cc37b80311d561e2c3c88de918c21ef43ec80e1040232dc314840107b232e42df810502fa03e4644408d832a250c65d80030b120d1c64c851b0e2a))) (q (q (ReplayFast.packedGroup 6 0x18c2bf8071010e32ec0068c7b000230cc06480850336325428b84330b1216447388cc119120bbc0a680f503b2350c6e887910a1a37bc6628c571985021661980c90006018c0068c7b010e32ec01d8d410b12134c66080851dca0532031c40b001a021c63d8063192a066c0b88c33197600ec09484d302b1018e9c881611912051466081d9001a31ec02b8071010e32ec01d8001197e033c28285171a7239c424484a905de372403140878152021c6304033801a31ec0ef81e509963262001ccbf019e003463d8033001e30cc0018cbd1c6e3e3a001c003010f021c0c9400f800605c464c81631912072c65f800d18f6250c0cc8cc1032618ac65e84d71d35000e65f8cbb1d563a3461987971046000c244848b198606643a08d39198a32f435f8e18800732fc65d8e8d0f2e208c7558c3309c2003463d80810006159c2548199006a34e45498cbd09f205c485c8a87130e17d40dd804d1981000e746879b0f5e033c0198003001e04720ccc0cf001a31ec01984a90b1216446608c89029a03d43d987990f5a3a34042811d1976134c2b380451cfd064e24d8d3882cf10ac2de857503a61c620a6c00d18f615fc2c89313191102a6275918c810f126c216857f001a31ec04392f30b22330464481d924aa1ecc6a187990f22374c619804502e232642d087df2121021e24492f3091234e42bf8f4f085a01fc0068c7b1982064c64a8167010e134c27284eb008a32fc63080330336033c2d0808508d61e6c2a587b5029a02a20c9c4890a2e34e400081931aa616fc0cc8ca9197d06662bf800d18f60004282859119120fb4294862b0a4e05ec64c8c610352164a0c9c4891a7215fc28b84d309ca13ac65f8c61019e14140bd817d8b2232220bdc071001a31ec00080f503b2374492a82ef0f6639c43cc90911931021e6198667091234e42bf800d18f600b464a816709a613942758cbf0b2231840678c890336021c04241679e9e10b469c80011aa6289485f85d308ce119465f8051258a024410a4159801a31ec64a819b1866000465d8eab197e143c0aac6470a8904260068c7b1912072c08484d31d3618a468f4109991203ec0e5800d18f603fc65d84db1d3618a425980fc81ff15fc96840fd80023a1207dc00d18f64a443d9879909ba4242075c50f000203ac61984b30a8503ae287800d18f6000406880e10f221f640758195033a318404d8019099903ae28780010a8a039631486370402073c66040e1801a2c0463d40dd801a31ec26984e72122318203ec00100fa34dc660800d18f6310c28a8c990822035c0e78c95032e170410092cb1b9902de2e087f0806b000401a842b016e011424f846b08ce486c69c8623028e1ac439585e9265e2a9466191c70b72010c6608155052102de65f80350856126c69c8cbd006e30cc06a800d18f600b43148d31117220fa01bc4d309ae119c0258c60806b32ec3148cbf006a18ec6608505006e02ce0b88c32809f1ce413d4037a5f200ac3ca8cbd10864d3c44f4035997618a465f8c99006a30cc0158cbd0b6e34e201ac4a91a72157c65d8cbf197a135428180d90c52003463d81cb1d3631840c68195101e1f6c421852e80574be471c873c801b00dc0068bdf006a03740158cbb009e15e421580e51c1e4a1c07f85e90cc24c7432d8cc6805702cc006816d186600d4630802b019218a405b8cbf0c8e18dc64c8cc1039e038465e85090846136c0758c9501fa0da408480fb106504261ff8cbd006e12f42df86f503ce32e4200824d196d03f63eb80fb8f1e3a2a075c1990ed1038600680dd01c102de06e80b6816700d4630816d18660b140758cbf0166122424d8fc109c232ea059c0b3197a0034070c5a71a7102ce0758cbf058a003401b816d186600d4630802b0c52140c11b80b30912124465d8cc3009e15e407280e11c1d03ae0068bdf0c82191478340358002003401b816d18662f7c8ee86e9006a329401780eb197e191c31b84e7211232646608cbd05c20b7406881cf0a1201dc65b8cb505e23872075c00d000200dc37485e90a4603ac2d6859b0af2312a075c523001a000401b86e90bd205b461980eb197613dc0598505198216dc97940eb806a00dc023842b0936039423580f301f603f46448c9501d603842614035801a000401b86e90bd247740b68c3317be379416d82e302123a0c65b8cb5211233043248c31197e141464c80b3006a32ec2488579049e330a084c6350c723a0a06ec5b7001902ce01b800d0c52042497c8e39113d00de0068629032a00dc63081b3035a326464a81c901ba32ec0ac8cbf01b208043eb878f25f202ca0acc03718c206e40be40dd806e31840dc800d02f602cc01b8c61036632640d68c95039200343148195197e036410087d70f1e037471340f189a613ac1a4852a81bb00dc63081b3193206b464a81c9001a18a40ca8cbf01b208043ec8491198615e412780dc806f00342f581950c52020401b8cbb02da30cc0ac8c9902ce32fc0788489085615e494385a71a7503c60648dd301e21e4466087d91055059e0b38c95035e05f6006817b97be42220b3c159193205b4619802b019200dc65d800d032a18a466487d70faa1e3c3cc8dd3010a1224269857908564a1a0acc16d006e32ec0278195001a069c64a816702b232220b3c64702ce32fc619802b01921e5c3c58f8f010a) (ReplayFast.packedGroup 6 0xf6c03d8c89252215fc0a3921a80f7040c90282650a621b0a02bc07d00ae01ea03ec00f006632fc31580d900c632f428481cf00ee1e0c0268cbb007e01f46448089198a0bdc0438cb6811310ac2c88622810f0bbc019800318c2013465d804b00022f7c18182fd197232d47d682d909ea102419a407d801a31ec07a804d197600cc0078cbf0c5603640318cbd0a12073c297883f10821ed43ec9291028608142bf836507fe0f842e883071971013601f8033000631840078cbf0c5603640318cbd0a12073c03b800d18f6108c26a802b186601342458cc302c60a9c1508c89196e015c0928cc50e8216ac376404d834200ec21e80d90a5620fc42088270fb2111c1008119032a0634501403f801e00cc65f862b00c632f401f8cbb0056028201fc4890066000c630800f197e18ac06c81cf000212bc08f87d7107e02241004033894200cc01f8cbb001e073c0318cbd001a31ec03e804d18c2032c26d909107221e6c3cb85f50f6a1734948807b80aa0374644404d809a00045ef851103da01ea03ec04d00c632f401f8cbb0846003463d800f0a1201f46308063197a14240068c7b00022f7c03d857f0b22053464487b307da20c431480bb097901f621184db21223d7c25e407b9d1200642888fa309e642743ae81b100f901360268063197a00fc65d8423001e003463d8c950b8237343e288390fc2134c26d843f18c2393c6198edd24ea395c07e404d801a31ec01f8cbb0076003c0318cbd00f6325407b81970b82013408e407b807e32ec00781cf00c632f40068c7b17be0404314839118c2021c06880d7186632dc84482e100f5021e08080871912058c32086290066018c65e800f0a12073c2f98077186601543db819522ae3b442ea85611d11021e08086410c8a18a4019800d18f600fc65d803b00c632f40078509039e01dc0008bdf01ea36e40438dd1032a31842bf8e89003201f6783809880f706c44be404da11e3732019c0331866013425980010afe3a241778511003e03140318cbd17be058c03d8c950212079c6308cb905ea0bec1818cb7262e0f4466290891bc501ee0198c33001e12cc0b18c890146018c65e803f1976108c0068c7b032e17046348dcd106a1ef43f087d309a6039407e4033894201342bf803f19762f7c019848f19861444242868d0d1e33143f7830305fa02c2019c05b009a15fc177800d001e07c400085111d12007c062817700c632f40f28dd50065013601f8cbb009a322403d8c3309420bbc00085110b223a242428a93003e123c7568cc319721a341818cc480f7157c026c0a705de018c65e803f1976108c0068c7b0076003c0e7807701ea4a443be807b186603ec630804d00fa32da026c21d05323294110804d196901f60318cbd00020bd417882f7197232d4662807d0a2a18a468e407b9a861e44070403f816632240068c7b01fe4a443da87d7013600fc051880f0c5201ec2448063197a03ec63084f10a7d00fe00780b3191203fc0068c7b01ea01ec2448063197a14240e7807717be374406580d118c230cc01f84f11e9a0e1a059c59125a101ee05f8c9500f602cc0f280cf01bb058c61940cf80c632f4007800d18f6000402a802d01a2017c3c585cd05de36da059c00d18f632240678c33005a034402f878b0f6202ca067c4ab00c632f40848c6109e203fc54985a70a7d02fe0078063197a003463d85c11c9e373461987c10f6a058c64480b381fe4a4204dc00d18f606540ce8dbb18c102260ca80f10b25021e26d8e92801f003c660404f80023d0a001c00d18f60674001404d85b20b0a007c1f100c632f40068c7b0002250c2c48cbb010a32fc00784a9186600ac97c86290f161ef4411804d1ce63252007c001001a02142c489430a3a11fc21a800f0bce00d2007c5890a3a11fc21a8f7500c6003c02786250c39003e04385890a3a11fc21a80190002003404289430b7a217c9738d470c3e026c0bb81e918c23174007404f8eb6013a043cf750b12147423f8001001a02144a180630aae00d42de873909ee1d6c13d40858a3a18dc7184063801a31ec0318c99010a31840ce80030942021c9798cc0810f018c64c81cf010a31840068c7b033a000c28780cb000212849c8857f0b22053464487b30cbe1e6431480dd0a8102160318c99019e33040e7808909ce32fc0318c99019e330431580b301b213b40438cbb17be02fc0ca820507fe03ac042878b25f230cc4be85a7079e16ac0de40eb8112139c65f80631932033c660862b0a0a0364269840b1a7214ac25480f91865033e0318c99001a31ec9798d4b091212a464a8c331c9e16fc6a740bf80c6326406c8cc1016618ac10040898112162404480631932003463d840b1aa634e480f85bf095232547278c328113018c64c8089197e03640438cbb1982073c31580b30402065476e8c33091a1812059c08719761f5c3e9878f010a4be461984a91a71022603180eb1931018e000806318c2022428784e702a902260438cbb00fe000465f817118664be43c587bd0106145c2198089018a39c40e38ea5192902a62df84d0811301fc65f80a902e2145c69c84a702c232240438cbb18664be43c7806b817e32fc61980d500aa00040448cb903ae0acc03587a126da32d2041c00d18f603d404140a9810e32ec042878b25f202ca042c7b10b120534660406382e2)) (q (ReplayFast.packedGroup 6 0x244457084c90226178c466891f1e0235d47e1411f83421dc438d811f0992044c2f1812511a623142d585bb1192039446141258bca1784463411f87961dc426492990bc6047c497807300e2046478087cb109215cc6cc85bb011316ac044891a823f23e447488e70b5616ec47580e511c904262da892e820f025c1a09054820722943ff810186ae038207cc0f9004d03fe14e838881fb4484941818722a503ee5cd876481f308ac11483d31aad03de2418485004a0a02078c6a304b103ae32583f481cb10fc32b4053a146014a051d331014503860268a28808f011c12d40dd8e6e0502067c39f109d032e1e88ca7241103260f9874c817f08ec08790a30dc5022e128808b012102ee0f98e0081730e6c77d40b7865a31041288d94806b211c42d803481630e8c08340a7865a182c1ea83ff058a0c548d08f6f03f20fc41cd82bd0de2105c20e8415224a1dcc0d481dd014e2a6c058842f00862c3404a87490166229462884e900da390c42d80b9016e112c54440b782f2068405b84ad13ad02e66598cd919be0e4c61d40b785d23bb429a86cf144e465c4ca40b387362a6c2de40b18de20b145628cb319b2337c17a8ab9187601b42de40a78de216cc053842f0a7e08545628cee814f048c35e81710569020e041808f098a04ea051c5ed02fd02861d08c0c813b12c435e409ba24a1dd2046ce9f02760182044c43f1525021e01091f8810b1d9438583c081070f3c715871718aa391203dc6191f35018e0fe92a50c65013e0c38148809b289c03d804d00861d344568873114a216c42380631272013c22c8a2a80f7010c0318a1500f601841a2857b079e28ac700826f0b4e284203dd0ef0e3a0f2c3b98d151271018e877807900c6024203cc043144e178c877871d009a283c47b80790fd2286c5158e0111461b4c68389b700fa27dc0438a1100f6063c5a5407ba0260f2c38e85e30fd201ec04280831eae031419885f3011e360c17683df0f45021e3878e00810b0f2c15e83f3078901ee2f1871d200a1fa40c8807b016a030c15e832904be14c42288d230ce211c42a3407b83220f2c38e85e30fd201ec0418a890a6210241de82e48107178c2288d23098e19c461684e91db647ea03ec71d0bc61fa41a291a11ede0fc40c8818f057e01ec54482b708a219c203dc25d012a449203cd0ef144e178c38e874511ee01842bd8f070eea28ac03c818f07f640c203cc3cf068a01e472d82bf057a14dc69183c908c2224203cc3450086289c2f1871d07be0fe445b917b0a6e17cc32d8a171a46464c88e8e450a6204da035c71d030e045c1178061068a2a3441b406384a208d2026c04d046a018c50f804d0291018e095804da1de013c2d78121144e013450d804311ee1ca43a388ad0da621cc4db833b00c6285451585fd0c5a148c6918e5080c71ca40218d5f2302148c25c8d6080af148c691404f944e43bc0c3857a809b1684508403f87aa083c2f880970a92070201ac54f06c100ce012801904c1003e90e8a28801b17a42174003816a0c2c9864001806612240068c7b001e30cc01680031932018c65e807700021284253849b197e330c65d80d525f200ac26a89570846412c3c587950cde208c4218ca521721fac11985bf196e331416b8d510a3e02e46608cb90bf20232019c00f1866000c64c8001006632ec01a848d197e00de2888e3c806b00dc6608035001a31ec0078c33005a19a40a640378b1200d601b8cbf006a000c64c80011c7900de0318cbd006632ec211800f1866035424684d51996412a01ac0331976003c6198063197a144428e8cbf1982123497c802b15261e2c2fa8702806710ac019857f08fe188c90d80031932020c0b0851d198215fc9688cbf0a021a0c6448035001e30cc06a8cc500c632f403b8cb51fde0bf481188690dd500d628e8cc1191207640078c3301aa331402a8063197a01dc01a878b0f1e1ef45428cb9077a43ac64a4035801e30cc06a800d1f0231ea019c00d18f6003c619802d007e32fc06a8033128633046ef814c806700d40198bdf24361a3c34586b302cd00d601f8035006e00fc0318d35001a166c01b85e90c52018c65e8033093a33142858003193231ec5ef804b1c1e01340ca81b5035218fc64a8397198101360018c99235e0f3c3248f08806f00dc01f8033093a331401a859b0b4a11f4127846501222b1201ac5af006900de01f8cbf006610ac0318cbd08fe166c2d28037049e11940488ad2807f0004288854317be000401f8c6125a214440318cbd00661274662850b000632640068c7b09a613bc0268c891d1e165466085d50a8e18a4321804f192a06ac8ab404f81ee066c1c6404d800200fc630851100c632f4019849d198a142c026804f198101360078c330192003463d802d03b205ec92a8c950f66066c97e4033801e30cc0018c9900c632f40068c7b000200cc65f851125a202cc644803f18c203240428d411982134c28481d9029a05ec3d98c950f7e02da01fc4f11f4500ce661800f18661244549817d001e30cc6618491001a31ec01680d500be1e2c3d8878f0a46255c0018c990002495465581d9192a330428e806b1ce1003e00181711931000e00781cf006632fc31580d9000631840268cbb0002015c2698593032a08043eb87b50096027401f807903e2018c65e800d18f610ac01b84690bde) (ReplayFast.packedGroup 6 0x169c1b881b703ca065c60480fb091604320cbc1ef03ce07843af871d0ec21c6c0878e6518162f045da81971811079612c875f0e3a1d8438d82a31c4a05bc0f28b6716f62da45be8b63032f18ac0cb899d22ea26620f2c491178a2e845d88379160106de3af87610eb22f245dc8bb3195630346a182a302de1e445bf8b0102b9054604281d303ba02240f082a50d6a0a9c12c871d0e3e169c67b815102ee302423d8b73091a04361168c0481130c9c1fe4085810a074c38382a505160a5c91181b708fa38d4670408583a60774162875f0ec21d64030808505b22e242d3810d16e611dc38e871b0e3e022426984d8821b1c1c382828d054e04320eec1d30e1609e478b41d58de22b1460741d383a61c6c38e84a70d79074e38e871b03aa19b42d3871b0e3a0e2c38d871f03aa0c6438e8721181a074c5728a21166a29ec1d08a4b1ee2269438d80fc83a730341518b7f03a61c6c38f81d506321c8457880e121be2cfc54186d50dae2b4c26c83a11722294c04b8f711359075638e872100861bc461581d505ae0c145ec81dd03be17141b28c0d0daa1b3c513823d05160e6c1518be916fe0c0483f87e30f32223c5c882d91961077e5a386df169d077638e8b450d9e2d420eac0430de230ac0218bf50d821c745a38043181a0e842e241d397b20a5c60641d198462dfc12c8e63091a306a0dbc7611f964c9206ec10f036d00261f28809103622ec6ad80dd080643948b2830101ae183400440bf8fee02fc83b40cd819a0b4418f41c9808606842b2804c8093012411a4011847e00420e0c1a1009906fe8f690a5082506f64d1804d0aca2b920ddcdcf074d06ce11d81b2837315dc0d9c40f21c206ca0dac043085e08ec3fb81b39466291a0d8c23b034206b20d7c6d3135506b63a287fd01c1047e10f811e83570ce47e841a7819248520d1c3cf18da35a4738821b0dde0fec1e1419d824616f20cdd16521ca14341f28339104220143c38403080a3d646ad80d7039e050a0ccd2e7226e0992092c0db0a0a04920c9c4530d6d06367e6839c82ff18f412482388013002473e417d8012470a0bdc00905fd059e00487b8815700240554159801238720aac00905d505360048b06829300246e14145801236c20a1c00920a5050600487fa826f002481a413180123742057c009015d04ae0048874825300243d24125801237ea008c0090021047e00488b28227002445841098012379a072c0090eed02ee00488a0811314fc2328215072a338a041c49b0d5d01f615c92a080f3265c03bd19715b501d63678b2880e7094402940718d1a1af2037c0432241012687083c68047144c222400980121b3c4b1400992c6002402180232296222a011c023001201241ff806100de257439f807300ee25544b8865b0176229442d8345142e01c44a28eed0b9624bc2a9893c80e300242ad806b1a0a24f4468892f034236ac03c406f80ee01d4366897080930124004874d0086002202bc1a101c1012648491850342229442d87ff0f92012447a88ff023e002403980711eb235dc11d810f0122061c84588d11e0224ba024c71d00de01cc03b83451ede46841f888f512c61b4c46d82bf009208ec12e805711a208bc0c58db5129a251432e855d024a171a02bc07300e23c041ab892f021e028c011404987960024037807300ee02443bd894d12e201f4072401584a2029a004c0091212012400a88da8093068447a8049129a02244b68ef90f96200402b83570232042202bc0891df21f3c40f81fb066d005602b8049002a0224089808315c1044e4a0896d00e601dc0388eed10c21f4478081a3037e286a02bc089001200544b6807300ee01c402b8949121607ec2e4854f0aa224cc2cf893e80af068400a807300ee015c77c87c71ade039678c894480af00544b6800900e601dc03888e1120a3c6443087d100ad005600a89708113044c46840838b6a25b202bcf010b6a240a00ac0150111008e3688926802b0024484896d0bc60f3c3b780150ac6158407240158252015c4b685e3079e1c6c783800900de01cc0388021002a008c1a681910792496c7a980830eaa316a02bc1290be625b42f183cf0ede044c468894d12c6342c07281fb0fa21b3c43b895500ae18c2094c96d0bc60f3c3b791930baa131c072c96d022601bc03b807512c6342c3e686cf111a2554366853101c9044e4b685b90226045a092c9710bfa24f208fc8db0da6258a089c08912c6061c8c140e5a58a2572044c9270da2258a004c009009316e44b640098226047c4b681a1009223b42da892d0b76243c2d58935076a1dc438d807100ea252430e80e50bfa461c48e88bf1be20f7c1e583151a2e105c20c8b3d11f6232c0b081310232002463e40498b6a16ec1da85ab0ee21c6c039807700e2049443087d1025201244958d711e02022468b88c880930ed43b885ab0b6a04941e5885b10de01cc095893300923c7a095c5f50aa21dc42d585bb0b6a049443087d110ba2154424807300ee01c46b88f01087a04ac6cb895c82571c6c840825923723f0c4678d17124504a6092885d10aa212447588e511d215442fa91b9209223c4370895c824b01cc03b8eed19f224aa08fc113129e25044a8831511fa047c2d58936823f1cc403980770aa2181c8f385ca822701cc038896d0e361dc40d0811f143616ac2dd85b5126e)))) (q (q (q (ReplayFast.packedGroup 6 0x8c341801f008e021401b80890c5218dc0bb829300ba026406992850f161e446e287d9260e2f9c5de8be103b6121a04cc00317f22efc5ee80a51755022601b871b0e3e14fc2de84d302ee15fc149805d05aa00bc00180c701c639543c5878d0f6237143cc808917f24bec5d54089a60e420c5c3403781da00da042c10f00061a4402e83a8808f008c00f800302ca0ea201ec023003e2f645e88003179a034c34883a91796059484b8ba68047008c01e80471826309c0428539000630045bf801f17b20bd43af864717921dfc7a78591183e2ecc28480ba810b1d6401e80471826000c60087610c8e106c5e484010e3e29ac38e8d210942306c12c843f0882298201ec01f00061d8406a82ed01c60b5401186f1003e1224258800316fe30045ec8c13184e30ac069802f05ea076c286814480471c2c3b08ca70046128469640238006011c6008b7f003e2f640698d21007a2f2404287930f02008c157408580be12247ba402380063004609840105ea1c2c3b090d3019a2fd45c8830d01c6008c1e140478e3a1c6c04e403d832e2ddc01e8b6a803f011c00f405d800605bc0b28b6317322e5c5ce8e491729007e250801f053e01740428b7f053e000c60080d300aa144438e87070e0a1c841428be905e60224615869d1e9e3aec75e8f75183e16440198c270a162ecc16281d901c9022601881651766000c6008be905e6034c02a875f0ec21d641d0926502e60ec484b8e5502ba2f24609878b01ea072c6df87b10256309c44985090afe34e460f408580ba007c14f825900061c7438d848f00160214142868316da05945b283a124ca05cc1d88b6316d203d405281cb16ea0c5c0448cf707f9022601d871d0e4218a42d386231a7210840198b7904460e445b782db16c1017600f829f16ee306c04283b100b9021638e87070e0a1c6c34f800b050a1a7202ec71d0e36006460d800b050a1a0c0b28baf00062fec5f182f300aa034c1d0926502e6425c9468b9f178630446a18b01252236fc3c5857f183234e42e68c14803f007c602804780a200ae38e871f0932383a00fcb73003e303424784a104b1007e5b98031003e303c0018bf70e361c7c1448001094600ac69c85bd180e18dc323850b18162f040e7816680572dcc0018bf7181e16242c88c0b175a14340ec8166803f000c38e871b00320acc34c8c0d0942002a00cc71d0e36128c03840038ebe1c743908003008e096400f801900560c2c044869f00ba147c3118e29010a2ddc0978e67259e198404c82b105be00ca04cc047000600640428259011200ac28f8e2916ee1d7c097830b003e399c967866101de01745b6862308423e94341829702de0ec40b28b6b16c63a9c5b2803d05b203d41118b6e810b05441518c09008e000c01582a30a3e38a4044808504b1017600c805c81130064086405d851a0a2c5b9402b8056011c38e871b0016017415182a71819017602e801900862dcc1528b7e80bb00ac02380030ebe1dfc02e402b8032039c383870500561a7202ec019008e1c7438d871f00b900ae001804700321d7c38e871b0e3e0a341418b8116fe2dac021802b0cc20176232839516ed00ae02180190006011c69c8b790e3a1c6c945901b16ee2dbc33786c91691006602380031a721d7c0158661251613dc00c801f0a22338438582d922bd006602380031a721d7c0158661251613dc74480810e3a1c8401980188057011c38e871f08ca00ac1528c05008e09640159293054a1234604402b8e3a1c7c0238465000634e402d82590e3616f431490e9005612440978c168057307c611802b1835006602380031d1200647f892d101de096438d871f032e06dc2de86370c8e02242478b91184e01745e440898e3e000c023871b0b7a191c31b80ef17162f0c60c805d8132073c0ca805d011106de00180471d120064077875f054a4a4c1b886610132065431481b7038e085c5e041c78e161d841b141b78e161d8410383ff06c5065e018802f17a5054614682a7008e000c38387050a223fc470a869c825f123c2458b7a821b039c5bf82a31819007e00180bd008e007c23f4047808e1d843858ca6808f129c02340e7854a0a9c5b94047808e039c050c06100860282073c71d0e36448206ac71d1b01011e03684890ec21d641d880d51cc2082c20c83f70b6e011a06ac5b70762000c23a875f0e124b0c28e85d50266302a023c3b106660cb419583ff00061d7c3b087590e1239840e3820b0832089c75681e702ee175c06a8bc716fa2edc36c8e99032a011c5c740d58e3a1c6c097400383a6039c001828b051e035423b85a706e10356086847704b1000e0e9847d000603547e48e6081ab074c23b825901ce000c1d885a719ee302406a810c81cf000c0e982a3054e11dc606847d12ae398412c871d0e3e169c0338cf71c1e3024042c48b1809000e3858761010a0d8c00182a51812074c00182a7051e0a9406ac29b0d062dcc0008bcf01aa388c3c5868d1b8a40b4607400383a611dc04281d3264a0934001833501ce02240ee870704b2043414592230dba1c6c38e81510b8a27920a8c71d0e362d3453c8a4919a22d3a086cc0d181212445b940038e0e1c1406180028113093499287070e0a03bc0f1924b066902160e980850eb2077404481ef03d611dc12c847b02a2079c0f081c70afe1d7c38e87610e3e) (ReplayFast.packedGroup 6 0x141798b6902aa2df402384d316ee13545bc84e116c200f403f800f00061d7c3b082af05660594219901f1c4a39b4120809e808f009400f8b7b001e2db402c800505e62da40aa8b7d0006011c15983a1076205945b281cb029a2e046df8b75267a0dac5174047804a00f62538258806f00dc981871d0e3601bc5bf4037801e009412c800323690096002800f00061c7438d8489004a2db401b8b77007a0abc5b586bd0d0606149458b60807b122438e871f004a00dc5bb842b236d00de00f802516f6122c5bf9303003e00945bd848b16fe1c7438d84890d7a1a345c085070d06001406d800f16da000c1558b6b02ca050c5b281cb02e62da2012c489000a003c00f80030e3a1c6c987803717ca00f460b812f18461af43418c09053e009201ec037091200f2012c02517a900f638e871f08ca007c0078be5000a1d7c215928b236e4c745c68bd50d06061201bc489000a003c38e871f091a124401b8be917c61194945824f093a134c5c38bcb007a2faa01bc48d006e257c14f8c050e3e093a01bc00505e61234244800f003e000c38e871b055e0aac35e803717a64a2c24e894302ca2e145ed8bd7174e141c0ec8b82806f1a0c001930f004b391c9834005801e007c001871d0e361c7c5fe8b7117ba4c3c002878b1b8a0094244848d09222fec600824f093a1af45e6930925910096012800302de2fda012c00317321c6c38f8721004a0ebc00f800317fa2dc40078bdd261e000c5fb8195005a00143c687ad0f1637143d8875f0ec205945d5909701ea2fe408d811d02e638945df83bd0d8a4b549488bed1d0e100c2a682f91bc20b3c8d28818804b00dc00f800317fa2dc40078bdd261e00143c887d90f161ec40128195008e000c5fb8d8f02ca05cc4518bab177e341c84b880f1be24a42023c71d0b8a2d3a01bc00307422fda012c00317ee0e8422d871d0e361c7c39080e115ca04644d1400580ca000c97c8bfb0e3a1c7c244842b251608b4002400f806e007c38e871b0e4200940238c23001e010c0428051047a2d32028c003003e00dc0128047184601441428761013201741724051803e0094604404785263022012c037008e0144012805d058a0a4c38e871b026a000c6008bd9058e2fd2012c051006e009402ec3a119f500960288293008e000c00f8025261e00dc3b082e5013230045ec8bf500ba12240e88f4f18563e4460f405d80a20a4c00180370ec2011c172809900ba009204cc71b008627b202ec00318022f6404c86f1185501460018047006e009400f930f056a1c7438d86bd09121a7c0018bf7179e01441698ecd0f2a210c017800317ee1c7482180ad05ee0bd4296880d0e85014638e871b0d7a2f3c0018bf709123b343ca8843005e1c7438d872101c22d3411e9043015a1b542964047806e0a141448c0d00861c6c0ea4025804a0a145b94025806e011c5bf80430e361c740018b71003e2dec5a6896b0e42003c06d8761056a2dac01290df047a0bb4172846d19f62de41bb837b0a062dd45b282f503ae039201bc051006e007c02e86910d32308c615809d17b20a14606409d85ee1c7438f80990912123460d84652516134c4cf8b90813300bc17b82d32085017601b805c80a300dc0018691180100de0288003006e0a145fb4051800600dc5b8801f17fa12443418bcd1bd61e4c13c8887013100de3418037003e014413c80898912022404cc6ab0b8a1aa2044c8890f2a38ba042cbd5050a3022028c71d0e3e09640978491182e383c34c84652516014461284d3171a00f45ea4037803e1c7438f803704b204bc5bb84652516383c34c84d316c201445c08b6b007b0bdc4cf403784f21c6c390801f16f6038406d868304c61c742448037243e17143548a49169e22143a587f9114622bc68388070336458417a8324806f1c7438d8b4d16e60a1424d802596d619bc5bb401f803e008e38d871d00dd007e2508023003e000c38e871b006e1af41bb82af15de009475e40378112021401e8037003e000c3418099075200dc001829302ca02745e68bbf18062f745d5850d261202ea04ec05501a602745dd8bdb1796073c28680ab1c3604da04ec09d0a1a14245f58c21030a4b4c5c9409d81a602745de8ba503b2050a04ec0d3039e050c5f58ba905ee02ea04cc00318022f645e482b51856059417b850d01762eca044c023003e000c00c83770a2a000c15786991f1600942404085804600f400f8089010a008c00f80030e3a1c6c05a80c3062e0c3c1898547055e18dc35e8bd717fe2f9c6148bf30d0606143fa8b8f0d924b4c60e4089803e000c1bb931507420aaa042c03700061c7438d80850112309c5eb8bff0d7a0a4c3418be7260e37143c59284811307bc1d883fc810b000c6798c0b03de0ff201ec0370046007c5bf8b69007a18dc5be8047039e1c7438d8b7f0d7a1a0c00f8b6b00062dc45b6818502fa2d8428492d316f100f65b4871d0e361af43418b6b00062dc438f85bd0afe00f45b281cb008e0aac5b6816f260e2d8c5ae87e6807b000c0b2815319e60aac18990b0804700f45bf84b1006e00f45bf84b1003e2dac5ba800316e2008c3418b69039a01745b6818502fa2d8428080e325a6151c5bc86370a122df202ecb7f008f0a4c5b9403d8942011c01e801f00060ad40b980031802304c17a8bc908020b4c55c4047807a)) (q (ReplayFast.packedGroup 6 0x11bc001823b012e17c41238101021e01fe7b6820f00e901e633293272242032436783cf068a1684587875104de001c3d3811080ef1b3c4d580c9114a19943d481a121dd000e00181ba80eb000c21b407180061a5a037c0030fdd019600187e880bf000c68c405d80061572028c0031acd01360018f068093000c844404780063df2022c0030e3100f609d844c807739fc8098620806f0944012402d8cc214448fd402b802600b401581210b421d140d080250476043c2148d8502061d1a016c013004a08ec0d08251009100ae009804f139e004c012823b0342061c0d64025802602440128187022e000c1178060804b004c35380130086428c01281a71156220c1748a4f15da2ba432a8686804b004c85180430342293c3a388ab11061d1407085651356269c8d189ae8047178c00340138026018200dc003045d004e6c08013003610bc11d81b88037004c015801b0aee0e6200dc57700462ccc269802b003609640128037005a001a01bc0250aee006c36585551b1e228c68388a50ffe35dc08785570b42103401b8033160500de88180338b2e37c2016cd8f115a21cc4518d07114a216c3ff8725058a15dc3a285f71e8a21b4975876d01b2149418181cd1346160c4a98d77025603ac36d85a1220500ae01f8577143a010c011853f04b215dc70088ad10e62ccc56391cd0a4e324c2d08465025a0ec467140258aee2d3a011c7730036003c2bb81b4803f1dcc007401b802615dc50f400780ea2c8c003801b13b6061c2ce401b858a47b2005c1830189001e003800b1655001e2dc80068033110c12c400b932e002c0e48ada801716bc003cb1b132e006400d81a1142a002c538800707ca2cb2003c1fb080a206c3ff92a1000d006600c8a408037002c00c8061165500668f680191656006c2dd82588037251c00c8b2b003602c4667401b80322cac1d18489058a002c5388b1b132e07ec39d8b2d068a2c9c59486f10dbe328c6368d690686068c0a78ee919de01a4639852709b230ea00cc9970e8a06848f6800b0eea0f3c070919716522b6c67a91ea8017002c8f6400f8006311a005c00b001e1dcc1f880b8801f2c6c00c800f1651006600c86290265003e005800f165603244518d07165a46cc0fc8b268033003c59581a1009a168400780791655003e18a800b8016003c595845b1645003e0058b2b001e29044cb8043017e01da007c1a11429002e0d08a150b56001c57c8a4100fa265a003c5b515b5001624f921a8007000c0b180048007002c00280030ebe1c74382870b0ec21c6c38f84a9000e250c97982590c6e13dc0ba89dd00320a541c78061001d006612c8761000627743af84f70e3a1c6c38f80a1001f0954602400b8036002c0118c0c80170014005871d0e3612d435e8683000a0a84007800305520a545e78c0f175a302c5fb800102e214340ec817d1781002e002871d0e36002c25b86bd05520a541508683001e000c5e78c0f175a302c6048bf700020bdc28681d901b6047a005c00f000a1c1c3828019004a002c23d80410d39002e00f82590ebe1c7438d871f00163d3c60d84f706790096002875f0eb21c6c38f85bd02e21932007c00f003705d4002400f800a01b400780050ebe1c7438f8259004a30340158c09093a1a343a08c051e9e162427b81711816006c3158bc0805703a45a14025801e0964002801f180a122c68f8c08803f001438e871f25ed003e002871d0e3e003c604801904b2007c24592f71809007e00c871d0e3601c4606401989520012007c00509660064002800f180a0114015400f8e361c74606800b0d06001407485150a86000c3af87610eb21c8434c816d00020ab407d85a702c600ec2528661175a108401982db01ea088c5f740078e361c7c2c485bc800b000c00f8037261e01540128259000a003c38e871b0e420384023802d05560acc11d869f0d6a30240008bc105e6055403280070f1623bc6e2803c805b001400f800f004a00dc023802d05e6000c9878055074201943c9878f0f020c84037805f178a226403f805d00a101fe5e282c505e6073c094850d184a0b4c5ea831105962fc202fc005003e003c0128037008e00b41798003261e01943c9878106421e54421805f00fe1414857407f8742000c98782f300ca1e4c3c0832100de000c98782f300ca1e4c3c08321064a1c744608f9e80a3000c98782f300ca1e4c3c080510641017e001801f006e4c3c002800f004a011c01682f300ca1e4c3c08321074201540aa889900be01be38e843080bf000c00f8037261e00140078025008e00b417980650f261e04190805100bb1c6c39080e10006007c01b930f000a003c0128047005a0bcc03287930f020c8419283a104b21c7402e823b047a0abc8c58b4e80bb1c6c39080e10e3a34343fb8b4f0d420222003c71b0e42038417980650f261e0419083250e3a001c0178e531a1a3e7a016c003261e2f945de83b100ba00b40b78b9680bb017c3c987950f02210c44c889b17c22f9c1d08dbf17d60bdc28387ed21da07d40a2404782e6011a028c71b0e3a057a023c71b0e420384001801f006e4c3c0128259000a003c38e82ab056608ec34f86b500020bcc032878b0f2637143c08321007b057c3fb8267034e36741124037806e2d8c0b78b72806f00dc0b98b72806f00dc0878025003e2dec0078b6d00b2) (ReplayFast.packedGroup 6 0x24499683a10026185c2d3877480270034007814704a20244039808b0eb61dfa007c025001a00ec1ee80130192229402f810f001e17c404b80350386062c003400f804a004c06488a5108e000c00f85a9001e3564582400f807e004c007801f004a017c0878029074201b40bb8003233a04fc2b485a903e6010c26f83e31565010e007801f233a16a40078013019222b44398003192618b201fc003169d00a6009801f0b52003c06488ad10e607c401480c9115a21cc00186d109be18cc598402980062b2c0238abe803f003c01d8745003e00a42de401f804a00ec009800f00be043c064800d00060d1481d8007233a007c50e400f8076004c06488a50ffe00340e08211001e0d5c08786e6801f00ec00985b70422003401f800f074216dc10881f306ca1d142328043193e339461a86bd01a200bc72a868304f21e2c0008dc504d5010e2db8259000604b201fc03b001a170c865401380c2004c01d800d0342000c01f81b3024d00ee02181a1000606f2012c00d004a00dc0018076804b000c572400d8086009406488a5007608ec20987ff038200341ab8119022e019201dc9ef0e4a360406488ab1106428c01d867f0c9e1c540288e971e2e098c34440519b020244029800d0e8a067201dcd8100a602440068745033a36040488053082610f484d800708c2428c01d40259b0206c4012400d801a018402889ce801b27bc0218e01114a1ffc2098d810382003411d824504ae0d441ab870102320d144f780431c02229442384131b02273c2f485b700ca15ac065843d0cba01748a6877e801b27bc0218e01114a211c2098d8103820244006856511ba01941e8806b042214f40df814b027101960d78978804b014c012405fa2aa070201bc073006d01462f48064809b27f44c840498b6600aa023cf351565007e45383dd000617dc13791c12166007c2d08ab309762c0a00fcae309762ab2001c4c1000607042e280c9114a211c3ff8665003e1b3c87e843b15d9007e001801f13d20f3c0e085f1012e1d143678aed233601d200fc00300be17144f48745003e02ca001c9e90b8a011c024844f00be1684001848280930c644f4805f0b8a4c9c0f980c9114a0704023843d10f208ec02486cf0b42199487e8b0f014e1ca430785af22622cea024c5ed00f211ba023c5ed13d20f3c02f85c5008e012404b804c808f07042e280c9114a27a4023846f1fea08ec15e80dd20c5011e2f689e9079e171499381c101922294023823b20c6043c2ab885f214e45cc2ac809501f1011e4f483cf0bda17142d08345264e017c17682e5012a0afc67f80631ca2011c3bf404d809a0d141e793270e8a012404a808f05b235241b7807b0d2a13dc85380510709012616084ff0a1e012456b4079879e334c15f807920aa0124077810680f3113c03c407b868a3dbc8e2836f0a6e1dd2031c5ed250215f202fc6cf00be16cc23181c080bf27a43a285f107ba025c03f89e90382171406488a5012e1d1408790630476017c2db809a80a3327454484c5011900f61a28652805300a42d48012805300a401e82110b422b8406488a5108e01ec00385a904b214ec028403d841e08346b9803c80a3084401481f1041e0324457882114e61154202402983e208442d0820f07a2022406488af104222b443981f306ca18cc8288505005201444ac8a7d080e101406d809c80a30f440f880c9115a21cc31981f320a214142f983651e8a180c00392410bca3d5c7ff85a902e605ac0d4868304b2145c1c1852905de09fc089800080530324456887303e218cc0f990510a0a17cc455882d00c63d143018007244e156c92085e51fbe3d5c7ff85a902d610cc0d4805104b2145c1c180270a52110c24b82ef00520562031c20f03e603240f890510dae22b443986330a0a22bc41083650132237c4e1840700c6101404ec2f503b602bc40983ee813307cc0f890510be63e6c06488a5000e00d40ab408994d62b840f99051019222b44398633115e20841b28405080e0bd40ed80891262049440a83ee811303244578821080a0f7c45688731e8a20dc003400f87ba003c3228c790cb2415203cc45f04c900ce03b8ae50b4216cc01990cb0bda1dfa019d0cb0b5e16d42d08b05079e0d145a680c90066001c1378b4e80672d3406488a31a0e2ccc2d08b05068a15540288047031a117c019875080ef01e403b8089028e2ba432a85bb15e2010c064872711560ba48d3408980f201dc1e782590112051c574865501322bc40218af305d220346c683df089a2b6204cc2532011022603b80150112051c39d83450b5601c2044cae1079e2bc4064814711462bcc174877514ae341c9758f15000d01de128819300ee16844e8848280f32d1c5768079010b0afc9374079810a028c62f810f03422d6407083e900f1021603b85a1010a16c41a2873b00e102162d08b0f264e2d640d080e10122032411d825d114a22b442d887300f2043c04289ab0b5e2cec07580070bc21e9c89b8026810b18f42f7819880f344ec0644077a64e0d140bf8a1680071b3c03b80030b6a2bb2001c6cf079e01dc1298b3b062a183c33283450e7e159c2dd82590342110c5138079135617c404b8ff508de000c15e823b236e037483e4079a216046494e823b019d01de3678665264e0f3c1a2873f2242032445287ff00f22bb403b85f1012e))) (q (q (ReplayFast.packedGroup 6 0x5e0018017000616ac313801d001e07c401f80290a9a006c2fe862f10de211c6ac91290032268a00dc049006600b4014801b1666291459c856d25fe211200ec003003a16ac024802d005229545aa8b4f162a0ce439a80190ca2220200ec003002f16ac016921b0069003e00185ab001e10f400b8019007e012401480351346292403e8b04802f000c009800f087a1dc47b089d50dae00d4572400f8006004c00787711ec2104a007c003001e16ac01f8017003a3fac3918021132600ac4d740218006003c00b801d1fd61c8c2d580490052146419c8a55005628ea00ec003009200a434f86b9003a046428c884d0dfe0ce43398a48803b000c2d58013005a00fc01089a6802f000c00787711ec216ac009802d007e068400b801d0d7225d4010c04d108a21444c9854d0e6606242c0401d8476000c2d58049005a013c00e40178476013c01d8021002d00ee001802902323f44380929d109e201495088450ee23d84024802d0d72011c5244017809200b401f8177002e0b9a010c00302c616ac024802d003b03dc158400f80061dc47b085ab0092004c019802d007e00a400d8ae11336014c35c8ffb0e46003c02780510ae62114428802102ee04fc02b851904760b9c00e803a80af012401980290e020ce42c28a38804300840014051805a00fc0d0801300f6021c1f58c2e801f000c3b88f6100a61ae4024802d007e0144007801705ce08ec02b843d0069015e01f80331336004c57080490052146419c8a4480a700cc1ad400f82ee000c02487711ec23fac38885ab1eee0f2c1e183f3001e107a028c0030b56000c01987711ec2014435c835a80a3000c02d87711ec2015c425882d00a2014c21e809080af00cc0098ae1003615cc2b6843d0032153457e8053800646547f54051809200cc01f802900262b844cd8a4516662bfc1aa89e0809f013c00187711ec23fac38683cb083e0a6433d8d80809f000c3b882a70796107a024c315000500862d5802d007e068400983ea8037006c01f802900262b8408c899a802f06840098017004204f2023c23d13ce4bfc4dd403f841e00fa022c72d0e5e2c2a021c6b9000500fe019800307ae1dc4335841e8077000c0c08fea806f16ec001402d82d2000a014c00302d206840098a0f005a10f401481a1143e00d60018ffb0d724652016c1a1006600b450d40338b72000a016c02d005f0684515402d804e06840168663142100b60d086148053000c2dd800303420ed42dc8a1b0026283c00c802d0d66000c0d083b50b72286c0098a0f0032009c508854d0ad6212c441882d10f600a451187330ca235b4045808d0d0e1a2433985fb0bfe0224017830102b100b600180130342283c0138a110ee21d5c5158723005717f46b640298006068434f80f11fda288a013c5ab0005004e2da8002801b000c39c86ad15d64202003c6b3000700d40148033000e00cc00681470086004c0d080030de201441288c41065a33ec1d882ab02da320200fc3a5003e30e4810875b074a16ac2da85b91a720054676808719ca1744215921b017a009a00fd0210eb60e942d585b512ae007c0158c371a7201ec61a842b004e486a015c95720421d6c1d285ab0b6a01e403f8ce30856120c69c8027804e13ec02580b11c1d009e74e92c508c9007e810875b0b7216ac00ac02d0a7d003618a80150051001e0148057012e00ec01f8345002600ac023805f0092010c00390311cb60af400f844d009e003402e8065008900362a6800d109e15b2006c02b0bd205e40098047079e4ca41a787d1100a3c0408080810476023c27e800d018202a4039401fa06205e41a78085079e4ca41b28037002610f42288461004e2adc88080f3021601b400f926700c21bc40298845109e1cb463a8c831f2a341c3e881d707ce18240cf81f70211001e02180490026017c023802b007600fc1e7932907be0fec1fc80990806101418c805d0bd2023c22b80070b4e013a003c43d07be153439785712216211411d8d0705ca0bb43b683bd1e9617cc3038006811f14dc2f48d2f09ee023c25c80c500ea169c684804e8133010c1a7881b10321ffc4238d0702020d4c6c8823b0dfa10f43b58a3f00a5025e1e7802b0b5e0d7201fc01300be0124021803f028e0f943988d7700a64572049c09319cd006e2dc801a812b0064678401b8b5e006c0d08002812733ac2e08c968123125412c408d892e0962045c49304b102262948258810f123412c407f8922096203dc48b04b101e62478258800f176400340778bb6001a03ac4c5000d01ce0c7800680db0644003406b8126119200fc65b0e7e007a032c1191b1100261f2881b00121012031c4a91ee9000e00183ae80c3000c5a9405f8006446202ec0030d8d014e0018ac480a3000c61e404f80062c4a024c0031505011e00189ac808b000c59f404380062d7a01fc00314a500ee0018af0806f000c5ac4035800600cc015912104a2048a019c00322a500ae00192828053000c8904013800603f2007cf77020a4e3c0f58087216d003622886b680070034009802b000600a400686a7001d00a6007800d08ba3d5406488a50ffe06843a2823b04ae018c08781008007273c0068013000600aa012c1df1689007e1a28044802716cc006400f801e360400680038ace000c019400f809200360068745001e013c128808b006e) (ReplayFast.packedGroup 5 0xe00f800280631b84001400f801e0c1a016c00f220900ae39d800280531ce40014025801e29d2011c00f14dd00860078a78803b003c539401b801e280200bc757000500460078a2c8017003c53b4005876e000a000c0030b76000c00d83650016000400285b90b5634e4673802119aa0bcc0088017186e058c0b68171191603fc63f8ca101ea0b340e581410a1233aa00bc00300423354008800b00020bcc00d80050b5616d402d801f0d66093c2428f7519c61404675803102b207640e780168037000c0058001000a16ac010801b0046058c0b681710542322c63f8ca1004a1a0c39c80a5226a336c3ad8d3900de1c5c1dd801c804b000c010801b0b561212011c0030042006c00585ab05661acc24240218006002c00285ab0b6a0a6414d8c3719da01e4671921b085600348db401b801e140466a801b060e336a00dc011001600041798059003604ac094878b038a322c0b1815b02c230dc63f8b011941006e0eb81cd002f322c0b08ca08023166406b81711941002e001800f000a16ac1438c3700aa002c3418279050633542cc828919da01e410c8ce319de38a415d830719d605ec66d400b80060a1c2d580f70512007a002c0030b5616d4002826300160ac435986b90e82486c00b8cee8017000c007800b054e33b40b18c8b02da31fc07a8caf007205c4650806700d200846738005043e01642da801b0d064b140528e0f19b6338c762866f08460b14008401b8006002c15385ab0b6a3e9463b921b19de19f400bc01719c5002e0018163191605b463f80f5195e00e40b88ca103960084002821f04c601642d58cd5055a0bcc06b86b31f4a018c2418cef11b210840a4400580020084001800f00360a540028739226a1d6c13b92c519da255c0b88ca100d232bc2dc827119c619bc020843508f20694005801d800616e42d580770756024a002c00300360a3466a81711942058c645816d18fe0a5465785ab003a0d9481088950f661ed43cc87d7213231bc00280210eb633540b88ca101ae058c64581cb02da13dc76e9275032a0f6c12f8063040207fc1de875319d5008600185ab1a71007600185ab01ed006e0018caf186e015400d874f051e1acc66a8599250a1e2c00185ab1f4a34e407b807119de339c13a823106fe0bdc7758c8b03ae336a00dc003186e16ac2da801f19da01e407b8ce30e724b142328e0f226a012c3ad8660802f009400c82e8801f000c1d980030b76000c00d80130066005c570800f03e216ac3b88ad915e62b947b486d707be3bec4ea401b800600cc009801715c2003c0f885ab1ff602dc3918ad915e617f431783cd10e2132442a8fbf0045)) (q (ReplayFast.packedGroup 4 0x10c008400b8002010c851800b001200462bf86a4801700048518043238e0d643404009802a004c00b80270022000400590a30476010c32d8679028e00a401981a115d628ec5088aff15b2276413180df001236cc8dd831d0636045430186010261005e0008083001500460058001028e27ba005c00b004e2c2a005c01b004e000402181a11476284400586df161d002e19c83e5099e12fc1ba82728003009c3138033002e007c0008027008a00dc0d0800b14362ce45228339012a2cca005c00b0bfa35b494f801910ae292445f91da8017002c2fe80230041002e012801d00160042011c0191ad9007e0098684802f005c00dc0271629005e0098a5515e600bc19c8037002e02545a7401780022d5200ac0270045002e2a681a10ca200646ac801b234a2112000c0370001002619c83e51a1a40fc1ba836c8003432c00980090002148c6c08029000e005c3ae875b20aa31e421e896f06be10b425c92b5141601ac526832f0d3639c40bc80751ae21a12000c0330052001c00b80270eb6005400040098012009c016800b134629245828c59169d002e87e80270d961d443678c59161d0026019803700262b8452280270342286c00f8ae102322d0419c894b00162ccc57f80191e82002200fc1a11436007c00c81ab1489007e52189a115f9) (q (ReplayFast.packedGroup 1 0x260138001005600dc1a28070800300dc0008043001215fc00880310cb619e400585d108f2003412b875d001e09441228287048621fa008c0010012) (ReplayFast.packedGroup 0 0x140008009001600dc0038002801700240b1803d0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29589 : (runProg 6 (evenMask 217) (s29589,get4 s29589 0) p29589).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h56 h64 h76 h84 h93 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29589 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3566,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z780 u12 12),(R (R Z5349 u56 56) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1614,Z6526,Z1614,Z1614⟩,Z2409⟩,⟨⟨Z247,Z3784,Z247,Z247⟩,⟨(R Z969 u67 67),(R (R (R Z5647 u56 56) u117 117) u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z7136 u28 28),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R Z2612 u118 118)⟩,⟨⟨(R u65 Z422 65),Z4423,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1148 7),Z5800,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z1977,(R u57 Z2947 57)⟩,⟨⟨Z626,(R (R Z4963 u56 56) u120 120),Z626,Z626⟩,⟨Z1379,Z6026,Z1379,Z1379⟩,(R (R Z2210 u35 35) u44 44),Z3326⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),Z5406,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1659,Z6670,Z1659,Z1659⟩,(R Z2450 u127 127)⟩,⟨⟨(R u7 Z304 7),Z3854,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1012 84),(R (R Z5699 u56 56) u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u108 (R u99 Z1849 99) 108),(R Z7448 u28 28),(R u108 (R u99 Z1849 99) 108),(R u108 (R u99 Z1849 99) 108)⟩,Z2668⟩,⟨⟨(R u76 Z469 76),Z4529,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R Z1205 u20 20) u56 56),(R Z5824 u117 117),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,(R u71 Z2023 71),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5043 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z6150,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R u108 (R u76 Z2272 76) 108),Z3382⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3692,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z891 84),(R (R Z5485 u56 56) u120 120),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1724,Z6886,Z1724,Z1724⟩,(R u108 Z2491 108)⟩,⟨⟨(R u71 Z331 71),Z3886,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1060 93),(R Z5734 u117 117),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1897,(R Z7594 u28 28),Z1897,Z1897⟩,(R u54 Z2723 54)⟩,⟨⟨Z512,Z4623,Z512,Z512⟩,⟨(R u121 Z1270 121),(R (R (R Z5851 u56 56) u120 120) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2078,(R u121 Z3060 121)⟩,⟨⟨Z702,(R (R Z5244 u56 56) u120 120),Z702,Z702⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z6310 u28 28),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,Z2310,Z3445⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3741,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z915,Z5602,Z915,Z915⟩,⟨Z1757,(R Z6961 u28 28),Z1757,Z1757⟩,(R u121 Z2547 121)⟩,⟨⟨(R u71 Z363 71),Z4263,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1116,(R (R Z5771 u56 56) u120 120),Z1116,Z1116⟩,⟨Z1937,(R Z7742 u28 28),Z1937,Z1937⟩,Z2839⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R (R (R Z4709 u56 56) u117 117) u120 120),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1339,Z5954,Z1339,Z1339⟩,(R u121 Z2126 121),(R u126 Z3206 126)⟩,⟨⟨(R u71 Z739 71),(R (R Z5295 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1558,Z6414,Z1558,Z1558⟩,(R u126 Z2380 126),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z785 76),Z5367,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1634,(R Z6550 u28 28),Z1634,Z1634⟩,Z2415⟩,⟨⟨Z271,Z3800,Z271,Z271⟩,⟨(R u84 Z1000 84),(R Z5659 u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1818,(R Z7217 u28 28),Z1818,Z1818⟩,(R Z2637 u35 35)⟩,⟨⟨(R u65 Z430 65),(R (R Z4459 u56 56) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1163 71),(R Z5806 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u7 Z1992 7),(R u121 Z2952 121)⟩,⟨⟨Z632,(R (R Z4999 u56 56) u120 120),Z632,Z632⟩,⟨Z1388,(R Z6062 u28 28),Z1388,Z1388⟩,(R u108 (R u99 Z2220 99) 108),Z3341⟩⟩,⟨⟨⟨Z35,Z3641,Z35,Z35⟩,⟨(R u65 Z843 65),(R (R Z5415 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1678 1),Z6706,(R u1 Z1678 1),(R u1 Z1678 1)⟩,Z2454⟩,⟨⟨(R u7 Z314 7),Z3861,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1016 84),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u108 (R u99 Z1853 99) 108),Z7510,(R u108 (R u99 Z1853 99) 108),(R u108 (R u99 Z1853 99) 108)⟩,(R (R Z2689 u20 20) u56 56)⟩,⟨⟨(R u76 Z477 76),(R (R Z4544 u56 56) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1210,(R (R (R Z5832 u56 56) u117 117) u120 120),Z1210,Z1210⟩,Z2048,(R u57 Z3021 57)⟩,⟨⟨Z680,(R Z5050 u127 127),Z680,Z680⟩,⟨(R u76 Z1432 76),Z6182,(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R u108 (R u76 Z2277 76) 108),Z3388⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3710,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z897,(R (R Z5496 u56 56) u120 120),Z897,Z897⟩,⟨Z1735,Z6890,Z1735,Z1735⟩,(R u108 Z2499 108)⟩,⟨⟨(R u7 Z335 7),Z4087,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1079,Z5741,Z1079,Z1079⟩,⟨Z1908,Z7641,Z1908,Z1908⟩,Z2735⟩,⟨⟨Z519,(R Z4647 u127 127),Z519,Z519⟩,⟨(R u121 Z1277 121),(R Z5858 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2082 u120 120),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u7 Z707 7),(R (R Z5255 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R u93 Z1499 93) u125 125),Z6342,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R (R Z2320 u46 46) u61 61),Z3452⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z3756,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R Z940 u20 20),(R Z5613 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1761,Z6990,Z1761,Z1761⟩,(R u54 Z2567 54)⟩,⟨⟨(R u71 Z367 71),Z4275,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1126 u118 118),(R (R Z5780 u56 56) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1955,(R Z7757 u28 28),Z1955,Z1955⟩,(R Z2847 u56 56)⟩,⟨⟨(R u76 Z584 76),(R Z4715 u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1355,Z5970,Z1355,Z1355⟩,Z2145,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1563,Z6442,Z1563,Z1563⟩,(R u126 Z2388 126),Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3609,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z797 76),(R (R Z5387 u56 56) u120 120),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1641,Z6570,Z1641,Z1641⟩,Z2423⟩,⟨⟨Z290,Z3818,Z290,Z290⟩,⟨(R u84 Z1004 84),Z5670,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1837,(R Z7297 u28 28),Z1837,Z1837⟩,(R u99 Z2649 99)⟩,⟨⟨Z446,Z4487,Z446,Z446⟩,⟨(R u71 Z1171 71),(R Z5812 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u99 (R u71 Z2010 71) 99),(R u121 Z2957 121)⟩,⟨⟨(R u93 Z644 93),(R (R Z5018 u56 56) u120 120),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1392,Z6094,Z1392,Z1392⟩,(R u108 (R u99 Z2224 99) 108),Z3355⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3663,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z851 65),(R (R Z5451 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1695 65),Z6788,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R Z2478 u46 46) u64 64)⟩,⟨⟨(R u71 Z318 71),Z3866,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1020 84),Z5715,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u108 Z1861 108),(R Z7529 u28 28),(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R u84 Z2696 84)⟩,⟨⟨(R u76 Z481 76),(R Z4585 u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1222,(R Z5839 u117 117),Z1222,Z1222⟩,(R Z2055 u56 56),(R u57 Z3031 57)⟩,⟨⟨Z686,Z5197,Z686,Z686⟩,⟨(R u84 (R u76 Z1437 76) 84),Z6214,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R u108 Z2282 108),Z3422⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3716,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z903 84),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1744,Z6895,Z1744,Z1744⟩,(R u57 Z2509 57)⟩,⟨⟨(R u7 Z339 7),(R (R Z4111 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1088,(R (R Z5749 u117 117) u127 127),Z1088,Z1088⟩,⟨(R Z1923 u117 117),Z7686,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u62 (R u54 Z2780 54) 62)⟩,⟨⟨(R u76 Z526 76),(R Z4671 u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5863 u56 56) u117 117) u120 120),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u57 Z2095 57),(R u108 Z3114 108)⟩,⟨⟨(R u7 Z716 7),Z5271,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z6366,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,Z2334,Z3458⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3760,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z945 84),(R (R Z5629 u56 56) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u99 Z1793 99),(R Z6999 u28 28),(R u99 Z1793 99),(R u99 Z1793 99)⟩,(R u54 Z2579 54)⟩,⟨⟨Z386,Z4291,Z386,Z386⟩,⟨(R u7 Z1132 7),(R (R Z5786 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1963,(R Z7768 u28 28),Z1963,Z1963⟩,(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R Z1365 u28 28),Z5986,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R (R Z2161 u46 46) u58 58),(R u126 Z3303 126)⟩,⟨⟨Z758,Z5318,Z758,Z758⟩,⟨(R u93 Z1580 93),Z6474,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u126 Z2394 126),Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3614,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z803 76),(R Z5399 u117 117),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1655,Z6618,Z1655,Z1655⟩,Z2438⟩,⟨⟨Z294,Z3830,Z294,Z294⟩,⟨(R u84 Z1008 84),(R (R Z5690 u56 56) u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u99 Z1845 99),(R Z7413 u28 28),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u99 Z2658 99)⟩,⟨⟨Z459,(R (R Z4504 u56 56) u120 120),Z459,Z459⟩,⟨Z1182,Z5817,Z1182,Z1182⟩,(R u71 Z2018 71),(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z654,Z5036,Z654,Z654⟩,⟨(R u76 Z1423 76),Z6126,(R u76 Z1423 76),(R u76 Z1423 76)⟩,(R u99 Z2233 99),Z3373⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z859,Z5474,Z859,Z859⟩,⟨(R u65 Z1703 65),(R Z6846 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u108 Z2486 108)⟩,⟨⟨(R u71 Z324 71),Z3881,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1046,Z5723,Z1046,Z1046⟩,⟨Z1871,(R Z7588 u28 28),Z1871,Z1871⟩,(R u84 Z2707 84)⟩,⟨⟨Z485,(R Z4607 u117 117),Z485,Z485⟩,⟨(R u57 Z1239 57),(R (R Z5844 u56 56) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2067,(R u121 Z3046 121)⟩,⟨⟨Z695,Z5215,Z695,Z695⟩,⟨(R u93 Z1484 93),Z6286,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u108 (R u76 Z2287 76) 108),Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3733,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z907,Z5587,Z907,Z907⟩,⟨Z1752,Z6900,Z1752,Z1752⟩,(R u57 Z2525 57)⟩,⟨⟨(R u7 Z343 7),(R Z4240 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1105,(R (R Z5758 u56 56) u120 120),Z1105,Z1105⟩,⟨(R u54 Z1930 54),(R Z7696 u28 28),(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u62 (R u54 Z2792 54) 62)⟩,⟨⟨(R u76 Z573 76),(R Z4689 u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1322,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1322,Z1322⟩,(R u121 Z2119 121),(R u126 Z3200 126)⟩,⟨⟨(R u7 Z723 7),(R (R Z5282 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1544 126),Z6394,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2345 u125 125),Z3472⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3776,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z952 84),(R (R Z5640 u56 56) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u99 Z1803 99),(R Z7072 u28 28),(R u99 Z1803 99),(R u99 Z1803 99)⟩,(R Z2607 u118 118)⟩,⟨⟨(R u1 Z398 1),(R Z4311 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),(R (R Z5793 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R Z1973 u118 118),(R (R Z2877 u117 117) u127 127)⟩,⟨⟨Z599,(R (R Z4934 u56 56) u120 120),Z599,Z599⟩,⟨Z1374,Z6006,Z1374,Z1374⟩,(R u108 Z2177 108),Z3319⟩,⟨⟨Z773,Z5343,Z773,Z773⟩,⟨(R u93 Z1590 93),Z6498,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2405,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3569,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z782,Z5356,Z782,Z782⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6530,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2411⟩,⟨⟨Z268,Z3789,Z268,Z268⟩,⟨(R u84 Z997 84),(R (R Z5650 u56 56) u120 120),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z7144,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,Z2613⟩,⟨⟨(R u65 Z424 65),Z4431,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1149 7),(R Z5803 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u7 Z1981 7),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u93 Z628 93),(R Z4987 u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1381,Z6030,Z1381,Z1381⟩,(R Z2212 u44 44),Z3328⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z823 1),(R (R Z5409 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1666 1),Z6682,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2451 u127 127)⟩,⟨⟨(R u7 Z305 7),Z3858,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1013 84),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u99 Z1850 99),(R Z7452 u28 28),(R u99 Z1850 99),(R u99 Z1850 99)⟩,Z2669⟩,⟨⟨(R u76 Z470 76),Z4531,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1206 u56 56),(R (R Z5825 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2030,Z3018⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5044 u56 56) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u84 Z1429 84),Z6162,(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R u108 Z2273 108),Z3384⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3696,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z892 84),Z5488,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1726,Z6887,Z1726,Z1726⟩,Z2495⟩,⟨⟨(R u71 Z332 71),Z4075,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1072 u117 117),(R (R Z5735 u56 56) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1898,(R Z7595 u28 28),Z1898,Z1898⟩,(R u54 Z2725 54)⟩,⟨⟨(R Z514 u12 12),(R Z4635 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1271 121),(R Z5852 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R Z2079 u120 120),(R Z3069 u127 127)⟩,⟨⟨Z703,(R Z5246 u127 127),Z703,Z703⟩,⟨(R (R u93 Z1496 93) u125 125),Z6318,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,(R (R Z2316 u46 46) u61 61),Z3446⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3750,(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨Z917,(R Z5604 u117 117),Z917,Z917⟩,⟨Z1758,Z6965,Z1758,Z1758⟩,(R u121 Z2548 121)⟩,⟨⟨(R u71 Z364 71),Z4264,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1119,(R Z5775 u117 117),Z1119,Z1119⟩,⟨(R u54 Z1940 54),(R Z7743 u28 28),(R u54 Z1940 54),(R u54 Z1940 54)⟩,Z2840⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1340,Z5958,Z1340,Z1340⟩,(R u121 Z2128 121),(R u126 Z3209 126)⟩,⟨⟨(R u71 Z740 71),(R (R Z5300 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1559,Z6418,Z1559,Z1559⟩,(R u126 Z2382 126),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3575,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z790 76),(R Z5369 u117 117),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1637,(R Z6558 u28 28),Z1637,Z1637⟩,Z2417⟩,⟨⟨Z287,Z3805,Z287,Z287⟩,⟨(R u84 Z1001 84),(R (R Z5660 u56 56) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1830,(R Z7252 u28 28),Z1830,Z1830⟩,(R u99 Z2642 99)⟩,⟨⟨(R u65 Z431 65),(R Z4467 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1165 71),(R (R Z5808 u56 56) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u7 Z1993 7),(R u121 Z2953 121)⟩,⟨⟨(R u93 Z635 93),Z5002,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1389,Z6070,Z1389,Z1389⟩,(R u108 Z2221 108),Z3351⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3652,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z845 65),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z6710,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,Z2463⟩,⟨⟨(R u7 Z315 7),Z3862,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z1017 84),Z5710,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u108 Z1855 108),Z7520,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R (R Z2691 u20 20) u56 56)⟩,⟨⟨(R u76 Z478 76),Z4555,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u84 Z1213 84),(R (R Z5835 u56 56) u120 120),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2052,(R u57 Z3022 57)⟩,⟨⟨Z681,(R (R (R Z5051 u56 56) u117 117) u120 120),Z681,Z681⟩,⟨(R u84 (R u76 Z1434 76) 84),Z6190,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R u108 (R u76 Z2278 76) 108),Z3390⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3712,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z899,Z5497,Z899,Z899⟩,⟨Z1739,(R Z6891 u28 28),Z1739,Z1739⟩,Z2500⟩,⟨⟨(R u7 Z336 7),Z4091,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u54 Z1080 54),(R Z5742 u127 127),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z1919,(R Z7650 u28 28),Z1919,Z1919⟩,Z2738⟩,⟨⟨(R u76 Z522 76),(R (R Z4661 u56 56) u120 120),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5859 u117 117) u127 127),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,Z2083,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z710 7),Z5261,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z6350,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R Z2321 u61 61),Z3454⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3757,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z941 u20 20),(R (R Z5614 u56 56) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1762,(R Z6993 u28 28),Z1762,Z1762⟩,(R u54 Z2572 54)⟩,⟨⟨(R u71 Z368 71),Z4279,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1127 u118 118),(R Z5782 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1957,(R Z7760 u28 28),Z1957,Z1957⟩,(R Z2848 u56 56)⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R (R Z4721 u56 56) u120 120),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1358,Z5974,Z1358,Z1358⟩,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z748 71),(R Z5308 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1574 u29 29),Z6446,(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u126 Z2390 126),Z3506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3610,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z798,Z5392,Z798,Z798⟩,⟨Z1642,Z6594,Z1642,Z1642⟩,Z2425⟩,⟨⟨Z291,Z3823,Z291,Z291⟩,⟨(R u84 Z1005 84),(R (R Z5677 u56 56) u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z1839 u35 35) u44 44),Z7306,(R (R Z1839 u35 35) u44 44),(R (R Z1839 u35 35) u44 44)⟩,(R u99 Z2651 99)⟩,⟨⟨Z447,(R Z4497 u117 117),Z447,Z447⟩,⟨(R u71 Z1172 71),(R (R Z5814 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u71 Z2012 71),(R u121 Z2961 121)⟩,⟨⟨Z647,(R (R Z5026 u56 56) u120 120),Z647,Z647⟩,⟨Z1393,Z6098,Z1393,Z1393⟩,(R u99 Z2226 99),Z3357⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3665,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z853 65),Z5458,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z6808 u28 28),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨⟨(R u71 Z320 71),Z3868,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1021 84),Z5719,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R u108 Z1862 108),(R Z7530 u28 28),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u84 Z2701 84)⟩,⟨⟨(R u76 Z482 76),(R Z4587 u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u84 Z1225 84),(R (R Z5840 u56 56) u120 120),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R Z2056 u56 56),(R u57 Z3032 57)⟩,⟨⟨Z689,Z5202,Z689,Z689⟩,⟨(R u84 Z1438 84),Z6226,(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u108 (R u76 Z2283 76) 108),Z3424⟩⟩,⟨⟨⟨Z87,Z3718,Z87,Z87⟩,⟨(R u84 Z904 84),(R (R Z5506 u56 56) u120 120),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1746,Z6896,Z1746,Z1746⟩,(R u57 Z2512 57)⟩,⟨⟨(R u7 Z340 7),(R Z4119 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u54 Z1089 54),(R (R Z5750 u56 56) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z1924,(R Z7691 u28 28),Z1924,Z1924⟩,(R u62 (R u54 Z2781 54) 62)⟩,⟨⟨(R u76 Z529 76),(R (R Z4681 u56 56) u120 120),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5866 u56 56) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u121 Z2112 121),Z3115⟩,⟨⟨(R u7 Z719 7),(R Z5273 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u126 Z1539 126),Z6370,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2336,Z3469⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3762,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z947 84),Z5632,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u99 Z1794 99),(R Z7000 u28 28),(R u99 Z1794 99),(R u99 Z1794 99)⟩,(R Z2584 u58 58)⟩,⟨⟨Z387,(R (R Z4301 u56 56) u120 120),Z387,Z387⟩,⟨(R u7 Z1135 7),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1965,Z7834,Z1965,Z1965⟩,(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨⟨(R u108 (R u76 Z591 76) 108),Z4931,(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1368,(R Z5990 u28 28),Z1368,Z1368⟩,(R (R (R Z2162 u44 44) u46 46) u58 58),(R u126 Z3306 126)⟩,⟨⟨Z762,Z5319,Z762,Z762⟩,⟨(R u93 Z1581 93),Z6482,(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2401,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3615,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z808,(R (R Z5400 u56 56) u120 120),Z808,Z808⟩,⟨Z1656,Z6622,Z1656,Z1656⟩,Z2440⟩,⟨⟨Z295,Z3833,Z295,Z295⟩,⟨(R u84 Z1009 84),Z5693,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u108 (R u99 Z1846 99) 108),Z7418,(R u108 (R u99 Z1846 99) 108),(R u108 (R u99 Z1846 99) 108)⟩,(R u99 Z2659 99)⟩,⟨⟨(R Z461 u12 12),Z4519,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1184,(R (R Z5820 u56 56) u120 120),Z1184,Z1184⟩,(R u71 Z2019 71),(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z657,(R (R Z5039 u56 56) u120 120),Z657,Z657⟩,⟨(R u84 Z1425 84),(R Z6130 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R u108 Z2269 108),Z3375⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,(R (R Z5478 u56 56) u120 120),Z864,Z864⟩,⟨(R u65 Z1704 65),(R Z6847 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u108 Z2487 108)⟩,⟨⟨(R u71 Z325 71),Z3882,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1049 u29 29),Z5726,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1879,(R Z7589 u28 28),Z1879,Z1879⟩,(R u84 Z2708 84)⟩,⟨⟨Z486,(R Z4608 u117 117),Z486,Z486⟩,⟨(R u57 Z1245 57),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2069,(R u121 Z3048 121)⟩,⟨⟨Z699,(R (R Z5219 u56 56) u120 120),Z699,Z699⟩,⟨(R u93 Z1485 93),Z6294,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u108 (R u76 Z2288 76) 108),Z3430⟩⟩,⟨⟨⟨Z141,Z3735,Z141,Z141⟩,⟨Z908,(R (R Z5595 u56 56) u120 120),Z908,Z908⟩,⟨Z1754,(R Z6922 u28 28),Z1754,Z1754⟩,(R u121 Z2535 121)⟩,⟨⟨(R u7 Z344 7),(R (R Z4243 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1108,(R (R Z5765 u56 56) u120 120),Z1108,Z1108⟩,⟨Z1931,(R Z7736 u28 28),Z1931,Z1931⟩,(R (R u54 Z2795 54) u56 56)⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z4697 u56 56) u120 120),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨Z1336,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1336,Z1336⟩,(R u121 Z2121 121),(R u126 Z3202 126)⟩,⟨⟨(R u7 Z725 7),(R (R Z5289 u56 56) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1545 126),Z6398,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R Z2346 u125 125),Z3475⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3780,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z954,Z5641,Z954,Z954⟩,⟨(R u99 Z1805 99),(R Z7097 u28 28),(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R Z2608 u118 118)⟩,⟨⟨(R u65 Z415 65),Z4339,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1143 7),Z5794,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z1974 u118 118),(R u57 Z2940 57)⟩,⟨⟨(R Z620 u29 29),Z4937,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1375,Z6010,Z1375,Z1375⟩,Z2180,Z3321⟩,⟨⟨Z774,Z5344,Z774,Z774⟩,⟨(R u93 Z1591 93),Z6502,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2406,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3570,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z783 u12 12),(R (R Z5360 u56 56) u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6538 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2412⟩,⟨⟨Z269,Z3795,Z269,Z269⟩,⟨(R u84 Z998 84),Z5655,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u99 (R Z1816 u67 67) 99),Z7187,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,Z2620⟩,⟨⟨(R u65 Z427 65),Z4439,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1158 71),(R (R Z5804 u56 56) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u7 Z1986 7),(R u121 Z2949 121)⟩,⟨⟨Z629,(R (R Z4988 u56 56) u120 120),Z629,Z629⟩,⟨Z1384,Z6046,Z1384,Z1384⟩,(R (R Z2213 u35 35) u44 44),Z3337⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3633,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z825 1),(R Z5411 u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u1 Z1668 1),Z6686,(R u1 Z1668 1),(R u1 Z1668 1)⟩,(R Z2452 u127 127)⟩,⟨⟨(R u7 Z306 7),Z3859,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1014 84),(R (R Z5704 u117 117) u127 127),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u99 Z1851 99),(R Z7491 u28 28),(R u99 Z1851 99),(R u99 Z1851 99)⟩,Z2674⟩,⟨⟨Z473,Z4532,Z473,Z473⟩,⟨(R (R Z1207 u20 20) u56 56),(R Z5827 u127 127),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,Z2035,(R u57 Z3019 57)⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5045,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u76 Z1430 76),Z6174,(R u76 Z1430 76),(R u76 Z1430 76)⟩,(R u108 Z2274 108),Z3385⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3707,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z894 84),(R (R Z5491 u56 56) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1729,Z6888,Z1729,Z1729⟩,(R u108 Z2497 108)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4079,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1076,Z5736,Z1076,Z1076⟩,⟨Z1899,(R Z7596 u28 28),Z1899,Z1899⟩,(R u54 Z2726 54)⟩,⟨⟨(R Z515 u12 12),(R (R Z4639 u56 56) u120 120),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5854 u56 56) u120 120),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R Z2080 u120 120),Z3071⟩,⟨⟨Z704,Z5247,Z704,Z704⟩,⟨(R (R u93 Z1497 93) u125 125),Z6330,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,(R (R Z2318 u46 46) u61 61),Z3449⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z3752,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z935,(R (R Z5605 u56 56) u120 120),Z935,Z935⟩,⟨Z1759,(R Z6972 u28 28),Z1759,Z1759⟩,Z2560⟩,⟨⟨(R u71 Z365 71),Z4267,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1124 u118 118),(R (R Z5776 u56 56) u120 120),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1951,(R Z7746 u28 28),Z1951,Z1951⟩,Z2842⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1341,Z5962,Z1341,Z1341⟩,Z2131,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u71 Z742 71),Z5301,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1560,Z6430,Z1560,Z1560⟩,(R u126 Z2384 126),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3579,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z795 76),(R (R Z5370 u56 56) u120 120),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1639,(R Z6562 u28 28),Z1639,Z1639⟩,Z2418⟩,⟨⟨Z288,Z3806,Z288,Z288⟩,⟨(R u84 Z1002 84),Z5661,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1831,(R Z7254 u28 28),Z1831,Z1831⟩,(R u99 Z2645 99)⟩,⟨⟨Z436,Z4477,Z436,Z436⟩,⟨(R u71 Z1167 71),(R Z5810 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u7 Z1997 7),(R u121 Z2955 121)⟩,⟨⟨Z638,(R Z5008 u117 117),Z638,Z638⟩,⟨Z1390,Z6082,Z1390,Z1390⟩,(R u108 Z2222 108),Z3352⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3656,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z847 65),Z5436,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1692 65),Z6713,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨⟨(R u7 Z316 7),Z3863,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1018 84),Z5711,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u108 Z1858 108),(R Z7525 u28 28),(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2694⟩,⟨⟨(R u76 Z479 76),Z4559,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u84 Z1219 84),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R Z2053 u56 56),(R u57 Z3029 57)⟩,⟨⟨Z683,(R (R Z5054 u56 56) u120 120),Z683,Z683⟩,⟨(R u84 Z1435 84),(R Z6194 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R u108 Z2279 108),Z3413⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3713,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z901 84),(R (R Z5500 u56 56) u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1741,Z6892,Z1741,Z1741⟩,Z2504⟩,⟨⟨(R u7 Z337 7),Z4095,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1082,(R (R Z5744 u56 56) u120 120),Z1082,Z1082⟩,⟨(R Z1920 u117 117),(R Z7651 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R Z2745 u61 61)⟩,⟨⟨(R u76 Z523 76),(R (R Z4663 u56 56) u120 120),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R Z5860 u56 56) u120 120),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u57 Z2086 57),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z713 7),(R Z5264 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u126 (R u93 Z1533 93) 126),Z6358,(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,Z2325,Z3455⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),Z3758,(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R Z942 u20 20),Z5618,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1763,(R Z6995 u28 28),Z1763,Z1763⟩,(R u54 Z2573 54)⟩,⟨⟨(R u71 Z369 71),Z4283,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1128 u118 118),(R (R (R Z5783 u56 56) u117 117) u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1959,(R Z7761 u28 28),Z1959,Z1959⟩,(R Z2849 u56 56)⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R Z4723 u56 56) u120 120),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R Z1363 u28 28),Z5978,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z749 71),(R (R Z5310 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1577 u29 29),Z6450,(R Z1577 u29 29),(R Z1577 u29 29)⟩,(R u126 Z2391 126),Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3611,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z799,(R (R Z5394 u56 56) u120 120),Z799,Z799⟩,⟨Z1653,Z6606,Z1653,Z1653⟩,Z2428⟩,⟨⟨Z292,Z3824,Z292,Z292⟩,⟨(R u84 Z1006 84),Z5678,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R Z1840 u35 35) u44 44),(R Z7322 u28 28),(R (R Z1840 u35 35) u44 44),(R (R Z1840 u35 35) u44 44)⟩,(R u99 Z2655 99)⟩,⟨⟨Z450,(R (R Z4501 u56 56) u120 120),Z450,Z450⟩,⟨(R u71 Z1174 71),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u71 Z2013 71),(R u121 Z2962 121)⟩,⟨⟨Z652,(R Z5032 u117 117),Z652,Z652⟩,⟨Z1421,Z6102,Z1421,Z1421⟩,(R u99 Z2230 99),Z3359⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3666,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),(R (R Z5461 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z6840 u28 28),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u108 Z2481 108)⟩,⟨⟨(R u71 Z321 71),Z3875,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1022 84),(R Z5721 u117 117),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1863,(R Z7568 u28 28),Z1863,Z1863⟩,(R u84 Z2702 84)⟩,⟨⟨Z483,Z4591,Z483,Z483⟩,⟨(R Z1232 u120 120),Z5841,(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2057,(R u57 Z3033 57)⟩,⟨⟨Z692,(R Z5204 u117 117),Z692,Z692⟩,⟨(R u76 Z1439 76),(R Z6254 u28 28),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R u108 (R u76 Z2284 76) 108),Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3719,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z905 84),(R (R (R Z5507 u56 56) u120 120) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1749,Z6898,Z1749,Z1749⟩,(R u57 Z2518 57)⟩,⟨⟨(R u7 Z341 7),Z4204,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u54 Z1092 54),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1925,(R Z7692 u28 28),Z1925,Z1925⟩,(R u62 (R u54 Z2789 54) 62)⟩,⟨⟨Z535,(R (R Z4683 u56 56) u120 120),Z535,Z535⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R (R Z5867 u56 56) u120 120) u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u121 Z2115 121),(R u108 Z3116 108)⟩,⟨⟨(R u7 Z720 7),(R (R Z5274 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1541 126),Z6382,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2342 u125 125),Z3470⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3763,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z948 84),Z5633,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u99 Z1797 99),Z7052,(R u99 Z1797 99),(R u99 Z1797 99)⟩,Z2589⟩,⟨⟨(R u1 Z389 1),(R (R Z4303 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1137 7),Z5790,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1968,Z7847,Z1968,Z1968⟩,(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨⟨(R u108 (R u76 Z592 76) 108),Z4932,(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨Z1369,Z5994,Z1369,Z1369⟩,(R u108 Z2164 108),(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z768,Z5320,Z768,Z768⟩,⟨(R u93 Z1582 93),Z6486,(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2402,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3616,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z811,(R Z5404 u117 117),Z811,Z811⟩,⟨Z1657,Z6662,Z1657,Z1657⟩,(R Z2448 u127 127)⟩,⟨⟨Z296,Z3835,Z296,Z296⟩,⟨(R u84 Z1010 84),(R (R Z5695 u56 56) u120 120),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u99 Z1847 99),(R Z7434 u28 28),(R u99 Z1847 99),(R u99 Z1847 99)⟩,Z2661⟩,⟨⟨(R Z462 u12 12),Z4523,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1196,Z5821,Z1196,Z1196⟩,(R u99 (R u71 Z2021 71) 99),(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z663,Z5040,Z663,Z663⟩,⟨(R u76 Z1426 76),Z6134,(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R u108 Z2270 108),Z3376⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3690,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z882,Z5479,Z882,Z882⟩,⟨Z1712,Z6884,Z1712,Z1712⟩,Z2489⟩,⟨⟨(R u71 Z326 71),Z3883,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u93 Z1051 93),(R (R Z5729 u56 56) u120 120),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1893,(R Z7591 u28 28),Z1893,Z1893⟩,(R Z2713 u120 120)⟩,⟨⟨Z491,(R (R Z4611 u56 56) u120 120),Z491,Z491⟩,⟨(R u121 Z1265 121),(R Z5848 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2071,(R u121 Z3058 121)⟩,⟨⟨Z700,Z5236,Z700,Z700⟩,⟨(R u93 Z1487 93),Z6298,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u108 Z2289 108),Z3441⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3737,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z909,(R Z5597 u127 127),Z909,Z909⟩,⟨Z1755,(R Z6936 u28 28),Z1755,Z1755⟩,(R u121 Z2541 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z4244 u56 56) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1110,Z5768,Z1110,Z1110⟩,⟨(R u54 Z1934 54),(R Z7738 u28 28),(R u54 Z1934 54),(R u54 Z1934 54)⟩,Z2825⟩,⟨⟨(R u76 Z577 76),(R (R Z4699 u56 56) u120 120),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1337,(R (R Z5871 u117 117) u127 127),Z1337,Z1337⟩,(R u121 Z2123 121),(R u126 Z3203 126)⟩,⟨⟨(R u71 Z733 71),Z5292,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1546 126),Z6406,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2347 u125 125),Z3491⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3782,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z958,(R Z5642 u127 127),Z958,Z958⟩,⟨(R u99 Z1808 99),Z7115,(R u99 Z1808 99),(R u99 Z1808 99)⟩,Z2610⟩,⟨⟨(R u65 Z418 65),Z4343,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1145 7),Z5796,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z1975 u118 118),(R u57 Z2941 57)⟩,⟨⟨Z621,Z4947,Z621,Z621⟩,⟨Z1376,Z6018,Z1376,Z1376⟩,Z2187,Z3323⟩,⟨⟨Z778,Z5345,Z778,Z778⟩,⟨(R Z1604 u127 127),Z6514,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z2407,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3572,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z784 u12 12),(R Z5362 u127 127),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6546 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2413⟩,⟨⟨Z270,Z3799,Z270,Z270⟩,⟨(R u84 Z999 84),Z5656,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z7201,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R Z2634 u35 35)⟩,⟨⟨(R u65 Z428 65),Z4443,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1161 71),Z5805,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u7 Z1987 7),(R u121 Z2951 121)⟩,⟨⟨(R u93 Z631 93),Z4991,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1387,Z6050,Z1387,Z1387⟩,(R u108 (R u99 Z2217 99) 108),Z3339⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3635,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u65 Z840 65),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1669 1),Z6702,(R u1 Z1669 1),(R u1 Z1669 1)⟩,(R Z2453 u127 127)⟩,⟨⟨(R u7 Z312 7),Z3860,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u84 Z1015 84),(R (R Z5705 u56 56) u120 120),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u108 (R u99 Z1852 99) 108),(R Z7502 u28 28),(R u108 (R u99 Z1852 99) 108),(R u108 (R u99 Z1852 99) 108)⟩,Z2680⟩,⟨⟨Z476,(R (R Z4543 u56 56) u120 120),Z476,Z476⟩,⟨(R u84 Z1209 84),(R (R Z5829 u56 56) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2041,(R u57 Z3020 57)⟩,⟨⟨Z679,(R (R Z5048 u56 56) u120 120),Z679,Z679⟩,⟨(R u84 Z1431 84),Z6178,(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u108 (R u76 Z2275 76) 108),Z3386⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3708,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z895,(R Z5495 u117 117),Z895,Z895⟩,⟨Z1734,Z6889,Z1734,Z1734⟩,(R u108 Z2498 108)⟩,⟨⟨Z334,Z4083,Z334,Z334⟩,⟨Z1077,(R (R Z5740 u56 56) u120 120),Z1077,Z1077⟩,⟨Z1902,(R Z7633 u28 28),Z1902,Z1902⟩,Z2731⟩,⟨⟨(R Z518 u12 12),(R (R Z4640 u56 56) u120 120),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1276 121),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2081 u120 120),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨Z705,(R Z5254 u117 117),Z705,Z705⟩,⟨(R (R u93 Z1498 93) u125 125),Z6338,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R (R Z2319 u46 46) u61 61),Z3451⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z3754,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R Z938 u20 20),Z5610,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1760,Z6980,Z1760,Z1760⟩,(R u54 Z2561 54)⟩,⟨⟨(R u71 Z366 71),Z4271,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1125 u118 118),Z5777,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1954,(R Z7754 u28 28),Z1954,Z1954⟩,Z2843⟩,⟨⟨(R u76 Z583 76),(R Z4713 u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1353,Z5966,Z1353,Z1353⟩,Z2136,Z3231⟩,⟨⟨(R u71 Z745 71),(R (R Z5304 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1562,Z6438,Z1562,Z1562⟩,(R u126 Z2386 126),Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3606,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z796 76),(R (R Z5379 u56 56) u120 120),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1640,(R Z6566 u28 28),Z1640,Z1640⟩,Z2420⟩,⟨⟨Z289,Z3810,Z289,Z289⟩,⟨(R u84 Z1003 84),(R (R Z5669 u56 56) u120 120),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1834,(R Z7256 u28 28),Z1834,Z1834⟩,(R u99 Z2647 99)⟩,⟨⟨Z440,Z4483,Z440,Z440⟩,⟨(R u71 Z1169 71),(R (R (R Z5811 u56 56) u117 117) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u71 Z2007 71),(R u121 Z2956 121)⟩,⟨⟨(R u93 Z641 93),(R (R Z5009 u56 56) u120 120),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1391,Z6090,Z1391,Z1391⟩,(R u108 (R u99 Z2223 99) 108),Z3353⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3661,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z849 65),(R (R Z5440 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1694 65),Z6746,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨⟨(R u7 Z317 7),Z3864,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1019 84),(R (R Z5714 u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u108 Z1859 108),(R Z7526 u28 28),(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2695⟩,⟨⟨(R u76 Z480 76),(R (R Z4579 u56 56) u120 120),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u84 Z1220 84),(R Z5837 u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R Z2054 u56 56),(R u57 Z3030 57)⟩,⟨⟨Z684,(R (R (R Z5055 u56 56) u120 120) u127 127),Z684,Z684⟩,⟨(R u76 Z1436 76),Z6202,(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R u108 (R u76 Z2281 76) 108),Z3415⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3715,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z902 84),(R Z5502 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1743,Z6893,Z1743,Z1743⟩,Z2507⟩,⟨⟨(R u7 Z338 7),Z4099,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u54 Z1083 54),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R Z1921 u117 117),Z7679,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u62 (R u54 Z2777 54) 62)⟩,⟨⟨(R u76 Z525 76),Z4667,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1288,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1288,Z1288⟩,(R u57 Z2089 57),(R u108 Z3105 108)⟩,⟨⟨(R u7 Z714 7),(R (R Z5265 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6362 u28 28),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,Z2332,Z3456⟩⟩,⟨⟨⟨Z194,Z3759,Z194,Z194⟩,⟨Z943,(R (R Z5622 u56 56) u120 120),Z943,Z943⟩,⟨Z1764,(R Z6996 u28 28),Z1764,Z1764⟩,Z2576⟩,⟨⟨(R u71 Z370 71),Z4289,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1129,(R Z5784 u117 117),Z1129,Z1129⟩,⟨Z1961,(R Z7762 u28 28),Z1961,Z1961⟩,(R Z2850 u56 56)⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z4724 u56 56) u120 120),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R Z1364 u28 28),Z5982,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R Z2160 u44 44) u58 58),(R u126 Z3302 126)⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1579 u29 29),(R Z6454 u28 28),(R Z1579 u29 29),(R Z1579 u29 29)⟩,(R u126 Z2393 126),Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3613,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z800,(R Z5396 u127 127),Z800,Z800⟩,⟨Z1654,Z6610,Z1654,Z1654⟩,Z2429⟩,⟨⟨Z293,Z3825,Z293,Z293⟩,⟨(R u84 Z1007 84),(R (R Z5684 u56 56) u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1842 u35 35) u44 44),(R Z7357 u28 28),(R (R Z1842 u35 35) u44 44),(R (R Z1842 u35 35) u44 44)⟩,(R u99 Z2656 99)⟩,⟨⟨Z457,(R (R Z4503 u56 56) u120 120),Z457,Z457⟩,⟨(R u71 Z1175 71),(R Z5816 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u99 (R u71 Z2016 71) 99),(R u121 Z2963 121)⟩,⟨⟨Z653,(R (R Z5033 u56 56) u120 120),Z653,Z653⟩,⟨(R u84 Z1422 84),Z6118,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u99 Z2232 99),Z3372⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),(R (R Z5470 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z6843 u28 28),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,(R u108 Z2485 108)⟩,⟨⟨(R u71 Z322 71),Z3880,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1044 u29 29),(R (R Z5722 u56 56) u120 120),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u108 Z1864 108),(R Z7578 u28 28),(R u108 Z1864 108),(R u108 Z1864 108)⟩,Z2706⟩,⟨⟨Z484,Z4595,Z484,Z484⟩,⟨Z1235,(R Z5842 u127 127),Z1235,Z1235⟩,Z2058,(R u57 Z3034 57)⟩,⟨⟨Z693,(R (R Z5205 u56 56) u120 120),Z693,Z693⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6282,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R u108 (R u76 Z2286 76) 108),Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3722,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z906 84),(R Z5508 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1750,Z6899,Z1750,Z1750⟩,(R u57 Z2524 57)⟩,⟨⟨(R u7 Z342 7),(R Z4237 u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1103,(R Z5752 u127 127),Z1103,Z1103⟩,⟨Z1928,(R Z7694 u28 28),Z1928,Z1928⟩,(R u62 (R u54 Z2790 54) 62)⟩,⟨⟨(R Z545 u67 67),(R (R Z4684 u56 56) u120 120),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5868 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u121 Z2117 121),Z3119⟩,⟨⟨(R u7 Z722 7),Z5275,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1542 126),Z6390,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2344 u125 125),Z3471⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3764,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z950 84),(R (R Z5635 u56 56) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u99 Z1799 99),(R Z7058 u28 28),(R u99 Z1799 99),(R u99 Z1799 99)⟩,Z2602⟩,⟨⟨(R u1 Z392 1),(R (R Z4304 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1139 7),(R Z5792 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z1971 u118 118),(R (R Z2876 u120 120) u127 127)⟩,⟨⟨(R u76 Z593 76),(R Z4933 u117 117),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1372,Z5998,Z1372,Z1372⟩,(R u108 Z2166 108),Z3318⟩,⟨⟨Z772,(R (R Z5324 u56 56) u120 120),Z772,Z772⟩,⟨Z1585,(R Z6494 u28 28),Z1585,Z1585⟩,Z2404,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3618,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R (R Z5405 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1658,Z6666,Z1658,Z1658⟩,Z2449⟩,⟨⟨Z298,Z3840,Z298,Z298⟩,⟨(R u84 Z1011 84),Z5696,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u99 Z1848 99),(R Z7445 u28 28),(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z2666⟩,⟨⟨(R u76 Z467 76),Z4527,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1203 u20 20),Z5823,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u99 (R u71 Z2022 71) 99),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5042,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1427,Z6138,Z1427,Z1427⟩,(R u108 Z2271 108),Z3380⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3691,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z887 u20 20),(R Z5480 u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1723,Z6885,Z1723,Z1723⟩,Z2490⟩,⟨⟨(R u71 Z330 71),Z3885,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1054 93),Z5732,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1894,(R Z7592 u28 28),Z1894,Z1894⟩,(R u54 Z2722 54)⟩,⟨⟨Z493,(R Z4619 u127 127),Z493,Z493⟩,⟨(R u121 (R u93 Z1268 93) 121),(R (R Z5850 u56 56) u120 120),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,(R Z2077 u120 120),(R u121 Z3059 121)⟩,⟨⟨Z701,(R Z5243 u117 117),Z701,Z701⟩,⟨(R u93 Z1490 93),Z6306,(R u93 Z1490 93),(R u93 Z1490 93)⟩,Z2295,Z3443⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3739,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z910,Z5598,Z910,Z910⟩,⟨Z1756,Z6957,Z1756,Z1756⟩,(R u121 Z2542 121)⟩,⟨⟨(R u71 Z362 71),(R Z4249 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1114,(R Z5770 u117 117),Z1114,Z1114⟩,⟨(R u54 Z1936 54),(R Z7740 u28 28),(R u54 Z1936 54),(R u54 Z1936 54)⟩,Z2836⟩,⟨⟨(R u76 Z578 76),(R (R Z4700 u56 56) u120 120),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1338,(R (R (R Z5872 u56 56) u120 120) u127 127),Z1338,Z1338⟩,(R u121 Z2125 121),(R u126 Z3205 126)⟩,⟨⟨(R u71 Z736 71),(R Z5294 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1553,(R Z6410 u28 28),Z1553,Z1553⟩,(R u126 Z2377 126),Z3495⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3783,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z961,(R Z5646 u127 127),Z961,Z961⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z7132 u28 28),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R Z2611 u118 118)⟩,⟨⟨(R u65 Z421 65),(R (R Z4359 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1146 7),(R (R Z5799 u56 56) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z1976 u118 118),(R u57 Z2946 57)⟩,⟨⟨(R Z625 u29 29),(R (R Z4949 u56 56) u120 120),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1378,Z6022,Z1378,Z1378⟩,Z2189,Z3325⟩,⟨⟨(R Z779 u12 12),Z5347,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1606,Z6522,Z1606,Z1606⟩,Z2408,Z3564⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29589 ok29589)
