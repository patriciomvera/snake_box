import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s26993 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144013270459334708) (lf 90117) (lf 90117)) (node (lf 1441956) (lf 9150539923744552026166) (lf 1441956) (lf 1441956)) (node (lf 48933972254741) (lf 8781415875692177211418) (lf 48933972254741) (lf 48933972254741)) (lf 8523800663)) (node (node (lf 112711552966797) (lf 1026943869403299936) (lf 112711552966797) (lf 112711552966797)) (node (lf 3557187619) (lf 8412697198885266473044) (lf 3557187619) (lf 3557187619)) (lf 1794139) (lf 3178761)) (node (node (lf 14295670933) (lf 7896017206044386557996) (lf 14295670933) (lf 14295670933)) (node (lf 139650796044470) (lf 134701985955848) (lf 139650796044470) (lf 139650796044470)) (lf 1153045214564942040) (lf 3227973)) (node (node (lf 2214846491) (lf 8264979113515059462196) (lf 2214846491) (lf 2214846491)) (node (lf 120410416455883) (lf 7305604284502109274124) (lf 120410416455883) (lf 120410416455883)) (lf 130857051963562) (lf 3359103))) (node (node (node (lf 1597575) (lf 1144014369970962486) (lf 1597575) (lf 1597575)) (node (lf 97318390292645) (lf 9150666024534118629430) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106488855) (lf 747685506053357600) (lf 48934106488855) (lf 48934106488855)) (lf 2039929)) (node (node (lf 1187975) (lf 1117019159478976523) (lf 1187975) (lf 1187975)) (node (lf 105015642742935) (lf 8855419057754612645974) (lf 105015642742935) (lf 105015642742935)) (lf 990912328639266970) (lf 3195157)) (node (node (lf 963870385950048390) (lf 9371765739143089799212) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 13624729795) (lf 1103512762401538096) (lf 13624729795) (lf 13624729795)) (lf 1859779) (lf 3391829)) (node (node (lf 15100813457) (lf 8043735278220454035508) (lf 15100813457) (lf 15100813457)) (node (lf 44535388872717) (lf 7010528436916257636364) (lf 44535388872717) (lf 44535388872717)) (lf 16175194287) (lf 963856091224653852))) (node (node (node (lf 13221601413) (lf 1035940071326973963) (lf 13221601413) (lf 13221601413)) (node (lf 3288719399) (lf 8855464078357723643962) (lf 3288719399) (lf 3288719399)) (node (lf 135804116066455) (lf 1071947978161913894) (lf 135804116066455) (lf 135804116066455)) (lf 140753864720572)) (node (node (lf 11879456909) (lf 8264952078723155656732) (lf 11879456909) (lf 11879456909)) (node (lf 1414164371814629402) (lf 9372062999808240975958) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 69825498701911) (lf 3211553)) (node (node (lf 120409073868947) (lf 8855401020266358947884) (lf 120409073868947) (lf 120409073868947)) (node (lf 15369674949) (lf 999903577189629960) (lf 15369674949) (lf 15369674949)) (lf 57731273252903) (lf 3375457)) (node (node (lf 12148056227) (lf 8486484157588052852788) (lf 12148056227) (lf 12148056227)) (node (lf 6375989323) (lf 7969903243938975268876) (lf 6375989323) (lf 6375989323)) (lf 62129856913457) (lf 918828887084204043))) (node (node (node (lf 145136608681990) (lf 1008923973335646294) (lf 145136608681990) (lf 145136608681990)) (node (lf 12819226791) (lf 8486529206778466173004) (lf 12819226791) (lf 12819226791)) (node (lf 15101272279) (lf 8191327255104513048646) (lf 15101272279) (lf 15101272279)) (lf 1153061708850118846)) (node (node (lf 46732801122323) (lf 9150548916650155622428) (lf 46732801122323) (lf 46732801122323)) (node (lf 12685058205) (lf 9150612004428334268512) (lf 12685058205) (lf 12685058205)) (lf 1144037465621479638) (lf 3375413)) (node (node (lf 88521223397517) (lf 9372026947921477763116) (lf 88521223397517) (lf 88521223397517)) (node (lf 14430101703) (lf 7305577262904345001996) (lf 14430101703) (lf 14430101703)) (lf 1108016365720617126) (lf 3482023)) (node (node (lf 10847144912192639614982) (lf 9150666023434607001652) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5839167571) (lf 8191327228716233981974) (lf 5839167571) (lf 5839167571)) (lf 2023669) (lf 837768490630152203)))) (node (node (node (node (lf 155659) (lf 954863185621057590) (lf 155659) (lf 155659)) (node (lf 10994520702000933650442) (lf 8265123229802647207990) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1531272257522401300) (lf 8191147086930162090010) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 7986667575)) (node (node (lf 918828892453707908) (lf 1117015861950873696) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3557072917) (lf 9150593983432754987092) (lf 3557072917) (lf 3557072917)) (lf 1558297154224209946) (lf 3293449)) (node (node (lf 117110136283269) (lf 8855247897879028072492) (lf 117110136283269) (lf 117110136283269)) (node (lf 516129) (lf 1103478675124649996) (lf 516129) (lf 516129)) (lf 1153045214564909216) (lf 3293511)) (node (node (lf 4228112411) (lf 9150422829054728552500) (lf 4228112411) (lf 4228112411)) (node (lf 14698520779) (lf 8191048000041778364428) (lf 14698520779) (lf 14698520779)) (lf 827469) (lf 3506559))) (node (node (node (lf 873787397950718084) (lf 963872580610506763) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 95119232770189) (lf 8855355991966666555450) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215052822) (lf 792721500716531744) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 141303956299993)) (node (node (lf 1695879) (lf 1144046255204073483) (lf 1695879) (lf 1695879)) (node (lf 104465886920854) (lf 8486511197877514797142) (lf 104465886920854) (lf 104465886920854)) (lf 14832853197) (lf 3277079)) (node (node (lf 10738647188) (lf 9371783753541599313964) (lf 10738647188) (lf 10738647188)) (node (lf 15235375299) (lf 134703731048522) (lf 15235375299) (lf 15235375299)) (lf 7047258181) (lf 3359063)) (node (node (lf 2885984291) (lf 8855392017465150701620) (lf 2885984291) (lf 2885984291)) (node (lf 112713566560397) (lf 7969759128750899150860) (lf 112713566560397) (lf 112713566560397)) (lf 17114718439) (lf 1026906483658555403))) (node (node (node (lf 1105927) (lf 1144026463994478603) (lf 1105927) (lf 1105927)) (node (lf 4228243499) (lf 9150666026733141884986) (lf 4228243499) (lf 4228243499)) (node (lf 9076770979996205891734) (lf 7305766430581369323562) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 1720444884563640414)) (node (node (lf 1543675923) (lf 9150395794262824747036) (lf 1543675923) (lf 1543675923)) (node (lf 105016045559963) (lf 9150593986731289870426) (lf 105016045559963) (lf 105016045559963)) (lf 105785658223678075989245982) (lf 3227943)) (node (node (lf 119859250946194) (lf 8412724198492798189612) (lf 119859250946194) (lf 119859250946194)) (node (lf 117111747289221) (lf 999917870841004040) (lf 117111747289221) (lf 117111747289221)) (lf 108203214755541699262988326) (lf 3514795)) (node (node (lf 12148121765) (lf 8412724202890844700724) (lf 12148121765) (lf 12148121765)) (node (lf 7449862223) (lf 999876089399083020) (lf 7449862223) (lf 7449862223)) (lf 62129454063665) (lf 981879282806915083))) (node (node (node (lf 614411) (lf 1035945568885194763) (lf 614411) (lf 614411)) (node (lf 7583703085) (lf 8855473095452583051340) (lf 7583703085) (lf 7583703085)) (node (lf 1777879) (lf 130849266532432) (lf 1777879) (lf 1777879)) (lf 17249067249)) (node (node (lf 10182981046450943836164) (lf 8486529180390187106332) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4228341815) (lf 9150666047623862812768) (lf 4228341815) (lf 4228341815)) (lf 1843297) (lf 3522869)) (node (node (lf 103914386186381) (lf 7822239241346715402292) (lf 103914386186381) (lf 103914386186381)) (node (lf 8486466157489704943750) (lf 8191020978444014092300) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 66528037642343) (lf 3506547)) (node (node (lf 12282290339) (lf 8043618185729653817398) (lf 12282290339) (lf 12282290339)) (node (lf 14430150867) (lf 7453205266386399789082) (lf 14430150867) (lf 14430150867)) (lf 2023635) (lf 963869285364187188)))) (node (node (node (node (lf 548883) (lf 981884783385329718) (lf 548883) (lf 548883)) (node (lf 12550774955) (lf 9371927874227233570870) (lf 12550774955) (lf 12550774955)) (node (lf 9003002018649834406084) (lf 8191210137324945391642) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 16712130743)) (node (node (lf 647185) (lf 1080989262411497483) (lf 647185) (lf 647185)) (node (lf 134153036538004) (lf 9371972926716181774420) (lf 134153036538004) (lf 134153036538004)) (lf 121510733373595) (lf 3326221)) (node (node (lf 10256777031044682629126) (lf 7527091331768779194412) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1597507) (lf 1103492969312894996) (lf 1597507) (lf 1597507)) (lf 6913024035) (lf 3244363)) (node (node (lf 6375858207) (lf 8043699249423435006004) (lf 6375858207) (lf 6375858207)) (node (lf 981897982156300482) (lf 7453205258689818394636) (lf 981897982156300482) (lf 981897982156300482)) (lf 69826572574823) (lf 810733703893778460))) (node (node (node (lf 2483101701) (lf 1116994971229945914) (lf 2483101701) (lf 2483101701)) (node (lf 103915460010125) (lf 9150539925943575281722) (lf 103915460010125) (lf 103915460010125)) (node (lf 135804250415303) (lf 8191210140623480274976) (lf 135804250415303) (lf 135804250415303)) (lf 136905708437720)) (node (node (lf 1140957193) (lf 8412490002516081475612) (lf 1140957193) (lf 1140957193)) (node (lf 1107989974220062870) (lf 8855464093750886432854) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 15101304989) (lf 3277083)) (node (node (lf 14496825492) (lf 9150503889449974857772) (lf 14496825492) (lf 14496825492)) (node (lf 13758931139) (lf 134706147213416) (lf 13758931139) (lf 13758931139)) (lf 134155788370116) (lf 3359067)) (node (node (lf 15235063971) (lf 8265105214304626065460) (lf 15235063971) (lf 15235063971)) (node (lf 990904631520952460) (lf 7453340366678639755276) (lf 990904631520952460) (lf 990904631520952460)) (lf 17114718383) (lf 1116978477548142603))) (node (node (node (lf 581639) (lf 1008922873824018516) (lf 581639) (lf 581639)) (node (lf 7449600047) (lf 8486457149184428113996) (lf 7449600047) (lf 7449600047)) (node (lf 53332287348821) (lf 8191210146121038413866) (lf 53332287348821) (lf 53332287348821)) (lf 141304358953183)) (node (node (lf 10134659219) (lf 8412535038512355262492) (lf 10134659219) (lf 10134659219)) (node (lf 104466222637210) (lf 9371972930014716657754) (lf 104466222637210) (lf 104466222637210)) (lf 123710025162959) (lf 3162411)) (node (node (lf 15944730714125) (lf 8486529189186280128556) (lf 15944730714125) (lf 15944730714125)) (node (lf 56630687883331) (lf 5682263784414951669772) (lf 56630687883331) (lf 56630687883331)) (lf 135805726941383) (lf 3457383)) (node (node (lf 15369412773) (lf 9371954894725486215220) (lf 15369412773) (lf 15369412773)) (node (lf 14966972615) (lf 8781650055176219508748) (lf 14966972615) (lf 14966972615)) (lf 16175186096) (lf 1080958476085461003))) (node (node (node (lf 81000834017446539126980612) (lf 1144031961552699403) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16174686383) (lf 9372026965513663807564) (lf 16174686383) (lf 16174686383)) (lf 15101272277) (lf 17248952545)) (node (node (lf 99516339626131) (lf 9371981903129110954012) (lf 99516339626131) (lf 99516339626131)) (node (lf 8523341871) (lf 9150621013826612281444) (lf 8523341871) (lf 8523341871)) (lf 53332287299617) (lf 3506491)) (node (node (lf 121506840682637) (lf 8412535051706494795828) (lf 121506840682637) (lf 121506840682637)) (node (lf 1622212) (lf 7010438364923710062604) (lf 1622212) (lf 1622212)) (lf 16040878283) (lf 3424633)) (node (node (lf 15503646887) (lf 9150422830154240180278) (lf 15503646887) (lf 15503646887)) (node (lf 14698602707) (lf 7010528444612839030810) (lf 14698602707) (lf 14698602707)) (lf 2007269) (lf 1026919680147488820)))) (node (node (node (node (lf 1204357) (lf 1035927976698888203) (lf 1204357) (lf 1204357)) (node (lf 837765199746654370) (lf 9150611981338590085174) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 9003002018649834291348) (lf 84669375315994) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 16577781975)) (node (node (lf 385055) (lf 1144039658738401380) (lf 385055) (lf 385055)) (node (lf 4228309031) (lf 9372026969911710318676) (lf 4228309031) (lf 4228309031)) (lf 120410684874907) (lf 3260687)) (node (node (lf 12282159251) (lf 8264961094718503436332) (lf 12282159251) (lf 12282159251)) (node (lf 13356277955) (lf 1103490772168654896) (lf 13356277955) (lf 13356277955)) (lf 15369789603) (lf 3211601)) (node (node (lf 10625756950164884652048) (lf 8855355988668131672116) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535388921869) (lf 7453232280287582666764) (lf 44535388921869) (lf 44535388921869)) (lf 13503584176538181550126) (lf 837755296490422283))) (node (node (node (lf 4630683653) (lf 963882476215304203) (lf 4630683653) (lf 4630683653)) (node (lf 846771849111306380) (lf 9150566947541339553850) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 118211661586583) (lf 1071944679627030560) (lf 118211661586583) (lf 118211661586583)) (lf 2105533)) (node (node (lf 5435957257) (lf 6715425576528734748700) (lf 5435957257) (lf 5435957257)) (node (lf 991285) (lf 9150621006130030886998) (lf 991285) (lf 991285)) (lf 1826911) (lf 3440925)) (node (node (lf 85232590957989897410068490) (lf 9150539918246993887276) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 125907840311491) (lf 792718200033984520) (lf 125907840311491) (lf 125907840311491)) (lf 1892455) (lf 3539291)) (node (node (lf 1017906985415508131) (lf 9150548929844295155764) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 5436465223) (lf 882782499758440460) (lf 5436465223) (lf 5436465223)) (lf 1974385) (lf 810742494416699403))) (node (node (node (lf 1188959098322862084) (lf 1117009264881107028) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16040468655) (lf 9150548943038434689100) (lf 16040468655) (lf 16040468655)) (node (lf 123709622509781) (lf 8191210149419573297200) (lf 123709622509781) (lf 123709622509781)) (lf 140204310388959)) (node (node (lf 14161207443) (lf 9150503880653881835548) (lf 14161207443) (lf 14161207443)) (node (lf 12685107381) (lf 9372026973210245202010) (lf 12685107381) (lf 12685107381)) (lf 140202699612375) (lf 3178801)) (node (node (lf 1279039888305635340) (lf 8855473077860397006892) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 12027736550504854511622) (lf 6272559594774731063308) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 1108016365720846534) (lf 3244399)) (node (node (lf 8412526040113556504708) (lf 9371972909123995729972) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12396644407632502292496) (lf 7010483405318030360596) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 974899) (lf 1144008871808172043))) (node (node (node (lf 112711552868493) (lf 1080983764853276683) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686353) (lf 8412679184486756958292) (lf 16174686353) (lf 16174686353)) (lf 16711950553) (lf 3252619)) (node (node (lf 12147990677) (lf 6715425585324827770924) (lf 12147990677) (lf 12147990677)) (node (lf 140200551866551) (lf 9372063007504822370404) (lf 140200551866551) (lf 140200551866551)) (lf 1585320401054597152) (lf 3522881)) (node (node (lf 8117414157133615939732) (lf 9371765743541136310324) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663051) (lf 6125012663782550487052) (lf 1663051) (lf 1663051)) (lf 15973761226) (lf 3539321)) (node (node (lf 11812520100) (lf 9150503894947532996662) (lf 11812520100) (lf 11812520100)) (node (lf 14698569875) (lf 765696604417376282) (lf 14698569875) (lf 14698569875)) (lf 8523817079) (lf 1080962875676033076))))) (node (node (node (node (node (lf 155653) (lf 1144013269854748683) (lf 155653) (lf 155653)) (node (lf 1400875) (lf 8043744286519220420662) (lf 1400875) (lf 1400875)) (node (lf 1531272257522516036) (lf 7453277323980437848090) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 8523800631)) (node (node (lf 774704907479523460) (lf 1026943867054456843) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3959873587) (lf 9150566961834990714964) (lf 3959873587) (lf 3959873587)) (lf 52232909840411) (lf 3211529)) (node (node (lf 99516339626117) (lf 8264952087519248678956) (lf 99516339626117) (lf 99516339626117)) (node (lf 139650796044462) (lf 16442327048) (lf 139650796044462) (lf 139650796044462)) (lf 1013431976714764448) (lf 3162439)) (node (node (lf 2214846487) (lf 8412553066105004310580) (lf 2214846487) (lf 2214846487)) (node (lf 13893214411) (lf 7453178237092054122508) (lf 13893214411) (lf 13893214411)) (lf 925797) (lf 3383707))) (node (node (node (lf 1335443) (lf 1144014369366392843) (lf 1335443) (lf 1335443)) (node (lf 103915728511147) (lf 9372026953419035902006) (lf 103915728511147) (lf 103915728511147)) (node (lf 52232641372183) (lf 8781397864592202580000) (lf 52232641372183) (lf 52232641372183)) (lf 8121147497)) (node (node (lf 1433745) (lf 1144040757645852683) (lf 1433745) (lf 1433745)) (node (lf 135802505322663) (lf 9150566962934502342742) (lf 135802505322663) (lf 135802505322663)) (lf 999919527894007962) (lf 3162391)) (node (node (lf 10805764245) (lf 8412553061706957799468) (lf 10805764245) (lf 10805764245)) (node (lf 14161600707) (lf 134703328591940) (lf 14161600707) (lf 14161600707)) (lf 1859747) (lf 3424597)) (node (node (lf 123156108116112) (lf 8265096207105371308084) (lf 123156108116112) (lf 123156108116112)) (node (lf 5436448781) (lf 7231889365801174908940) (lf 5436448781) (lf 5436448781)) (lf 140203907735783) (lf 963856087935844363))) (node (node (node (lf 11074183301) (lf 1080976068271767563) (lf 11074183301) (lf 11074183301)) (node (lf 4228259887) (lf 9150611983537613340730) (lf 4228259887) (lf 4228259887)) (node (lf 9076798002144061571270) (lf 8191327237512327004198) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 2089087)) (node (node (lf 11879587985) (lf 8412526031313100505116) (lf 11879587985) (lf 11879587985)) (node (lf 1414164371814563866) (lf 8412724223781565628506) (lf 1414164371814563866) (lf 1414164371814563866)) (lf 69825498701855) (lf 3227941)) (node (node (lf 102265051635858) (lf 9150548925446248644652) (lf 102265051635858) (lf 102265051635858)) (node (lf 14295801989) (lf 999907975236206600) (lf 14295801989) (lf 14295801989)) (lf 56631493189671) (lf 3408225)) (node (node (lf 15369281699) (lf 8855419039062914973748) (lf 15369281699) (lf 15369281699)) (node (lf 7449731147) (lf 8191264172823892541452) (lf 7449731147) (lf 7449731147)) (lf 62129856716849) (lf 954857688062918700))) (node (node (node (lf 106507) (lf 1008923970718318603) (lf 106507) (lf 106507)) (node (lf 16040452263) (lf 8855464088253328293964) (lf 16040452263) (lf 16040452263)) (node (lf 136904298930391) (lf 999907975907491910) (lf 136904298930391) (lf 136904298930391)) (lf 1153061708849987774)) (node (node (lf 46732801187861) (lf 8412697168098940895260) (lf 46732801187861) (lf 46732801187861)) (node (lf 12684992669) (lf 9371972933313251541088) (lf 12684992669) (lf 12684992669)) (lf 1144037465621479630) (lf 3391797)) (node (node (lf 103914654638235) (lf 9372062976718496792620) (lf 103914654638235) (lf 103914654638235)) (node (lf 15503843527) (lf 7453151215494289850380) (lf 15503843527) (lf 15503843527)) (lf 9076870067985174806694) (lf 3359091)) (node (node (lf 10847144912193109417990) (lf 9372026952319524274228) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6107603027) (lf 6272613645666841002010) (lf 6107603027) (lf 6107603027)) (lf 2007267) (lf 918833289090400308)))) (node (node (node (node (lf 286731) (lf 954863182198259723) (lf 286731) (lf 286731)) (node (lf 11745468587) (lf 8412697182392592056374) (lf 11745468587) (lf 11745468587)) (node (lf 121510599237781) (lf 7453340374375221149722) (lf 121510599237781) (lf 121510599237781)) (lf 17114800375)) (node (node (lf 139275) (lf 1117015860944044043) (lf 139275) (lf 139275)) (node (lf 1387137825643986964) (lf 8486529211176512684116) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1558295504352788506) (lf 3326217)) (node (node (lf 7822230220957683957892) (lf 9150395803058917769260) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228259873) (lf 1103492968776024076) (lf 4228259873) (lf 4228259873)) (lf 1153045214430691488) (lf 3342663)) (node (node (lf 6375596059) (lf 9371783757939645825076) (lf 6375596059) (lf 6375596059)) (node (lf 13893198019) (lf 8781343810401557757964) (lf 13893198019) (lf 13893198019)) (lf 827437) (lf 3539327))) (node (node (node (lf 1089541) (lf 1026922976333217803) (lf 1089541) (lf 1089541)) (node (lf 103915728511141) (lf 9150503897146556252218) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311441748167) (lf 8191147090228696973344) (lf 119311441748167) (lf 119311441748167)) (lf 1153058410315284696)) (node (node (lf 1695919) (lf 1144050653854679160) (lf 1695919) (lf 1695919)) (node (lf 135252682399910) (lf 8855446079352376918102) (lf 135252682399910) (lf 135252682399910)) (lf 14832853149) (lf 3293463)) (node (node (lf 118757994446996) (lf 7822338316140471222316) (lf 118757994446996) (lf 118757994446996)) (node (lf 1613893) (lf 134703731245130) (lf 1613893) (lf 1613893)) (lf 6778560549) (lf 3408215)) (node (node (lf 2886000675) (lf 9150539922645040398388) (lf 2886000675) (lf 2886000675)) (node (lf 120960038027460) (lf 8191120057635816423436) (lf 120960038027460) (lf 120960038027460)) (lf 16040911055) (lf 1035913683047514123))) (node (node (node (lf 73735) (lf 963886877550231636) (lf 73735) (lf 73735)) (node (lf 7449468971) (lf 9372026955618059157562) (lf 7449468971) (lf 7449468971)) (node (lf 9076798002144061472918) (lf 7453340383171314171946) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 1720444884563640382)) (node (node (lf 1812111379) (lf 9371756723147742019612) (lf 1812111379) (lf 1812111379)) (node (lf 103916399583387) (lf 8486529214475047567450) (lf 103916399583387) (lf 103916399583387)) (lf 123710025195735) (lf 3260711)) (node (node (lf 1286173) (lf 8486511174787770613804) (lf 1286173) (lf 1286173)) (node (lf 125907840311429) (lf 118754235842568) (lf 125907840311429) (lf 125907840311429)) (lf 131407143526599) (lf 3539297)) (node (node (lf 11611185285) (lf 8486511179185817124916) (lf 11611185285) (lf 11611185285)) (node (lf 13893198023) (lf 8191327223218675843084) (lf 13893198023) (lf 13893198023)) (lf 141303419363505) (lf 1008900883591462956))) (node (node (node (lf 1155085) (lf 1080981565829988363) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795126800) (lf 9150621000632472748108) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16711885015) (lf 1071978764487688286) (lf 16711885015) (lf 16711885015)) (lf 17249067233)) (node (node (lf 10537312403) (lf 8855464061865049227292) (lf 10537312403) (lf 10537312403)) (node (lf 4228341791) (lf 9372026976508780085344) (lf 4228341791) (lf 4228341791)) (lf 53332690018385) (lf 3359035)) (node (node (lf 121506572230797) (lf 7896026217641687826484) (lf 121506572230797) (lf 121506572230797)) (node (lf 14564253893) (lf 666609717644263436) (lf 14564253893) (lf 14564253893)) (lf 66528037642341) (lf 3252619)) (node (node (lf 15503515811) (lf 8264979114614571089974) (lf 15503515811) (lf 15503515811)) (node (lf 14698586323) (lf 7969732114849716273178) (lf 14698586323) (lf 14698586323)) (lf 1859795) (lf 963869282075574283)))) (node (node (node (node (lf 548899) (lf 981884780365135883) (lf 548899) (lf 548899)) (node (lf 11745452195) (lf 8412724203990356328502) (lf 11745452195) (lf 11745452195)) (node (lf 9003002018649834406036) (lf 855768598575562778) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 17114783975)) (node (node (lf 253963) (lf 1117018059967332359) (lf 253963) (lf 253963)) (node (lf 134152566636692) (lf 9150621005030519259220) (lf 134152566636692) (lf 134152566636692)) (lf 122610245066955) (lf 3162383)) (node (node (lf 10256777044238822162438) (lf 7822239236948668891180) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 4765294659) (lf 134700107366420) (lf 4765294659) (lf 4765294659)) (lf 15504023779) (lf 3342667)) (node (node (lf 1318945) (lf 8265060178308352278580) (lf 1318945) (lf 1318945)) (node (lf 1679437) (lf 7969714092754625363980) (lf 1679437) (lf 1679437)) (lf 13503521126143398363182) (lf 810733698323546123))) (node (node (node (lf 4630585349) (lf 1116994970222805003) (lf 4630585349) (lf 4630585349)) (node (lf 846773498580123812) (lf 8412679170193105797178) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 119311441649815) (lf 8781505950983259668512) (lf 119311441649815) (lf 119311441649815)) (lf 140754200461528)) (node (node (lf 5435957261) (lf 8486276978811053899804) (lf 5435957261) (lf 5435957261)) (node (lf 450613) (lf 9150611998930776129622) (lf 450613) (lf 450613)) (lf 14832804045) (lf 3326235)) (node (node (lf 1269787) (lf 8412670155297269645356) (lf 1269787) (lf 1269787)) (node (lf 14295802051) (lf 666609712007053320) (lf 14295802051) (lf 14295802051)) (lf 134155788370084) (lf 3391835)) (node (node (lf 11476983971) (lf 8412679166894570913844) (lf 11476983971) (lf 11476983971)) (node (lf 120960037978252) (lf 7969849200743446724620) (lf 120960037978252) (lf 120960037978252)) (lf 140203773452495) (lf 1144000076319801372))) (node (node (node (lf 1237127) (lf 1026937272333533268) (lf 1237127) (lf 1237127)) (node (lf 11879702699) (lf 9150539935839179931724) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882133) (lf 855777394668585002) (lf 66526426882133) (lf 66526426882133)) (lf 141304358887647)) (node (node (lf 10403094675) (lf 9150404801462079504412) (lf 10403094675) (lf 10403094675)) (node (lf 855787295844155546) (lf 9150621008329054142554) (lf 855787295844155546) (lf 855787295844155546)) (lf 140202833862871) (lf 3195179)) (node (node (lf 18143888187405) (lf 8855464070661142249516) (lf 18143888187405) (lf 18143888187405)) (node (lf 12027664488512300269574) (lf 5903624713299868942348) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 135805726941351) (lf 3228009)) (node (node (lf 15369281669) (lf 8486529193584326639668) (lf 15369281669) (lf 15369281669)) (node (lf 16040714439) (lf 1071933684510949388) (lf 16040714439) (lf 16040714439)) (lf 140753663541424) (lf 1116987274648551468))) (node (node (node (lf 112709673787525) (lf 1008926169741606923) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879686289) (lf 9372062994310682837068) (lf 11879686289) (lf 11879686289)) (lf 16711885013) (lf 1157564758855909600)) (node (node (lf 117108525670547) (lf 9150666010240467468316) (lf 117108525670547) (lf 117108525670547)) (node (lf 8523341855) (lf 9371981942711529554020) (lf 8523341855) (lf 8523341855)) (lf 1585320401457315920) (lf 3522875)) (node (node (lf 103914386137229) (lf 8486322028001467220020) (lf 103914386137229) (lf 103914386137229)) (node (lf 14497136836) (lf 7453160222693544607756) (lf 14497136836) (lf 14497136836)) (lf 16040878251) (lf 3449251)) (node (node (lf 8486322024707295297670) (lf 8043699250522946633782) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430134467) (lf 7231889373497756303386) (lf 14430134467) (lf 14430134467)) (lf 2007253) (lf 1026919677798285323)))) (node (node (node (node (lf 1335429) (lf 1080963973643681803) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 9371972910223507357750) (lf 1417261) (lf 1417261)) (node (lf 1761367) (lf 1071941381092147226) (lf 1761367) (lf 1761367)) (lf 16577781943)) (node (node (lf 647199) (lf 1144039658134208523) (lf 647199) (lf 647199)) (node (lf 4228309015) (lf 9372062998708729348180) (lf 4228309015) (lf 4228309015)) (lf 999920078253867210) (lf 3293455)) (node (node (lf 14429642899) (lf 8412535047308448284716) (lf 14429642899) (lf 14429642899)) (node (lf 13624713411) (lf 1103492971191943216) (lf 13624713411) (lf 13624713411)) (lf 1892579) (lf 3244369)) (node (node (lf 10805813393) (lf 9150503893848021368884) (lf 10805813393) (lf 10805813393)) (node (lf 5167996997) (lf 7969741114352389636108) (lf 5167996997) (lf 5167996997)) (lf 16175194343) (lf 918820090991050763))) (node (node (node (lf 4630814725) (lf 981896874993221643) (lf 4630814725) (lf 4630814725)) (node (lf 846773498580074636) (lf 8412724206189379584058) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 135804653068487) (lf 1071944679627227168) (lf 135804653068487) (lf 135804653068487)) (lf 2007261)) (node (node (lf 5436088337) (lf 7527082315773431414812) (lf 5436088337) (lf 5436088337)) (node (lf 1531963) (lf 9371981935014948159574) (lf 1531963) (lf 1531963)) (lf 53332690034775) (lf 3473693)) (node (node (lf 102814874558611) (lf 9371900847131911159852) (lf 102814874558611) (lf 102814874558611)) (node (lf 14295867589) (lf 891803990382395400) (lf 14295867589) (lf 14295867589)) (lf 57731273482311) (lf 3162463)) (node (node (lf 1351717) (lf 9371909858729212428340) (lf 1351717) (lf 1351717)) (node (lf 6376005711) (lf 7453376395475658784780) (lf 6376005711) (lf 6376005711)) (lf 7584211049) (lf 819749699241558060))) (node (node (node (lf 1188959098322862084) (lf 1117009263874179083) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11745452199) (lf 8412724216084984234060) (lf 11745452199) (lf 11745452199)) (node (lf 14564384981) (lf 999903577860980798) (lf 14564384981) (lf 14564384981)) (lf 140204310388927)) (node (node (lf 14161240211) (lf 8412670146501176623132) (lf 14161240211) (lf 14161240211)) (node (lf 12685107373) (lf 9372063002007264231514) (lf 12685107373) (lf 12685107373)) (lf 140202699612367) (lf 3211569)) (node (node (lf 1279038238836817932) (lf 9150620983040286703660) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 98531217821735768159698950) (lf 6493920523659648335884) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1108016365720846502) (lf 3285391)) (node (node (lf 1368103) (lf 8855473082258443518004) (lf 1368103) (lf 1368103)) (node (lf 12396716465226540220432) (lf 8191210134026410508308) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 811091) (lf 819754091852234759))) (node (node (node (lf 95118293049477) (lf 1117012563415990362) (lf 95118293049477) (lf 95118293049477)) (node (lf 1080961229026328720) (lf 8855401042256591503444) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 1843417) (lf 3260675)) (node (node (lf 14295474325) (lf 6862999537914772619308) (lf 14295474325) (lf 14295474325)) (node (lf 140200551866543) (lf 9150666050922397696102) (lf 140200551866543) (lf 140200551866543)) (lf 123710025212065) (lf 3547567)) (node (node (lf 8117414157133615939724) (lf 7527109350565335220276) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 99739700883462732043010058) (lf 6272586616372495335436) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15973761194) (lf 3187075)) (node (node (lf 11812520100) (lf 7896161326730020814902) (lf 11812520100) (lf 11812520100)) (node (lf 8043744303020015894674) (lf 7969759136447480545306) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121147495) (lf 1080962874132037643))))) (node (node (node (node (node (lf 286725) (lf 837769590141796363) (lf 286725) (lf 286725)) (node (lf 90067113590792198824411146) (lf 8265105215404137693238) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1531272257522515988) (lf 792718202181648410) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 7986798679)) (node (node (lf 918820095555379332) (lf 1035951066443415563) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1482805) (lf 8412724220483030745172) (lf 1482805) (lf 1482805)) (lf 1558297154224275530) (lf 3227913)) (node (node (lf 117108525670533) (lf 8412526040109193527340) (lf 117108525670533) (lf 117108525670533)) (node (lf 139650796011694) (lf 16442523656) (lf 139650796011694) (lf 139650796011694)) (lf 9445746397716005191840) (lf 3227975)) (node (node (lf 6375612447) (lf 8486340042399976734772) (lf 6375612447) (lf 6375612447)) (node (lf 120410282221763) (lf 693631313797922828) (lf 120410282221763) (lf 120410282221763)) (lf 925773) (lf 3408255))) (node (node (node (lf 1597587) (lf 918836583665713163) (lf 1597587) (lf 1597587)) (node (lf 97318390292621) (lf 9372062982216054931510) (lf 97318390292621) (lf 97318390292621)) (node (lf 103367511432038939215151174) (lf 7010528447911373914144) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 8121032793)) (node (node (lf 1695889) (lf 1117024658043895920) (lf 1695889) (lf 1695889)) (node (lf 135802505322647) (lf 9371927891819419615318) (lf 135802505322647) (lf 135802505322647)) (lf 15101305051) (lf 3211543)) (node (node (lf 14563942551) (lf 8855274919476792344620) (lf 14563942551) (lf 14563942551)) (node (lf 15235342531) (lf 134703462613062) (lf 15235342531) (lf 15235342531)) (lf 1876069) (lf 3490133)) (node (node (lf 1335331) (lf 8412670159695316156468) (lf 1335331) (lf 1335331)) (node (lf 5167947789) (lf 7305676342096147333132) (lf 5167947789) (lf 5167947789)) (lf 140203907735759) (lf 981870486713761803))) (node (node (node (lf 13221666949) (lf 1117004866834595916) (lf 13221666949) (lf 13221666949)) (node (lf 7449485359) (lf 9371972912422530613306) (lf 7449485359) (lf 7449485359)) (node (lf 8191327264458147414166) (lf 999890383721447462) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 69826975227999)) (node (node (lf 96767761850508) (lf 8486313007608072929308) (lf 96767761850508) (lf 96767761850508)) (node (lf 1414162721943142426) (lf 8486511200076538052698) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 69825364451415) (lf 3162407)) (node (node (lf 119857237680274) (lf 8412697176895033917484) (lf 119857237680274) (lf 119857237680274)) (node (lf 15369543813) (lf 108858631045128) (lf 15369543813) (lf 15369543813)) (lf 61029808136231) (lf 3440993)) (node (node (lf 99517413499043) (lf 9150566944242804670516) (lf 99517413499043) (lf 99517413499043)) (node (lf 6375989319) (lf 909804097522712588) (lf 6375989319) (lf 6375989319)) (lf 7584161873) (lf 963864887317676076))) (node (node (node (lf 221195) (lf 1026938371845161046) (lf 221195) (lf 221195)) (node (lf 16040583343) (lf 9150611993433217990732) (lf 16040583343) (lf 16040583343)) (node (lf 15101272279) (lf 8781650087062056714310) (lf 15101272279) (lf 15101272279)) (lf 1148553160883421374)) (node (node (lf 46732801122309) (lf 8412724189696705167388) (lf 46732801122309) (lf 46732801122309)) (node (lf 851282596235411612) (lf 9150621011627589025888) (lf 851282596235411612) (lf 851282596235411612)) (lf 1144037465621446862) (lf 3424565)) (node (node (lf 86322065875085) (lf 6863008549512073887796) (lf 86322065875085) (lf 86322065875085)) (node (lf 15503909063) (lf 666609716033650700) (lf 15503909063) (lf 15503909063)) (lf 62129454243941) (lf 3391859)) (node (node (lf 88859811120685952352403462) (lf 9372062981116543303732) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107619411) (lf 6493974574551758274586) (lf 6107619411) (lf 6107619411)) (lf 2007251) (lf 918833285130780683)))) (node (node (node (node (lf 548875) (lf 963870384875814966) (lf 548875) (lf 548875)) (node (lf 102815948431523) (lf 8855419040162426601526) (lf 102815948431523) (lf 102815948431523)) (node (lf 119311307415701) (lf 855768596964950042) (lf 119311307415701) (lf 119311307415701)) (lf 16712130791)) (node (node (lf 253969) (lf 1144037459110920203) (lf 253969) (lf 253969)) (node (lf 103915996881045) (lf 8855464092651374805076) (lf 103915996881045) (lf 103915996881045)) (lf 12765570287405265141786) (lf 3195149)) (node (node (lf 1237015) (lf 9371756731943835041836) (lf 1237015) (lf 1237015)) (node (lf 401441) (lf 134699570298892) (lf 401441) (lf 401441)) (lf 6913040483) (lf 3162443)) (node (node (lf 4228112407) (lf 7822338320538517733428) (lf 4228112407) (lf 4228112407)) (node (lf 14698537163) (lf 6272613637970259607564) (lf 14698537163) (lf 14698537163)) (lf 630829) (lf 126452897726475))) (node (node (node (lf 872488965) (lf 1035930175722176523) (lf 872488965) (lf 872488965)) (node (lf 97318390243469) (lf 8412670162993851039802) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610110881991) (lf 792721502327144480) (lf 122610110881991) (lf 122610110881991)) (lf 140754200477940)) (node (node (lf 113261375783046) (lf 1144050653250650123) (lf 113261375783046) (lf 113261375783046)) (node (lf 135252682399894) (lf 9150593984532266614870) (lf 135252682399894) (lf 135252682399894)) (lf 15101305045) (lf 3326231)) (node (node (lf 14496743572) (lf 8412634126500250615852) (lf 14496743572) (lf 14496743572)) (node (lf 55531042086981) (lf 16442523728) (lf 55531042086981) (lf 55531042086981)) (lf 13134550210374361710628) (lf 3424599)) (node (node (lf 11208532131) (lf 9371900851529957670964) (lf 11208532131) (lf 11208532131)) (node (lf 112713499443340) (lf 8781415867995595816972) (lf 112713499443340) (lf 112713499443340)) (lf 16040911023) (lf 1080949679992307723))) (node (node (node (lf 188423) (lf 963886874261880843) (lf 188423) (lf 188423)) (node (lf 4228243495) (lf 9372062984415078187066) (lf 4228243495) (lf 4228243495)) (node (lf 9076798001593970114710) (lf 855777393057972266) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1720444884563509310)) (node (node (lf 1812127763) (lf 6863008536317934354460) (lf 1812127763) (lf 1812127763)) (node (lf 105015911211163) (lf 8855464095949909688410) (lf 105015911211163) (lf 105015911211163)) (lf 123710025195727) (lf 3309863)) (node (node (lf 18143888236565) (lf 8855446056262632734764) (lf 18143888236565) (lf 18143888236565)) (node (lf 8412670172895966150788) (lf 130849266532360) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407143526567) (lf 3391845)) (node (node (lf 15369347237) (lf 8855446060660679245876) (lf 15369347237) (lf 15369347237)) (node (lf 14966972619) (lf 972854492306014220) (lf 14966972619) (lf 14966972619)) (lf 17181843694) (lf 1008900880973791243))) (node (node (node (lf 42334217805837) (lf 1117010364392734806) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702701) (lf 9371981929517390020684) (lf 11879702701) (lf 11879702701)) (lf 15101272277) (lf 17249018097)) (node (node (lf 12147925139) (lf 9150611967044938924060) (lf 12147925139) (lf 12147925139)) (node (lf 8523341883) (lf 9372063005305799114848) (lf 8523341883) (lf 8523341883)) (lf 53332690018337) (lf 3391803)) (node (node (lf 88521223348365) (lf 8043600170231632674868) (lf 88521223348365) (lf 88521223348365)) (node (lf 14497136836) (lf 8781316788803793485836) (lf 14497136836) (lf 14497136836)) (lf 1621357445551800420) (lf 3375481)) (node (node (lf 12282355879) (lf 8412553067204515938358) (lf 12282355879) (lf 12282355879)) (node (lf 14295916739) (lf 6272640667264605274138) (lf 14295916739) (lf 14295916739)) (lf 135256306630866) (lf 981883680853491723)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008906378532012043) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550791339) (lf 9150593966940080570422) (lf 12550791339) (lf 12550791339)) (node (lf 9002984002601856041108) (lf 7969876230037792391194) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 17114783959)) (node (node (lf 385035) (lf 1117018060974129252) (lf 385035) (lf 385035)) (node (lf 1098981675319459988) (lf 9371981933915436531796) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 122610245066907) (lf 3211535)) (node (node (lf 10256777044239291965446) (lf 7896026213243641315372) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 5033730115) (lf 134701181108260) (lf 5033730115) (lf 5033730115)) (lf 1876195) (lf 3457357)) (node (node (lf 6509830173) (lf 8412634130898297126964) (lf 6509830173) (lf 6509830173)) (node (lf 44535388921925) (lf 6272631652368769122316) (lf 44535388921925) (lf 44535388921925)) (lf 13503584177088541343790) (lf 819740903148535836))) (node (node (node (lf 2483134469) (lf 1144016568389681163) (lf 2483134469) (lf 2483134469)) (node (lf 792728653582860428) (lf 9150548933142830039098) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 122609976631495) (lf 891800694129475616) (lf 122609976631495) (lf 122609976631495)) (lf 2105589)) (node (node (lf 2214731785) (lf 8855211860285916020764) (lf 2214731785) (lf 2214731785)) (node (lf 8120623157) (lf 9371972927815693402198) (lf 8120623157) (lf 8120623157)) (lf 14832803997) (lf 3375389)) (node (node (lf 50031738724379) (lf 8486457131592242069548) (lf 50031738724379) (lf 50031738724379)) (node (lf 15369543875) (lf 765688905285599240) (lf 15369543875) (lf 15369543875)) (lf 1099004218327990436) (lf 3440987)) (node (node (lf 15235080355) (lf 8486466143189543338036) (lf 15235080355) (lf 15235080355)) (node (lf 1695823) (lf 8191210129628363997196) (lf 1695823) (lf 1695823)) (lf 140203773452463) (lf 1144000075715018763))) (node (node (node (lf 1368199) (lf 1026937269984591883) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 8043744298613848326220) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769431) (lf 93465468338218) (lf 66526963769431) (lf 66526963769431)) (lf 141304358887615)) (node (node (lf 14161191059) (lf 8412553052910864777244) (lf 14161191059) (lf 14161191059)) (node (lf 103366643761306) (lf 9371981937213971415130) (lf 103366643761306) (lf 103366643761306)) (lf 140202833862863) (lf 3244331)) (node (node (lf 10477894764999764770828) (lf 9150611975841031946284) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12027736546106338197510) (lf 6051198665889813790732) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 131407143297191) (lf 3309929)) (node (node (lf 125906229502117) (lf 8855464075059188760628) (lf 125906229502117) (lf 125906229502117)) (node (lf 16040845519) (lf 6272586620770541846548) (lf 16040845519) (lf 16040845519)) (lf 17181843632) (lf 1116987273641295883))) (node (node (node (lf 95118293082253) (lf 1026940568519524363) (lf 95118293082253) (lf 95118293082253)) (node (lf 16174686381) (lf 8043744303011894837332) (lf 16174686381) (lf 16174686381)) (lf 1777877) (lf 3162371)) (node (node (lf 117110136283283) (lf 9372026939125384740892) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823216705591) (lf 9150666049822886068324) (lf 69823216705591) (lf 69823216705591)) (lf 1585320401457315872) (lf 3350935)) (node (node (lf 6936696433977169445004) (lf 8855256909476329340980) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1769670) (lf 7969669056758351577100) (lf 1769670) (lf 1769670)) (lf 16040681643) (lf 3473785)) (node (node (lf 11879637157) (lf 8412634131997808754742) (lf 11879637157) (lf 11879637157)) (node (lf 14430134419) (lf 7305676349792728727578) (lf 14430134419) (lf 14430134419)) (lf 2007221) (lf 1035926879402246196)))) (node (node (node (node (lf 1597573) (lf 1116992772206690358) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 8855473083357955145782) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775721031) (lf 8191327230915257237530) (lf 52232775721031) (lf 52232775721031)) (lf 16577650871)) (node (node (lf 647215) (lf 1080990361923141643) (lf 647215) (lf 647215)) (node (lf 3691307031) (lf 8412697199984778100822) (lf 3691307031) (lf 3691307031)) (lf 999920078253867162) (lf 3326223)) (node (node (lf 14429905047) (lf 8855256905078282829868) (lf 14429905047) (lf 14429905047)) (node (lf 14161584323) (lf 134701986218032) (lf 14161584323) (lf 14161584323)) (lf 15504007363) (lf 3342673)) (node (node (lf 15100813469) (lf 9371864822732938641460) (lf 15100813469) (lf 15100813469)) (node (lf 42336231399437) (lf 8191102043237306908684) (lf 42336231399437) (lf 42336231399437)) (lf 17114734831) (lf 954848891969896476))) (node (node (node (lf 10000375941) (lf 1008918473160097803) (lf 10000375941) (lf 10000375941)) (node (lf 1433647) (lf 9150593969139103825978) (lf 1433647) (lf 1433647)) (node (lf 122609976533143) (lf 8191210143922015158310) (lf 122609976533143) (lf 122609976533143)) (lf 2007229)) (node (node (lf 5436219409) (lf 7822230220953321111580) (lf 5436219409) (lf 5436219409)) (node (lf 34638576050203) (lf 9150666042126304673878) (lf 34638576050203) (lf 34638576050203)) (lf 53332690034767) (lf 3490077)) (node (node (lf 120407060603027) (lf 8412679162496524402732) (lf 120407060603027) (lf 120407060603027)) (node (lf 15369609413) (lf 91266444738568) (lf 15369609413) (lf 15369609413)) (lf 61029942616135) (lf 3277151)) (node (node (lf 10773348923200854310916) (lf 8265123228703135580212) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 7449747535) (lf 8191246158425383026700) (lf 7449747535) (lf 7449747535)) (lf 7584211025) (lf 819749693805658123))) (node (node (node (lf 1188959098322862084) (lf 1144030862041055243) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12819226795) (lf 8855446073854818779212) (lf 12819226795) (lf 12819226795)) (node (lf 136903762043093) (lf 7969903274725300846660) (lf 136903762043093) (lf 136903762043093)) (lf 140203773386943)) (node (node (lf 945840594210685075) (lf 9150539909450900865052) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12685107357) (lf 8486529217773582450784) (lf 12685107357) (lf 12685107357)) (lf 140202699579599) (lf 3244337)) (node (node (lf 1279039888305586188) (lf 9371981911925203976236) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14430036163) (lf 7010429357724455305228) (lf 14430036163) (lf 14430036163)) (lf 1071983720075411622) (lf 3309935)) (node (node (lf 10846928735012479320070) (lf 9150620987438333214772) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12396716473473078771728) (lf 909808493958610964) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 679987) (lf 819754097288069172))) (node (node (node (lf 112710479093893) (lf 1117012562409111563) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691421747) (lf 9150548947436481200212) (lf 3691421747) (lf 3691421747)) (lf 16711950553) (lf 3318163)) (node (node (lf 12147925125) (lf 7527082324569524437036) (lf 12147925125) (lf 12147925125)) (node (lf 140200551833775) (lf 9372063008604333998182) (lf 140200551833775) (lf 140200551833775)) (lf 123710025179297) (lf 3178821)) (node (node (lf 8117414155484147122316) (lf 7822257255745224917044) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12175202411205714526218) (lf 6493947545257412608012) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 15973564586) (lf 3219847)) (node (node (lf 1360036) (lf 8265096208204882935862) (lf 1360036) (lf 1360036)) (node (lf 1744981) (lf 8191120065332397817882) (lf 1744981) (lf 1744981)) (lf 8121147479) (lf 1116991672695062580))))) (node (node (node (node (node (lf 548869) (lf 918834384642424843) (lf 548869) (lf 548869)) (node (lf 10994466657705893576714) (lf 9150548930943806783542) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1531270608053633044) (lf 7969786158045244817434) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 7986798647)) (node (node (lf 918828891648401540) (lf 1080987063388209163) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3557187605) (lf 8855446078252865290324) (lf 3557187605) (lf 3557187605)) (lf 1558297154224275482) (lf 3260681)) (node (node (lf 117110136348821) (lf 8486313016404165951532) (lf 117110136348821) (lf 117110136348821)) (node (lf 516145) (lf 1103463281961631756) (lf 516145) (lf 516145)) (lf 1153045214564941984) (lf 3260743)) (node (node (lf 2080595991) (lf 8855274923874838855732) (lf 2080595991) (lf 2080595991)) (node (lf 13758980291) (lf 7969687071156861091852) (lf 13758980291) (lf 13758980291)) (lf 925741) (lf 3441023))) (node (node (node (lf 1597603) (lf 954865381221548043) (lf 1597603) (lf 1597603)) (node (lf 103915460059301) (lf 8412634134196832010298) (lf 103915460059301) (lf 103915460059301)) (node (lf 103367511432038939215151126) (lf 7969759139746015428640) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1693419988264484952)) (node (node (lf 1433735) (lf 1117024657037197323) (lf 1433735) (lf 1433735)) (node (lf 135801968320663) (lf 8412724221582542372950) (lf 135801968320663) (lf 135801968320663)) (lf 14832853205) (lf 3227927)) (node (node (lf 14563942549) (lf 9150422824656682041388) (lf 14563942549) (lf 14563942549)) (node (lf 14161633475) (lf 134703462809670) (lf 14161633475) (lf 14161633475)) (lf 6778806341) (lf 3539285)) (node (node (lf 2617548835) (lf 8486457135990288580660) (lf 2617548835) (lf 2617548835)) (node (lf 12248998395249496195084) (lf 7453250294686092181516) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 140203907735727) (lf 1008892084880637963))) (node (node (node (lf 13221798021) (lf 1117004865827602443) (lf 13221798021) (lf 13221798021)) (node (lf 3154468903) (lf 9371981919621785370682) (lf 3154468903) (lf 3154468903)) (node (lf 9076798002144061571222) (lf 8781650069469870669862) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 69826438225983)) (node (node (lf 1204243) (lf 8855247889082935050268) (lf 1204243) (lf 1204243)) (node (lf 105016045559979) (lf 8855446081551400173658) (lf 105016045559979) (lf 105016045559979)) (lf 105785658228184424395685918) (lf 3211559)) (node (node (lf 119859250954395) (lf 8855419034664868462636) (lf 119859250954395) (lf 119859250954395)) (node (lf 125908377247941) (lf 1071965570347876360) (lf 125908377247941) (lf 125908377247941)) (lf 108203214782563847118798886) (lf 3490145)) (node (node (lf 125905692565667) (lf 9371927873127721943092) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731143) (lf 8781559983183671934988) (lf 7449731143) (lf 7449731143)) (lf 7583965233) (lf 963864884028997643))) (node (node (node (lf 352267) (lf 1026938369496236043) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 9371972922318135263308) (lf 1450033) (lf 1450033)) (node (lf 16711885015) (lf 1071975465952673872) (lf 16711885015) (lf 16711885015)) (lf 17249067257)) (node (node (lf 10182836931262867980292) (lf 9150593952646429409308) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564735) (lf 9371981940512506298464) (lf 1564735) (lf 1564735)) (lf 1144036915530088654) (lf 3506485)) (node (node (lf 103914386186389) (lf 7527091336166825705524) (lf 103914386186389) (lf 103914386186389)) (node (lf 127008023044291) (lf 7969660049559096819724) (lf 127008023044291) (lf 127008023044291)) (lf 66527500755045) (lf 3424627)) (node (node (lf 11745419427) (lf 7822257256844736544822) (lf 11745419427) (lf 11745419427)) (node (lf 5839151123) (lf 7010483408616565243930) (lf 5839151123) (lf 5839151123)) (lf 2023651) (lf 954862082686615563)))) (node (node (node (node (lf 286739) (lf 963870381587218443) (lf 286739) (lf 286739)) (node (lf 11611234467) (lf 9150566945342316298294) (lf 11611234467) (lf 11611234467)) (node (lf 121510330671253) (lf 7969849208440028119066) (lf 121510330671253) (lf 121510330671253)) (lf 16712130775)) (node (node (lf 385041) (lf 1035953265466703883) (lf 385041) (lf 385041)) (node (lf 134153036538020) (lf 9150611997831264501844) (lf 134153036538020) (lf 134153036538020)) (lf 122610379350171) (lf 3244301)) (node (node (lf 10256632915856606773254) (lf 6863008545114027376684) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 175926021586976) (lf 134699570495500) (lf 175926021586976) (lf 175926021586976)) (lf 6913024067) (lf 3195211)) (node (node (lf 6375596055) (lf 7896125296833490157620) (lf 6375596055) (lf 6375596055)) (node (lf 14698504387) (lf 7010483400919983849484) (lf 14698504387) (lf 14698504387)) (lf 1957999) (lf 136348502523915))) (node (node (node (lf 1409359877) (lf 1080966172666970123) (lf 1409359877) (lf 1409359877)) (node (lf 103915728511117) (lf 8486457139288823463994) (lf 103915728511117) (lf 103915728511117)) (node (lf 122610110881943) (lf 8781442900588476366880) (lf 122610110881943) (lf 122610110881943)) (lf 1153058410315284696)) (node (node (lf 1187857) (lf 6715389547731715719196) (lf 1187857) (lf 1187857)) (node (lf 135252212498582) (lf 8486529212276024311894) (lf 135252212498582) (lf 135252212498582)) (lf 15101305037) (lf 3244315)) (node (node (lf 14496825494) (lf 8855355984270085161004) (lf 14496825494) (lf 14496825494)) (node (lf 11953940561512599404548) (lf 134706147213392) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 125909316706469) (lf 3490135)) (node (node (lf 11476967587) (lf 8043744285419708792884) (lf 11476967587) (lf 11476967587)) (node (lf 120960038027404) (lf 7305766414088694906892) (lf 120960038027404) (lf 120960038027404)) (lf 17114718415) (lf 1116978478555529244))) (node (node (node (lf 319495) (lf 981901273039798283) (lf 319495) (lf 319495)) (node (lf 7449468967) (lf 8412670172889455689804) (lf 7449468967) (lf 7449468967)) (node (lf 1777753) (lf 7969849217236121141290) (lf 1777753) (lf 1777753)) (lf 1720444884026638398)) (node (node (lf 5570224147) (lf 8043600157037493141532) (lf 5570224147) (lf 5570224147)) (node (lf 104466222637226) (lf 9150612001129799385178) (lf 104466222637226) (lf 104466222637226)) (lf 140202833862875) (lf 3326247)) (node (node (lf 18143888236557) (lf 9150593961442522431532) (lf 18143888236557) (lf 18143888236557)) (node (lf 1630279) (lf 5534689831825006821388) (lf 1630279) (lf 1630279)) (lf 127008828350631) (lf 3408231)) (node (node (lf 12148056197) (lf 9150593965840568942644) (lf 12148056197) (lf 12148056197)) (node (lf 16040714443) (lf 999876090070286348) (lf 16040714443) (lf 16040714443)) (lf 140753663541424) (lf 1035922479140667403))) (node (node (node (lf 81000833945388945089052676) (lf 1117010363385823243) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 132503030849709) (lf 9150666036628746534988) (lf 132503030849709) (lf 132503030849709)) (lf 136904298930389) (lf 17249018081)) (node (node (lf 14295408787) (lf 9371972895929856196636) (lf 14295408787) (lf 14295408787)) (node (lf 8523341879) (lf 8855473108646722584676) (lf 8523341879) (lf 8523341879)) (lf 53332689952801) (lf 3440955)) (node (node (lf 103914654638221) (lf 8264961099116549947444) (lf 103914654638221) (lf 103914654638221)) (node (lf 14497136836) (lf 6272568601973985820684) (lf 14497136836) (lf 14497136836)) (lf 1621361844068098150) (lf 3408249)) (node (node (lf 15503581351) (lf 8855274924974350483510) (lf 15503581351) (lf 15503581351)) (node (lf 14295916691) (lf 6494019610548032061466) (lf 14295916691) (lf 14295916691)) (lf 2040053) (lf 1008905281637974068)))) (node (node (node (node (lf 1106053) (lf 1026920779659116598) (lf 1106053) (lf 1106053)) (node (lf 12550758563) (lf 8855464076158700388406) (lf 12550758563) (lf 12550758563)) (node (lf 9003002017000365523092) (lf 999883785980477466) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783927)) (node (node (lf 647179) (lf 1117018059967332363) (lf 647179) (lf 647179)) (node (lf 1499191) (lf 9150666041026793046100) (lf 1499191) (lf 1499191)) (lf 122610245001371) (lf 3244303)) (node (node (lf 84023517546408279781031942) (lf 8043600165833586163756) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 5033746499) (lf 134701583761450) (lf 5033746499) (lf 5033746499)) (lf 15369789635) (lf 3178833)) (node (node (lf 6509830161) (lf 8486421107193269551156) (lf 6509830161) (lf 6509830161)) (node (lf 5436448843) (lf 6272640659568023879692) (lf 5436448843) (lf 5436448843)) (lf 110621361578709332299202606) (lf 819740897712504843))) (node (node (node (lf 2483200005) (lf 954875276826345483) (lf 2483200005) (lf 2483200005)) (node (lf 846773498580123788) (lf 8412697184591615311930) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 122609976631447) (lf 87967910199328) (lf 122609976631447) (lf 122609976631447)) (lf 2105565)) (node (node (lf 3288473609) (lf 9150359765465805717532) (lf 3288473609) (lf 3288473609)) (node (lf 991287) (lf 8855473100950141190230) (lf 991287) (lf 991287)) (lf 14832738461) (lf 3391773)) (node (node (lf 50031738740763) (lf 8855392013067104190508) (lf 50031738740763) (lf 50031738740763)) (node (lf 117111747289283) (lf 999881586956746760) (lf 117111747289283) (lf 117111747289283)) (lf 134155788124324) (lf 3490139)) (node (node (lf 15235113123) (lf 8855401024664405458996) (lf 15235113123) (lf 15235113123)) (node (lf 5436465227) (lf 7969876222341210996748) (lf 5436465227) (lf 5436465227)) (lf 9372026984762097385646) (lf 810742499986800684))) (node (node (node (lf 1630343) (lf 1035944469373550603) (lf 1630343) (lf 1630343)) (node (lf 12819243183) (lf 8412679180088710447180) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769429) (lf 7453340386469849055280) (lf 66526963769429) (lf 66526963769429)) (lf 141304358756543)) (node (node (lf 10403111059) (lf 9150422815860589019164) (lf 10403111059) (lf 10403111059)) (node (lf 104466155389082) (lf 9150666044325327929434) (lf 104466155389082) (lf 104466155389082)) (lf 122610245099727) (lf 3309867)) (node (node (lf 1279039888305635348) (lf 9371972904725949218860) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12027736550504384708614) (lf 6124985642184786214924) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 135805189808295) (lf 3162479)) (node (node (lf 125905692565637) (lf 9150611980239078457396) (lf 125905692565637) (lf 125905692565637)) (node (lf 62128917192781) (lf 7010456383720266088468) (lf 62128917192781) (lf 62128917192781)) (lf 974931) (lf 1144008872412823596))) (node (node (node (lf 112710479126669) (lf 1035947767908483083) (lf 112710479126669) (lf 112710479126669)) (node (lf 132503030833297) (lf 8265105231896812109908) (lf 132503030833297) (lf 132503030833297)) (lf 16711885013) (lf 3187075)) (node (node (lf 10537312389) (lf 9372062967922403770396) (lf 10537312389) (lf 10537312389)) (node (lf 105015911309487) (lf 9372026978707803340900) (lf 105015911309487) (lf 105015911309487)) (lf 1585320401457250336) (lf 3408193)) (node (node (lf 8117288054694580748428) (lf 9150404814656219037748) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1769668) (lf 8781325796003048243212) (lf 1769668) (lf 1769668)) (lf 15235375275) (lf 3506553)) (node (node (lf 11812520100) (lf 8855355989767643299894) (lf 11812520100) (lf 11812520100)) (node (lf 14698569923) (lf 7453250302382673575962) (lf 14698569923) (lf 14698569923)) (lf 2023543) (lf 1035926877187244043)))) (node (node (node (node (lf 1204359) (lf 1116992771199516683) (lf 1204359) (lf 1204359)) (node (lf 3288703013) (lf 9150620988537844842550) (lf 3288703013) (lf 3288703013)) (node (lf 52232775720983) (lf 8781650062872800903194) (lf 52232775720983) (lf 52232775720983)) (lf 9372063017957162926262)) (node (node (lf 81605370723245044590002182) (lf 1117019160485757030) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 8486484176279750525014) (lf 34638307581975) (lf 34638307581975)) (lf 999920078253801626) (lf 3178773)) (node (node (lf 118209782145171) (lf 9150404810258172526636) (lf 118209782145171) (lf 118209782145171)) (node (lf 15235326147) (lf 134701986414640) (lf 15235326147) (lf 15235326147)) (lf 15504007331) (lf 3375445)) (node (node (lf 123705863938193) (lf 7896161325630509187124) (lf 123705863938193) (lf 123705863938193)) (node (lf 5436448837) (lf 8781397853597086302220) (lf 5436448837) (lf 5436448837)) (lf 16175194319) (lf 954848888546885643))) (node (node (node (lf 11074117765) (lf 1026932871938015243) (lf 11074117765) (lf 11074117765)) (node (lf 3288719403) (lf 8486529196882861523002) (lf 3288719403) (lf 3288719403)) (node (lf 135804653068439) (lf 8191246172719034187814) (lf 135804653068439) (lf 135804653068439)) (lf 1810621)) (node (node (lf 10805715085) (lf 8043591149838238384156) (lf 10805715085) (lf 10805715085)) (node (lf 1414164371814629418) (lf 9372026971011221946454) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 69825498701915) (lf 3522845)) (node (node (lf 120409073885339) (lf 8486466138791496826924) (lf 120409073885339) (lf 120409073885339)) (node (lf 13758931077) (lf 1071947978161569800) (lf 13758931077) (lf 13758931077)) (lf 61029942616103) (lf 3318163)) (node (node (lf 11611185315) (lf 8412697181293080428596) (lf 11611185315) (lf 11611185315)) (node (lf 5302214727) (lf 8781541968785162420236) (lf 5302214727) (lf 5302214727)) (lf 62129856913489) (lf 837764092583575563))) (node (node (node (lf 145136138895364) (lf 981902372551442443) (lf 145136138895364) (lf 145136138895364)) (node (lf 16040452267) (lf 9150593979034708475980) (lf 16040452267) (lf 16040452267)) (node (lf 14564384981) (lf 1071965570347958342) (lf 14564384981) (lf 14564384981)) (lf 1153061708850118878)) (node (node (lf 1220629) (lf 8412679153700431380508) (lf 1220629) (lf 1220629)) (node (lf 12685058221) (lf 8855464099248444571744) (lf 12685058221) (lf 12685058221)) (lf 1008928926708973774) (lf 3309873)) (node (node (lf 88521223397525) (lf 9150666019036560490540) (lf 88521223397525) (lf 88521223397525)) (node (lf 15503777987) (lf 7231790286609372577804) (lf 15503777987) (lf 15503777987)) (lf 1108012517094375590) (lf 3342703)) (node (node (lf 10847144907794593103878) (lf 9371981916323250487348) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728595) (lf 6493947550754970746902) (lf 1728595) (lf 1728595)) (lf 1666396739890462770) (lf 819754091852234763))) (node (node (node (lf 112711552835717) (lf 1144034160575987723) (lf 112711552835717) (lf 112711552835717)) (node (lf 3959857203) (lf 8265123246295321624660) (lf 3959857203) (lf 3959857203)) (lf 2040025) (lf 3514795)) (node (node (lf 14295408773) (lf 7822230229749414133804) (lf 14295408773) (lf 14295408773)) (node (lf 105015844192430) (lf 9372063014101892137072) (lf 105015844192430) (lf 105015844192430)) (lf 123709890961569) (lf 3195205)) (node (node (lf 8117414157133615890572) (lf 8043618184630142189620) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12175256455500754599946) (lf 7010456379322219577356) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 15168258218) (lf 3416479)) (node (node (lf 1441958) (lf 8412670160794827784246) (lf 1441958) (lf 1441958)) (node (lf 46734814781461) (lf 765696606027989018) (lf 46734814781461) (lf 46734814781461)) (lf 8523800679) (lf 1116991671687872523))))))
set_option maxRecDepth 524288 in
private def p26993 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17bc31547578ee61d9a396c7730e591ade3bf86b68ea71dac3a946c38ed61b0a3a4c77b1aad19d63bd86748e1b1dec3ab46fb8ef61c3237cc6fb0df11bce37d86f28dd31bec37446bf8df61afa3a3c7490e8d1cde3a487368e5f1d2439747258e921c9235ec7490d791d463b087508e2b1d8438a467b8f0619ea37ac6f50ebd1c7637a871c8e7f1cfc3ae47558e7e1d5239ec75b0e791bfe3be86fe8bbf1da42ef467b8ec6177a00ac67b002919d633a80149a1f013c68740cd819a0134691462f8c1e18ba66cc2d919b1335616c8cd4996b17bc65a46338bde18ca64cc5ef193114ce2f88532852717d41494c7b80aa31ea0f9c05503e5104e2f984128243014c09045378be214da29ac5f10a6910662f98418882b17cc20a44118be6104220bc5f3082d0a562fa8294851f17d4147462d8bde18b2654c5f5195131be02a8c6e9b2719ac3204d918a4200a20bbc5150afd05d60bb863f02e918ae233860f0c550da602b83689b1f138c27283f10941363614e80588e271bd43894d8b8192043a6c4c0250699361e01181489b0b009c1a64d838232037234cc36508911a5634a82088d27013c349409f8d32027a6c0c47b0a1535fe1e980ac9afb012c6934d7b8e061a026bcc47b0a0135de18b837e9a1f091c687470f8efa1c3a6bac25301591a4e14c81e480bb012c04f86930ef61a0402e80051a2135ce13b80ac9a5f027c6978110872f0e5c1ed4d7180aa09540564d6f89d20f626b6c03f011135ae27483dc9ad30a7c02c4d67818602b26b2c02d00e1358e34286d49ac302dc1df86789a6b0edc0258d349abf012c1aa4717813e1a4c3bd871707b5357606085d480b7012c003805a8d3b1a7404f4d5b8082020a6acc04b022119e602586789aaf1a4c04f406180960182688cd1103bd1d963bf87650bbd355634286dc9a1334240304d538096016a68fc04b0066016a366c4ef07b9016602580590e7e1b340ee800f000a347a02cc04b0d121aac02c46d78e7e1b5a380c76b0e0135460d782368e171bd43854d4f805e012c05a814d00b61a84073468f8d0a1a3a6a6c3e50976121a6a5c4bb15c5081603382049a931e14376c77f0dd91a4638e86f50d2134ae060822d1a5519fe33f87249a8f1e14399c77f0e651dc63b987708d371a6c04f4d458e5e1d243c447218efe1c826a1c27f058135060f682aa9a7f1804260864c8f030a0c17a82c08da71e0c3c08cf08d431a843be86828d2b027c34a86d28da31dec3684d3d835615140f246c98ed61b22342c76b0d0934de026809f1a5e045a375c7830dd51b6e36986db04d51a363be868c9a17342c1354d2b807e020a382c1bf03f11b163be86d28cfb013c69b46778d8a1b3433b867d0d021c2469546978d2e027a33cc09f0d261a5c33b86790d021c14695cd2b00b934ee3b587049a730f342734d378356077a69ac31706a934ce0668d2c8d4f013405b809f0d261a5c33b86790d021a9c02cc0590006043a36dc77d0db534b6696809e9a631dac3534d2f8d4e1dac34b4d2d8d3232ac08746df8cfa1b7a695c00706a91a8e3bd86a29a53013401880b51a4f0164684c09f1a121a02358c75b0d61349612e83029a37346c3624d23830e043a690c77b0d891c0e3bd87028d2b1df434a46cb84ae0c0a354c6a90eb61b2a68fc10f00b234763518d1b8ef61a02360c6c11a331df43504d178cfa1b3268ac3031a2709841574d118d9a027c33e869a9a1f06ac0ee4d0d81ae0522685c09f0db234263bd86929a0f028c1814d058bf2192c63bcc770c4d340e1e884e69a0309941814cff8cd2168c3304cfd8be60cec25984108c5f17cc22e862e99f706d42f6467f8cfe1dda67cc2c10bba121a67bc11d055d33d603b83b299e704d40ab4cf18bf21932371c77f0dc533be17080f9052317d41484ced860602ac27246318bde119c3184ceb8c223392674c5ef0cda18aa673c2b9120933962f7863099c706c40144ce189ea0f843a28cdf8e46101266ec6030c99336e16e80f919b317bc1484cd78be60fa422f84b501f6104a66ac5f302020a42669c3e308091d9e3b385de99a31ae4391c7730e451cc639887830d69333e3058660999b17bc306862c99971cdc3a486f099931c7c663c7830e6133162f7862a9987109438f87298f061ca2372c7730dc9330625b8077033e05ea65fc25d043132f62548389075532ee3138cb989e632de3b887730e8914c62f88530996b199c3164cb3835e0b52113c1af044e0862658c43d086a0372225c321089529a66588a690aca15ac5354a6994de159c5344cb194ca298c2b48a608c6719bc3194caf85b60b52656c70719571d6c3544ca985b20a3a653c0a9005106c60d885ec994b182c30784e0994717342ea825919430f540564c9f81aa0fea64ec4af075d326e2f385eb088d32663068630863b0c7418f85ec992f12fc27b473b8ef61cea64ac4af0765324e05081a2992317bc3194c8f8bde182c3174c8d818609ea645c2590b6d112e1e58390888b112c2f48444991317d40e88536990f12dc642c2e30c81320e25b8640990306cc10c474d8efe1d3263fc4af0c8131f62f481f1055d31ee2aa8c6e98f3035406d817898ef1db463ac7830f012a1e06d814494f729ec5438453155529ee22a845714f531ce1f683ef005131c614182e9057d31be0d9825b03e531b625d83e50909) (q (ReplayFast.packedGroup 6 0x115c201832b07653836701866b110a18dc3c68e3f07be17ac1f883eb10d2215c2288e0d10820e242bf857904be16bc71686b91c0a1eac0568e4180ee0eba716ce030cce228431c8723080a0ae47164e0d9c0619a47064e3f9c0619a444e86371c46126a71ec13f1059382e1f5849a9c07380c4208e0b1c1b161444e4e039c16227470187390de6383444284af0b0e160c3e7888f1c1217c43204e0980ca019c16d82df1c1135ce1378d729c7716343e74e3385b61902714c48b10ed380e7148e0d110a38cc70185e90cbe16942d38e110f1a141c71ac1a10159380e70187ab1c5238344428e331c221e3471d865f0bc238d271dc5a70b4a067c2834e1b8b4e02b2701ce0d110a38447198507032638ec70d8e030cc538ee7148e0d110a38cc2f08e398b3a197a70dc2e71c1a22147088e331c3621dc24e806500c6019c320815905921ad441686eb0585067e0cf80ac9c6f03ec2094e358c16228470688851c22190417087f70c2e0ad440c4e3380ca01a425c84cf09a621dc43483e5091938a644e8e0d110a384470d88771c523882718c0e302b538be0e8828e9c5338a444e4e2d81be38ae14887f69c53383444284cf0b0e160c3e7888f0be20e24320849f05c60b6c6e94e2787122102712c46d0a01388e1c48e218b0a210270dce0d110a384403280691bfe1224245885709720f944348e1588b21402708c06500d212942568e229c1b385470686f10e6e38440328069096a12ac7114e0d9c36223c70a8e0300ca019c71087ab096e21042c2858d113a1f3c28a859d0cc215ec17382111c19388670a806500d2381435a8cc71c4222742c28841095212cc711c8771bfe215a710ce0300ca019c71082e7058620b417c8819056e18b44504e219c06387e2ce86609c37385403280690b12210425484b7096621dc3d588571bfe385e39c86bf1c093856701806500ce38543d58e1b105a385c4478583113a167433082e705861bc435e8e049c2f386c4168e150f56019403385f10c82385c3e782df0fee09fc70282c51c3b1bac35a4e179c06019403480670b1a161c420889d0a2a16742bc865f1c2e198270dce031c36223c2f8864105b61f3c2c3889d0a2a16742bd82c70cc1386e2c1858b113a1f3c2ce82db042219042f1857a9c2b385441682dd0c82178c2f8888f0b06162c44e87cf0b3a3866108857a9c2b380c032806900c6019c70a888f0b12160c2c58841113a1f3c2ce82e30102197c33086411616385e25c82e707120b0c43b86f10e6e122270ace1510ae019403480670be2190417082e30fee1f3c13f858d0b0e0b14420889d0de214542ce87370af237fc1c488769c2b380c2f9864105c60b743e7858d0b16161c420888f113a0d1c28a859d0a6a19842bd825d044d384e28a85329c231af470287aa9c1f08441674e0d858620b2705c59d0b99382641687f71c0f09fc1624e0580ca018c7004e038c16228430b82b7103138060ca81589bff0f8c2454dfd8c2a19926fdc0bf015937e625484a09bef0c5c6f54de187a210d46f08495033e137a6fac0331be702dc6a94df18a3615e26f7c4b102fd37b60198deb86aa37a66bd8d529bcf2f1c2a28bba9bcb135c1f8849a9bc7035c0a14de1892a2a1a6efc5bf0a7a164a6eec29b021d142623d85038a1218dc2814ddb8c66068a6ecc3f1094a132c24d4dd7824210bc0984dd581a6057c0a14dd38286051c06d849a8db708740d486da8dab091c0d582bd053e1b520b7c16f0c8136462918d909ba3152c2a885ec9b9f12d43204dcd864a0c8c2f64dcb85c20a3a34ac06704920af434a4dc99a36077a6e3c68100bd371633485cc9b87134c2804dc18eae1cd42424dbf8ce2328e65185008dab1b541044dbd87a20da26ddc68b0e3a0f722e5c5cb0c8136e62d7865e9b6f14542984db58b3a15f26d9c30305ba0b526d8c2991a1d1b0e02980ac837b06a410386c3037935962598d649b5f116c1f48cfc9b5b0c4c1a94dab8b3e02b2144c5930dea1b3a073c0d1024100de01b828901cd36a600983549b4b0f546d24da7848214fc2e08592994309946504da58cba367a34fc69f01cd368e13f82be978b2eec2a08bc4833313c40cc40159956005234fc6a30d3d368621181169b3f09942db4d9d880203a22cac73f0b29366e14b82fe9b17362c17f4d9986320da26cbc41b0a720da23bec1b103b11b563be86d49b2b0c0417f86151b17099432f4d778c2a197a6b2c33b0755358e19e85308db708fc36d82069ac3099432a8302846300fc05f823102de020a6afc65d04ca0c126acc023052207626abc2650159353e15d82fe9a7b34746a94d299ac6354a691cd531a3a0332688c2650caa0c12647c667191d1e0e3358c7e8eff19b464846c38d861b523bec6c91a1d1dee3428d528ee7013c688476b80d2358233bc0510ced1da60c18d288d9b0eec366476780d235da3b1c0511a79032e0658d4e8ec3060c6c5475f830635623aec3b91abd1d6e0318d6480bf012c02f41dd809e0772038c06300e1081e03382068273019409c435780a20d5a1aac05106a90df6034837c86a701441a9435b80a20d6a1acc05106b1078602781e083cb013c0f241df809e077a0f1c04f03c5045e0268116822301340884113809a044a08ac04d0229043e026810e86f701a41bd406f80c601ba104c06704110dfe034837e8c57) (ReplayFast.packedGroup 6 0x309e61388850ca2228c715844f08d211d4434885709820f846db832b18bb100c38f872118ea3172715cc271c56048c09882b903461fdc06181d1040138ae09182b90fee0b847154c2788f6309c3d58c97833a3302613cc270f1a17c464b4e2b83a20a52651c0c31945325e4208cc1192e1ad4375858d0b0a1f3c44e8e091c4f19c43204e238ce2142a613c63f094a12c42568e1110ee1eac42b87390d7e309c2278c971983048c0984c9780ca018c0c98158984f048c71e80e31c552e6e1f484128f1b0cf46db4719868e14d2091c0df00ca018c091815b0f5603e47244123824639221d3c61d023a0ab2091c6b500ca048c43b8069198e37fc080885682ab084465741238246221425280df0ca2228c2fc806500c605541ef85e507d60fc442b886908a6101438f87270e4a31d437586bf0eee056c31387ab074e20b438c82dd0c9619042dd8671113905560918885094a037c0aa849d09362ecc44785f11c46227433886411736375416d878c976716247134b9b894a18e428341558ca2228c2fc84b902aa1e143268b9b05da20b25cdc651114612e42fc81550f0a193417386490b1e129403280630e321eac0ad86b50dd62e6c24b8bb3059e309c10887ce984f162c4478c158a2a15e25d9c2cb0af92e6e25082d11c121e363e7858d1c4d1c66173871585ba04fc1684155899a129403280630d6e1bb40ad87ab074e20b409f8154874f1944451806500ce0b1617682c282ab1e3416e82d105aa0974056819f198205ec42080751c75048e06f8651114617e4032806300ce048c0aa885708ae38f443b83a70e2a1d0c3a086b70dda1c8463a84050bba056c16287190f5620b425c82dd027e193417382d0972712a41c4849a8e330194031806702b60b143d5882d09561c6238ac6511146055442b8457024613cc260886901be1c542048b7586562a1e23483768e2b1c9c35f815510ae115c32888a3024613cc26088690972037c1d3806500c61c543fb80f902b61eaa38ac2b510321aee30e811d08d2111a1d3ce3d10ee194445183df07e21014434872109820e9a0aac1230ca2228c0aa83eb07d2380c43b88690e6612fc22a83a78e8613ca0aac12301be0194034806302aa38fc3d581010fee056c35d86b50d7e1c54663874b150e113c2768489074d2a1e32888a309e60ad425c84c1103221a430e811d08be111a38cc13f0939055609180df00ca018c0aa8651114601a403186bb0d7e1c543a584f9192e113c1d3c877094e33f4208884106560e9a091c71910ae048c227845510d20fa467e88410b12223c206c51508170d04298415582aa38fc3d541238e32215c2f9865111461e3403180671c8a38bc43b8c150972130427788690816129c1f5849d09360114206831b01a600a45438ba9172606dc0d98dd50bda2e6c166861d17662064091829f16e92a1e069804502ca0ea404280bf0286085c613440b80ca01a4031840b08b62a1a60ac71910ae38fc3d58e4b0d6a1afc63a874b1829392e06f806500c6056a717c6511146019403484bf09121cdc399878918bb1d0c60ace2f09e92ede31c85cc950f31745db8c150822059424c8a868817019420584a7096a3054723c0d30289391619583770e3211d442b4e4390ee38a625f84889c07019403483df07d638a238cc0df08ae38f443b87190e861c84204832b073e32f4420471981be115c71e88770e32380c0ca87aa9c7b01940348dff07c6337e66f87349c07037c701882d09de115c71e87851c5d38f603280670dda1c8420285dd0589380e25584ef08ae037c09f8e2f0f0a1c84202840907be380c2504e2f8ca2228c2fc83090c99380e1cf8e268e33115c06f865111460194031806709ea12e425f84c110ee21a41f887190ede1adc376872102b610143d585dd09560b1471e849c8e33115c06f8651114617e4045800d0002025c03280630c4e1c640ad87ab0956127409f81651baa380a710c33d0765380e0318067171a20b432888a305da34945c747198d721c8c20485c5073e14a41ed832f0dfe1c62328ce030cd222747108e2f111e380c33588850ca21bc435e8e050f5619a444e86370f1a019403480630b0e1f3c0408e4310ee0e240bb83b11706083c19c834b027a00a2721ce030cd6221432886f10d7a38143d5873700ca01a46ff8d4d10ae335c4344e3f820e3922328ce2f0ca2223a717ce030cd238362c1889c8a2f146428b80288ca3380c33588851c5e1ddc3a3866711423834328887709b221a422a84b90cd2227427983d710820cf465e4e2f9c06199c4508e0d0ca221dc26c88690bfa19ac44284550cd2227431c86270ad60ae44478e2f0fed19467018e0d0ca219a444e86351c7e160c722888e9c1b380c33388a10cd6221403280691c1a21dc72388571bfe115c39a87711c85391e70688771c7e380c33388a10c6e391c3b78e43089e104c0808e4985721fda723ce3f1c0619ac4428669113a18d403287331a9a160c434888f0c2a391628a85ec9c87383443b8e3f1c0619ac4428667114219a444e86390c6a0adc40c86170bda390c41682f90cca15cc1674e4380ca01a403382c3058a17742ec848b0c4e1ccc18487430b8a13e271fce030cd6221433388a10cd2227431b806500d20f7c24587350e721c8c35f8e050b0a161c2c187ab10821f3c44780811c5a215c1a383b29c5b))) (q (q (ReplayFast.packedGroup 6 0x48a113c25d044d118e3378462999f199c6674c8184b63202794c03f03b13c9e2a286769e4b04fc24f4f2380ca019c7034f2187aa3c7e12f80ac9e3b0f5c2794c9188fe324278dc45b082137ae234844483c337ac0f04f19816e19da78bc2d905a13c5607381308cef37ac33b4f1387aa19742714ebb83563aea788c4d9111d3c3e33586629e1b010c0854f0b895a104a784c6050bfa180457e4f078a261562782c61d087a0aba781ca93065a29aa681c4351a05125606d84949e030fac24e4eff8a3e00a263bc5f918ee19221bdc315072a0dea77ec0db0932052277dc3cd092e138a77cc521070e15e277bc4b105c6389a77ac1ad03e52186108823290a308946ad484b90c2214422a884a90c3115c22988609de712dc0bf4ef187c6100a777c4970289089e16382269ddb0a5c7214eeb8cd21902774c18f08460442773c4a9075d0ac630e82b09dcb17ac20b475b87261d6a33ec2470cf93b8e28985329dc317ac2f384489dbf06543d74561849a35a22aec5610bce157276ec5f90c913b6e1c485789db30bb46784deb802600146f54ed788fe318a6f6c0df1aab064c0944c6b85ce3172632c3e10805318e02b8374988f0c4c6f64b499aaa09aa5a1c05700a60fa42244b3780ae014c5a48b3708422d0a61ec2ef18791aa60f286a9022d30fe6318c45187e14f46234c6398d6318c29f8c6498d715042a28c6a9dab1e243a384f29c1b0b8c7064ed38956190265ac60b19693b4602a8053055d3b3e289855e8e0f1a1c383805b06a519de33b81de9d9b17ac0dc4ecb895605fa3bdc77b0e351c4600e8021004e31cc20a47018e021c42764c5ab0a361562763c3a91d8b0c6c1c84ec38c2e198224ac4950291320e16e8c829d83120c09c4ebf865217b275ec49708953aee12381e49d73036421c81209d6f12a41c08de4986730cc2c94eb588c21402759c4871d631cc40ac4e9980da3a62757c5fb0c4d3ab630e85ec9d5717e43134ea987120ec2753c5130a613a9628a820b0af53a8e30e84429d4318dc1c183ae9d3f12fc2424e9d85c6020411b4e9b866a0d140144e9982ba33442034d898032362274bc47110313a5623b8cc49b9337246a94e938e52109a67fc61319fd3a4623c8cc488c7118c3284015802a1d82747c5df0e4a100a746c7250bbd3a2e25b83ae9d1311d42094e878b1e192a742c46906ca0dca6fbc59b0b9d11662568459173530ce39f869a8dd31ba43934c138d0e00b46a94bd9832a30ca5c7c46b0cce19420a9c3bf1bed053e0a9814f17b205445c74be78c4a304a0a9c15317cd3a0e25f84868d1f00b46a9868f0eb519fe33f84049d031d5c3c34bd78b3a174a0a9cbd702a62dfa0a7c14d029e2d7273fc1b70bd939f63998e7b8e8613d273cc4fd09c939de12681910d2d39d621c832306d139ce27584c69ce3030411280869cdf0b340a14e6d8bfe192a735c253044239a60d782188da71b4c3b64e6786ba00a21ccc399072a2d7a6f4cde906a539966a384869cc70f4c32f4e61817e2d9272fc3b91bd20d626cec55503e51a8601c8d9c8803097405640e98802354c35080e89a5f01346974e5d808e00a272dc66b0cbd396626983009caf147472ac61b0bd9081e11f81a9043a081a729c3c70a7a0d52728c0d70241393e17082909c870b3412e82fe9c7b0b3465f4e118182021a706c4b7010205fa319c39509e511f623e86329c130f84228840498bb0f8462e4e038982330669f8c9789ea1d1c3c44c5d88a234fc20287230f0d2c461778cdc9143184444ec66d0c59223e1f8849c9083034c0a14123824622845888c5d0cda22742c18585111e1e344204c5d824632444504c27867610625d9c4110bd614c2588c12308fe2282451c3eb19f9221612e830490ef0fac208485788f220623e7c5ef0f5719b432046518c1e3312091c1230f56215c613888f09661f3a091c1230f56215c328844f184e223c20c833b0f9f162442046518f56215c3e7876f184e223c0918651114617e4313856b113a21dc44284ad08da19c420988190a0217341f4859f09cd21de3e7865111461eac42b8743024611d46608193103221dc434c4bf09e9206625383eb08251eae3e7876f184e223c32888a30bf2162442087ab0c4e2c4440c8529110a2ecc43447ab984e223c2c1889d0b122104032806900c6113c22b8453110a21a42578e23192e2c2c0c987ab10ee05643988dfe90331f3c32888a3162222143c2812308d220640968375097212fc21c8b9310ed2ece32888a309820f8462e4b11984e223c3e7876f0ca2228c2fc86270ad622743c284af0ce217342c78649097235e2585c3891bb120b62608d3f0fef0c2427a47cf8e66309c447865111460194034858910821f3c70884a91c8622123e7c6ed184e223c2c587cf1c1216244208e0d0e66048c03480631c9e21dc5d98e0310ae20b432085f516222c2c3fb808101c61eaa416c6ed1c121adc32888a300ca019c33888851c0a1eac71e882c9c07309c44787330b1221040918e029c9f1944451806500d237fc7148857110a17cc7134e039c060cec20b4e4d827e0b52706cc271c1a223a246c4c50919392e1958cbc9c930fac20b482d858a20b2722c081076538fe1958db6852b075414a4e3d8952020471dc13f02f938be08e861d0899206632888a30bf2193417382b7074e2062715c61d0559) (ReplayFast.packedGroup 6 0x8441718081039a08e2866c2b9135d432e1e88374a1930d741ba50c78e3a0f6a862c5f90bfa2afa861c5670ad6276a860c13f094142fe2ff8ab8a17b028c182419f8a02142c26a819ea1770ad447e50b984ae0c1285bd09b051d42d623d8e229b8719ac6e150b39ed21ff2858c47b06ed42be3008d450c9142b63008603140d429e30690a6a157029427350a98c22429e3378e90a14b162c48550a387c60f9453e50a18572276284fcfe9213b115453c4e8981f63a2277fc6190bda147628e8efe9a8b35142134e939d261db2319c7450c652e6e22d8b9aa13707040e78028a133186c0f8851d06be157a79ac2b91e6926b615c89aca12f27941598a2499ef187467b5095897e3a0c6a38cdca1270ae44e4491b856e246a848c2b7057225c2847c2b9134942367ed89ce9fcf0ae47f34fa985723ea22d1c6690b453f4e7e9899aa1173f144e2491d856e2472685c0bd0b86091468550898572268a2d1c5a30b99421e13c85d0a10b182413e85de9d1b3a342034e658c020f942628e650c99420e262848d1a8e2c42779c07d1de5420613e86090ead41fe22e8b9aa0fb12e464bcc970c9941ee25b87cea0f30acc50d50778c2241d623f8ce4954312fc2608aa0a0e703ec23b8412a087410c2505071a0d60db2837c33b2065137626e8361088935fe02b8d7ea0db009c1fd506b9b9a0da2834c44708920f442715067814a1392832c1d11951418e1f98fbe9fab1e147ea506187e617b282fc4bf07c6115c82e87350f0e3a0c678813305ce3c5a82ec72320b2101282dccc7090d416606f8290a0af1cd43918ef09fab18042608fd49eff13047bf505585662832508c2b31421221616a888505a118c63078630a0a719b431550518b4a173237ec6750dfa0cba827c3651f2d413630d83650abd412e1f18486a09305e40be80bf010d0ac608e82b09d070f8c741504783a614da822cac907c62a221c0c3810755410e1e684e4a083014c097503f80a604b281ec3cd079e3faa81dd03b138e12ec4dd503b898212fc4d75039814a137a81bc2dd05a140d62f482f905593c6e1f48f1a9a6701346994ed58982115476a8edca06712d407d8475083140c615c8fdaa05f0d047534c778982115463b502d8266122a64cc477193140ae1a38ea6a05311ac64c502785f20b42812c2f9059d408e23f8c98a043183c672501f889e3262670c45119c13fae3338feaa03b057c0a24fb9897e3ee280dc4c1155d40661778d3e8a3f186c28f85eca02f00f40608082a02b187c2f65013898a12fc556501181560c12807c4c5154d403628c81c30a65402e28c81c70a654026159891ea00f18642f64cb999723aaa802c305059d400e1f1900187c22a8a67ac4b719e93f567ea86489fff09d479747f78e861fdc6784f9b83e23e6a7fec5e10bc615627fdc4af0a013fe62c785d09fef13043244ff58572234a7f9c2790ba933a63078ce89fbf0b7409f8fde9f0f3e1c1454ff18c3a04742234fef84f209c40564fed80e63cfa7f5c60b0cbd3afe1938ebe9fd3114c22b8aa69fcf0adc47c4fe58cda17327f1c66d19993f8674385cc9fbf12747eec5e50c813f2601f80849f573eac7e489aa9f570ae47d54f4b9e960ae47e34fdb856628527ecc5671d5d3f5e35f86f9032a0b6c65782cf02660b9c700830f00d6099c11b4fd58b1e17327e9c2b313f13f4613a82009f9f3a6c2984fcd85f2185c3314fcb84ea1752670c4c119c13f261598a009f8f0acc4694fc58566283a7e1c2650ba13f067188e1d1e451cc63988dfe99a333447044fbf8c2a17b27dec6190ac53eee2eb864c996f13d465b86269f73130454e4fb79baa14127dac6671e8d285e15b8a169f6704cc0bd4fb18bde19bc3204faf87e600a26f5c11d1bd53eb630182ef0c953eae15b89689f530adc4b64fa385f23e8a716c4b71c593e9e19e8e449c5b1dbc3908e2c9f4b35cc2e94fa38c2e19927d0cccb1bfd3e7e309856286530ca47cec31b0a613e6e30d82aa9f3315a47574f978c321562221c5eb0bce110a7cac33d1d4d3e4e19e85369f2307342994f8f8b2215a46824f8d855a3e2e06b81449f130cac7534f878bba1012664cc6d199238227c2c2b712dd3e0e0ca815c9f03073429b4f7f8bfe16443244f7d8c1e119c2214a75897e130453a4f7b8c6e173274fc3e31d3d3de60148f7787ea17b27bac6710b992aa62628aa89ee70acc5034f71817a1c5a7b7c02502893db666387408e631cc47184f6b88ae102278acf15025d3da6159881c9ecf0bb45214f659d56189c2fe89ba9983130422882ed032a33027b1c2b914853d8639287771d553d7e08684269ebb011c1d94f5b85720acc50c4f59856e23427abc33d06e13d5615c8af49ea70ae457c4f51857222aa7a7c8f301c62a5a7a6c5911cd93d2e4648f49856e22e27a3c60b0cc53d16069810a9e8725d415b89e09e8306540ab4f3f867e0eca79ec2f50f023cee6a4864a9e73115c22889b89e6f0adc3ee4f35856e25e234ac1890d2935660688d588e0f02e43834f3387e21aea73bc04f1ced39ce1dd8e729cbf02e472f4ddf878e377a760c18b1d813aa62548ea89e63095c6b34ddd831a3772246c3e509193cbe33885d48d9b02ec3664f2d877e1d9a3b1c24b0ec53c962558f2486f70edc1bd485181822142722c4b71c8936761318d9c8ec301343b04f2b8a8a)) (q (ReplayFast.packedGroup 6 0x34ac11281b89e6f2b74545845715e13c661e5832106d13c062c385929ddf0f242cc45498ace1522740c3891bf138de15b82b912cd389608e812e969302dc5a48d529b5b12ec27a4da184c63bd26c2c0471b0a0762630c3b707b5310e02381d8987b00a40768290983b12b43388e2497c30f842298f610809041e0838e4e97973a043264b3789561f3a4eec3cd0721227e28d855a911318fc209484b871e126a0fccc6f03f120061418e0105d21ad437582c08ff3011c88047f59996121a3f8c05305a2035c01447e984823c620b8ca1f056627720b7c17102dd1ede14e8d0e8f1f0ee42108dac8e5f096c056472b877e0c5c1a94717843206dc2bc40e981ae3bba017c02f01d10e7e0c78da085e314542bd42818b3a15ea0b6c4a71e0102a6054816d002a015402982b905660abc40e40a9996a02a20cbc477191d05b60b687dd01520adc65a87fc82db0054768415f8d0e354a054c0a9002a015402982b9056e0abc3ee40cf8a363862054c0150152015402982af216502a623f8053025a02a44008ed71ea102a605484e50f96007c00b80cf0216065c2608b371dae443c0298be100aa310c097829d02be05b460e8bcb016200b46914197802a1fa402a8053055e0acc40640cf8142014c07d81a3025d012635e8f40802b3b5c0248c93002a113c8204049802a01242f480cf089e38dc42540cf8f96005402484570c3a0adc66b88088093005422780530092324c0974049802a17a43fc844f1c6e443a00ac7b71dae1ff43fa88890f6e1fc476b878f0f9617dc02488ab002a3cdc42c83e1084a1cac397872d0e421e243a28c650c9a192427a84f3073e0bc417985bd077a065c38b40158f6e1fc44448c6108ea22243f88ed70f6e02a420d84e5002a033c02a805311561f2c42c828105ce0aa2140ce031bda3172067c8ab014e015440e83051879005644487f11dae1edc45587fd0f963cdc42c8f6907c21e3c2fb8049052e186c44f83510a8a150c32490af0f0a1e2439087650e8e3824067828109ea039400a4f378f6e1fc4444847518c302a420d84e51dae22ac3e585e900ae0154029914918c2310c5f08859228a1e243a3912d1c6e1eba444c7b71dae1fe23f8c7b70f961fc43fc860b0c22183c44482b30fd11fe63fe886d0c3a3da23f8c7b70f96106c3f887fd22861fd630b8f688fe31f2c260860b0c22200415988208f6f0ae43db47e385d2350a3dbc7b70f963cdc30e861722961fa23dbc05700aa014c15c82b70fba186c30b82a90fea200417386d31f1e159c3fc81ff0fe209d47ab87b70b1a1f8a1f3c0c907ce109a71bc4b51c6d453609a8d4c9d1312d474440cf819e0324202514b898220028a4c3e100ae01540298c4317c231848a287850e42100c8a3c32b06dd45162fb864d0c920a7c2a2881d0c36227a8a1c8ab098221b2444c80d09822082440c10b02591fbe30a805700a60fc426c844c8f973b5c44480a7014201540ff81fd0f9609ec0e487ee8f9701540fe81ff04ea1f2c8a1858b1101450e76b81d1228519ee13f867aa28722243f7c2b90fdd19fe33f8626a283108c008513f8e423192707c2db1c1d443e20d884b10b2114444450dd85be0a42867c08121b9430625590c0a0e712d4839486185b621827a3c6671e8d42fe252910e9bd312ac8674d2d85b20a4243bc4a710ed1d7e0268d2c8e0f060c85f40118e0e32ac3af8011000637a289ec365227711a41ba513984ea072410045078cd612942834f478c16197c1328f46a26f0b7c0e4828e8b6b184c2da8660a26b14c48068e9a9d2319ac748513385be1902748c60b1d213c2e2388f0a9c3709a418745a58b4a386a898c1c9195144be12c8d668a0f133c283512d832a13d2895c11d08d204b2369c6d31d5544a625f8cdc9dc3047c770512782320aba892c5e901b9448e13885a10ba13e168188f84a22712ac88951218c3a112288fc2a903ea14cc88ec5e70559446e0f481b8a23307b418150a38bf2428a88bc5530bd9445625c8504a2273794056455f8c36157a079c4b518e603cc0144a77a02629dc5645061805204ec16850578c3a41827cecf091f393a7e82b8e9ea22306b467b510f8996223a886c59b0af5442e2ec864c9eef18647bb51098c7205fa6c3cd870431243e17782ed121d441e17682c0a19f04f48674ead87e23ab2882c25304b215ea881c2530431440618d8028a17f03240884327864e0e4253fc64d19ba29fa851cf09217d400652682e9144905e68519001150503ce87780f305ba04ec06e812502f143fe87b8c14a1fb0bb451850fb855e43e606c85eca1ef15fc2d08218a1eb03c401450d180aa029c86850f387e2436a551cd25055529de2608aa294eb29d453b4d4985da19346a482c2a1e318747bb50ef896a31cc01480f3082543b62588e26a1d705240be4ad38c9e39b456984bf15c943a60408e8aa1cf0acc4f84f3b85da3cec1614c59833a140a53fc5ff143d29de53b84c514fd30ae6158307061a30c2615cc59061230aa872c2ef05da27c215fc2ed057e352432750e381aa17b2856c5f9215943860cd80aca1bf05ec093817ca1bb12dc1d850db8956126a86cc27f04fa27aa86bc5151f211a560d58694a1ab0bb47a650d381d605e2868c05306060aa2867c3f909393e762fd8aba9c9b0b8c1088e4d0a2a08442bd857f079e433c7ce8390a19f) (ReplayFast.packedGroup 6 0x2ccc0618b53043a2d5c0c1803100ce02940518b0709e22d8421581f3052e354c3b4868104921a8c5ae81150546106c83544f181862d4c599818300ce012c5b280af014a0044211910f08362da4340868b0d0a1d2438e91cb04962d745b68da50cba16e46b584e4885702bc5998b6501862d4c10e8b57036a009c0c1804b014a2c1c1b4842b083647045b3910f16d213c434086850d461cec8e58115098e2d7414b86432179353e58383b707720eec5b18b6116d2470478c421d8306091c6c64205847e08746a78204a3bf14f45b551b3830a2d4c8d98b32a3bb0984583802323ba17b4878861903e5477606380230836098402a854d03e60a5c08986ad19561c2c34391db16c215c43958b62a3b70f4c05691d9815e152a8ebc7030d46475c14b82a1022a2d3a8ebcc7b18de2d848eac53906b1474e21e8b68a3a319742ba919f09cd473e6c68b569bdf47140f043d986122d72074c0e9092e37bc16e8d0c86f72d940618b53015e02945af83991a3e1a0434586fb0e3a0dec1ec848109d213bc26f8b68a39b0d546bdcd7b00c1472e03382490d2d0fee029811d239604c45b2809101360ee41db83bb077a2d845b18b6916da3c6489783fb16b5472e5998091013a047414b8b6507720edc1de8b6116c62db41b58f1916be14e42aa8d1f16ae1a0469081e29cbb0c7472e51c980aa2c1c8878d5316aa00ac0d6803300520c745af51c786aa47162a08b6aa3672d6c05e80311aa61a04381805b16da0f541e78b6916c61cac211841d169e04945b3514b8062054a780c57516c53ae61838b5c9cab02e46a94e53817a17241ee4773809e1a743b9871300260dfa6fac0bd049e45126efc3b916c9369e29f867d0d9e1bd46d38dc9877a2d92619c29706090a262e0853f048230cc005828903bd30ce120804f1865346e29f85512365340e13381db03fd1546000800b1b910fee29c83d100ae15545ab82410b5a02b45b28b3300ba0fec5b1405d80d20edc02e43fb966615545ab8539160e15445ae8d03169e0fec14f8b5f2296346c6fa4d038a7235a414b914b1453348436ac68100c115461b28b070cba42ac2498dd08a97018459943fb8aaa152c2a88b4f160e0fec75e857514521b521fdc55516ae015c5b5912f16b609042a58551160e0e4c5b280bd0b9228a45ae818d07f528a632e85ed0926340a1fdc55516ae2c1c5ae8a2916a23af41fd8dde94532d742aa8b57160e04cc6ef83fb0b3615d45ac82d7057a28a26efc75916650fee2a5831b06760d946b48e5501b2124c1fd4d699d7237423accd69169d1d4e32184e48db3170c12280bd0db209ac29e83b90ea61d6478047538b86091405e86d904d614f43a98c478b1615b236cc2450db21c346ef405b96b609142e183b9017a2dac100805b0dbe09ac10d8307188e2d7202dc7090d12016c7294c47a28a2d5c13081ad0a7a1d5439f856d0b2e14943218c4706062d7c6968c42a38716fc5b242c7858e0b8c65f4f53877a02e42e18dbb00c1169633485a50ba52b4e32585f915a528b67a989d8943711a4097492985da28b2490ca1b05d22912218c2ef05da27b2215c431085617b2487c90f12420ba449451c1886a10ec67d5001a1ca40022a4c50d0a9146fe77a8200a37b11042f651bb8c3a111a5eec4b707550e561ca8bdd073a2d921cac3a1072a2d8a3bdc0b90ef631828dcc3131ca546de2ba85cc8d1f011c1a640b181621a3a01ec03d021545ee02085f10be645ea8dac045021545ee18d917a98c30e5463051b3849e017266fc3d30b991a4634883da913f166c44f448587c6337c24251b185da0bbc4f542c98592341a8d7c19519e546b6258819d216946ae0f882b0a3530f842298404a34f11b471151a586823c6a8d1cccb091546860f881fe968f15045a3519f89ca129425051638c26146c8b14c2788e6309a8cec6391f95466e0e48dca9dcb03bc08d845f02591c6625983471dca1c628ccc25701590b3e16d9197041a0b3a8cbc02902820b428cac515004a084470c8177195e0f3c0a08390a327084416d8861010b08e406080848a3314640e387189aef13646bb51918b062af28c7c4690261367e1e78d9ea30b46144d5518d870615e28c5c6350ba9462668e8112a30f17c42fa90c313a615a44ea5185865a266a8c1c3610891460624b84dea2ff02e405b8b1ca2fb160c4f04eb58c7618d475a80ac80bf35ec02f517b87520d328bcc0e3133545de0f981f6a2eb0ae44d84eb589a23ad28b9c58913f145c613181fea2df0d8c1ba516d84e207b40ff4dbf8c7636fa8b5d12f0b9936fe8b48dbe99473cbc6518e22a2d318ec31a91678342142a8b2c51b0af5373e2f982e31b9d37e617c8f9a908321046fc51638b5215620eac1d51dc545868788028a25f0f548974f2587123c928afc3d5079a37c28aec6130b52156a8adc3f1064d456616e82cea2af0fa430e811d089132ee2fe84bb197535163008d450c9945561f086011a7e13042288d44a2a7129425881448e030c541be8701065d330e63283e11985443628d910ca2a3034c06a849ca29f166c6f8514b849a078a8a4c5e905552ffe033806517fd45161e38f26a28712cc20c510f8062354a859ce7f0431410673f8cbe9f1f0c5c1df83549ed303640904f5785060b027a8c06700ca2dea36acb5d169e2d445ab86d516b1066605d81989a57)))) (q (q (q (ReplayFast.packedGroup 6 0x2d4405a8b5701b2009433c84c70d2a2d8a263c0250272131c2a78b610496035c5a88065011e062405a8b57009e036433c869d0e260c5c0278b0706fe120435785ed0ae61a4a357c659087e139a263c1390496035c5a88065011e062405a8b57009e009406c86790d3a1c4c26386b1018e2c1c5b486af16c6120c76082bd16b215cc2f6837f062e2d8422091ec8d5f2d4434ac04f0aea1a4e34a8b588cf32c1c33c8b69078a0f045b08b6323da15c48de46798a9e16666ef8b608a9f10f48f644c78272092c06b8b51031202d45ab804f00ca03640478b07013e0f0c5b48b6507720edc5b08b63087a374478c43c387762d9209cc24b16da035c5a88189016a2d5c0278065011e04e41e1869b013e1a5c68b873d1a76131c20d854f16c215141ad80130d25153e20d80d716a2062421e843316d22d9c3238e72898f035c5a88065011e062405a8b57009e0f0c34d873f098e2da42a785578a7e2daa2a7c647011e3bba263c0b516ae013c06b8b5100ca023c0c483c30d2e34ec34d8d17004a36f45b08545053207966d481e48787035c1e483c707862da45b08b6319623c6209ccb6d016a2d5c02780d7098e18643098dc90a722db45a8818900ca023c34d809f0e7e1ac42cc864716d2457c0c480c709ce12041768138898f0364583851b0bd902d608c80b486ab0f1c59991df0cf102d606c8023160e07cc05a8b61047b153c2ab85ec816b2c1c06c802303e6091c5b680d716a2023c1a780b51666092c11e818b16d20f345b18b650d66016a125d1fd16c908f6583824716662db41e3853900ca19e205acb33003e02b40578b0701b2008c0f9824716da0f1c29c80d716a201940478679003e02b40c08b531cc2359c02d408f80462c1c11e80b504962db426381f3011e2d3c06c8246811f08f41258b6d004602d426381f30b5616a43578b610132031c0478ee902222da420d842109ca2d9c27e920a811f08f401180b5098e07cc29c86af16c2027404786ad19561c2c3438355000e348e6a98b32898f0a5c1258b6d016a026404780c71a462d6c1218b5d05422d3c2638b329a4707d45aa8b33036a2d92125c6af16c20274047824b16c60c5c5998b6b0a7a4732359cb6103e607d429c8b5522962cca125c25116ba1abc05a823d0046092c0f991630609092e1258b590aee09145ad825116ba02d40478b07052e0a8415185ed169e036c5a881f516aa2ccc0188d228d5f02d458386af16c634745b682510d662d7268ec025004636742aa8571222d1ace11e801f0d5e2d8c1e580b5004a00640118b07049609145ac8b5b0aee3cc435981f30aae3de468e81288d672d943578b6304962d642bb80b5013a026404780c7160e0a5c15082a30bda2d3c1fc810f08961ab48f08393218d1abe05a8099011e031c357829722822d7415086b3169e471c5b6824b048a2d645ad8e6b16aa2ccc0188d3d9a7a043a8e3cb4f004a15548f683f523b9450605a8025160e09441248b6d16b215542b99117a1e247b2359cb3316ca026435780b505422d3c14b80c7021e32ac3438d2d06f208f400f86b323b62db2359c0190046163c1258c1516b2084490281d923e91abe1bc80b5047a008c0f98d9d1be1153608b8cad0e55091e2a69116816b2d5c1238b59049a2d748a082cd004a007c00c91c7049e2db40118b070ae602d45b486af07ea3de421f80dc8d5f19748e883f909cd02d65ab824716b2093c5b6857516c609345ae9141059a2d4415d824116b6471c599801f1e622d4c04e80c709063b0435786b30d0a1c4c1bf8007016945065ab824116b608f48e38b33049a2d7400f8f3116a62d941238b59049e2db404e808f004a2c1c2b982ff1a4a43c432e92070b522da406c91ed169e45045b051c796ae09345ae823d241a0c0c1278b6d079e2d8c1e98b61062e0f545b4824716b209345ae809d018e0aec1668b511d821abc69d91c6a41b093c2d78b6ca40f196c2b985eca3e3197c2f385788e7714fc12781df0d9e1c7437a91f0898f47dc08741b5806247f45b592071aa635c434080c30e7606d49058b4e836b2d4c1ec8263160e0a846af90bd16d2190c32d83bb030a13bc263841b1a3a06d42a681f2a417043409452098612030c5a9520787a60e5c5b05205a3fa354a901c3bd04a21a5a729ce5316d502d605a8d52a4032dac1cb8b54a3ff043409551fd81722cca68dc24f1a3547ee28d85750ab547e605b8060a3ef32ac3438060a3eb00c45aa51f388460d626eec6810d4637726d3c057015a1004130825716b22d5c6d38b5aa3e3093c1da83d10796165c5b48b6516c602e402e84c307b9017e29e805f06b147be2aa91ed87a60da20f0c54103c147a65b58129018647a48f5c1f516a947a6599825500aa0e5c05651e785420f622b6c0c30d850e5e1dc80311caa1a2c38e86890eaa02e41cb8b6d0b7e14f41ed85890ad90e5e1dc80311caa1a2c38e80b9079e2d8c2e28396a3cb2d3c8f1c2a11d7147862df8b6aa3830a6c5a74e739ce62d92887d1c316d53dc60618d70817b02f45b246a986162d4a007c18d009a0a7c00586971a6e1b2400781e48017002400586a89ad7170c7b84d4f969e0a845ae4d1d854213c687c812088570dac5b3421d966600c40618b5316ca02bc0518183043a2d5c21583b70772353c5b18b6103e63c6414b841b1aa6347408a442b815e) (ReplayFast.packedGroup 6 0x7c02d81f52402359a006cb33011a2d840278b4f08422d9c20d8b6500162da4125808f018e008c02f800d030606345a98b5d022204da16bc141060504de5b68b65011a2d8402791e900b504461ea865d1cf1035e1e6918080bf002c5b4809f16a20094034800116c6354c1e6849707221a2c26f83930e3a35ba006c04d0ebe1a746be82970e16001c0f985390eb9002e04f8b5101b602345b0804f169e008c583842300162d5c0888261001a0a5c0f9824716da035c05e8b5b03ea2d545b58b330062017a06bc09f16a2044400682970046002c5ab826103e62c1c06d82471c862d640338b6d009e2d3c0c780d6801b002c5ab811104c2013c5a7818f011a2d84211809f16a2036c04780c700462c1c1cf86ad0e16092c69b806700d200345ac8b6306b614e40f98577054617b2088c24b16ba02345b080c7009e2d3c09b839f0d5a1c2c698800b16ae063c211804d011e008c69b91cb001a2d641ad825b0a720a940f98b6d055a38ac30b864710e1002e088808d16c20b5c5b68545009e2d3c0c78423011e031c125800b1a6d0b5e0278b4f031e02345b08423011e031c1258d2f054b019c0348f0116b1027e04f8b57009e2d3c0c3808f04963634599409f8496027c5b68065009e2d3c0c380d7811e02341aa8b60813f01940278b4f030e023c02680d7054a027c65580c70046098c0f98297021d0a96046859881af2d940f880d7049614e40278b4f030e01940468b61009a023c1dc83550d3a2db438591f31abe2da2089c0c7011e1d7a06bcb5d011a2d846ef804f04962d3c0c38065009a023c063809f195604dc08740918bd60372046c04f169e01340488b0701ae02345ab811316a2061c047806504961a6c39f8b6b0aaa2db429c91c30b25044e06d823c8223013c14e8b4e811b013c5a7829d01190246046804f169e2d941db8b630226024206bcb6501ae013c5a7808f003e044404d8183031a2d4c5ae8f31054a2d6a15ec03323fa1dec1ed8b6307263af2152cb3323fa2dac03085c90d121a2c36f871d04d616341ed4111804a035c1b4804f166647f420d8b4f018e47dc0884299859a2d6206bc08d052e013c5a78023015607cc048c29d16ad02360278b4f009a023c063808d076a0f441e583d316d22d8c5b28b6d031e01a48fe869d1a6e1c7420f8b6706d62d7c5b585bf18c102360468cab0d0e2ccc0488b5701ae0a265ad8209817a0182089cb07077a34745b640d7960e035c6e4820916c90246599808d19561a1c3558d17011e057c0898b5b0122035a089c08f0226354a0afcdf3022700140ee408d809e2d3c0128b0702be2d7414c808d0136063c0c1818716d22d4c5a880db05122d5c0898369054a374473080b5816a2db2089c04f169e031c20d8112854b035c5ad808f004a2c1c1b485391ba2078c5b686cf0b861c7437a83dd0b2e13a43a94289811a09841444299809e2d3c063810e82bf013c5a780c7031a043a06bc04f169e013404780c7004a057c12a825704a62d5c5ae8b59031a019c06b824b0d2d057e0278b4f011e031c00f80ad015e030c5998b530306043c3af8cab0002057a144c01f015a013c5a780c7004a2c1c0c78183030e2da45a98b511bc22ccc11e8369083646240304209876e2db468e8b62826f013c8e040d79a621b2408b8d971d75013e027813716da098c5ab826516ba097c5ac8db1009e04dc5b6826316ae035c5a8826516ba097c5ac82bd0356023c34a4137809e04dc5ad825704a609545ae8b5916ae082436382890a720a6475d428984121b1c027813716b609545ab825716ba094c5ac828916c20a643b14289809e04dc5ad825516ae035c5a8825716ba094c5ac82bd05ae163c055802506d232c46fe8b6916d6191c29f8a468413035c5a8804f026e2d6c12b8b5d04a62d6415e825516ae06ac0478692826f013c09b8b570313098475c41379b9204dc05e828916d504de02780ab0146035c5a8808f003e02340c5818916d22d74650826116da2ccc5ab80b5228a2d8205acda716d5013e05a8b57098e013c5a9856d1a062d6a027c13716da372406b8b51030202d45ab813716da155c05a8b57009e035c5a88065011e007c26380ad015e1a6c39f813716da443c2c94139a28a2cca09bc01f098e02b4057813916ba02d45ab804f01ae2d4403280d9011e009458383c109062d8c1df82a50cf217b42b9830516b20a5c08f81ab1a1e1b1c36486c50e1e1a5c104813706fd0a9609c82a516b90efe58380d902722d742418b630a7237441df8b60890715c415285ec877f007c26380ad015e02d45ab808f077e19dc59943c1803e131c05680af02722d7405a8b57009e035c5a8806501b2023c0128b070c86196c32e85ed16d2062c2b88b630782120c04f869d0e7a1c4c264841b06ff146c1bf91ed062e2d82152c65b054a0c12263c24b076a02d45ab80d716a2023c263818b16d20f541e88b6d16c23c9c59944c781ae2d4405a8b57076a0194047804f0d2e1a142a54139816a2d5c02780d716a2019404781890272092c26383b507a60f541e7869d16c22da45b1871309061d9a263c1390496035c5a88189016a2d5c03280d9011e2c1c26385391ba22d843578b590a9e15d45b48b63078a120c3b946af811e06ac15e867d0d2b1b1c349c6c50411153e2b985750b5217b430c919f0d5d131e09c824b01ae)) (q (ReplayFast.packedGroup 6 0x1405180b50a7246fa05ac3c50e060d6202ec01108360014051800b160e10dc21f8dd719f639840f983b923a90046005812100ba2d6c00891e316ad00460088b61238a01745ad8241166600445b0800b02420fec00280af0ced01760088b61001604841fd8297000a02bc599805d16ba0a845ab80610d0234846f7405da4120012008c011024a2d4c1ec800b00222ccc09083fb000a0dac09280c506f62d8c5b580e916be02bc68f86811a420a5c1508b571a1e346c5ac857516d90046002801100a339840984011800a00440288b5a802300445b68b3316ce002c09083fb000a02bc0528267018a0684030868b0e3a394c2758b6909ca197475c401196ce01745ad8245002101760028051818604c2008cb33001604841fd8005015e029458382670b8603140d08f5300c213ac3408b690e1a139432186170b2e14e483540059666017409c8b6116ca02f400283d107a62da45b68185031e2d4c5a7812516ce13ac7a9400582722d840288b57017a00145a7818d16ba015c2008b5903021a0469087b6800b02d45b2801102722d8402e805116ae0904599800b02420a5c0c086811a4207740f180050a723c646cc8b6302262d7a0c0cb330412017205ac18116ba02f409c8b6100ae06245a7818f16d2328405a418996ca004409c8b6100ba2ccc219843d16ce2da4275804f0e36394a0c0c0bd02722d840c68191030102f60c58b59002204e45b0805700ba01445ab8241166602f402581890d2e01a45b183cb015a097c5b681ab0a7215420d5c05116ae155c091418b802201740288b5704822ccc05e804b00ce1a5c0c4cb33009e01720a9c18316a500465b283c316d201740288b57048202f4599815300222d7409c8b6100ae0ef46508b6c82a704e45b0800b07f6048421e83c316d104e65b2805d00a22d5c1208b33017a0ee48e2867680a301440c4805c80a32d9402a805d04ce2ccc5b580ad02a604e45b086d916da01441ea83cf03e62da45b18297036a4794211854d0e56000c0c5415396d6054c1b18b6082a714e4599805d017a1b645b683cf16c635ec69a405d96b601745b54113872a0c5472a86810df60df2063c4eb1b76395202ecb3300ba14e4063805d0a7e15045b68b6104b235fa02ec05d00a604a4096847b034611a467780a880bb054c5b68b3302262d5c02e8d7516b2092c514867c8227044c6b8836316c206ac8f5418b8e161a2c72a41139666062c063cb57018e07d45aa81ab16c2044c5b241ab96660e5c5b2418b82a62db402e8d7516b2092c33e8d210d02152a02ec24f16660ed4125867716c20f441e58b6516d22d8c2df805d0e76062c0c881ab16a22d745ac82cd1cd6069c5aa4153966609645b280ad23fa0ed41e983cf07aa2d845b18b691a6a01a43848d3b1a2e054c0188b5503ea2d5c2d781e083cb06b472e41e1966639dc0f08c3316b906068e98b4e81d32d4c0c2818116d22d441e680e9230101461338b6d079e2d8c1ea8b6900d201448fe83b5035a06cc5aa8b59047e46cc34d86d7040d04e65ad85c9017a04e40d681b316aa1b6c5ac413987962d8c1e88b6907a62db405e800b03e606d409c8b32836b063c0c88d4e8273012c0348245076a35ac6be839900560c646534113811e2da41dd91fd03ea2d5401880c707a60f2c5b68b6316d616fc6a9877b0d162d7c38e83dd09d610aa047c3d1018e044c5b383d100aa012c5ad813906d210f45a782090d0a06d404780ac836b47f4130825b04c62d745ac8b6d031a019c901413986322d7c019832116c61dec09bc5c916d5044e1e8836b085a2d7c78c803316c62dac0638b5b0b921dea063cd71013f07d45aa803101862d4c5b280af0016027c63781b516b2354c5b6821d0d1647845a7871d0d9a375c5b4409f81862d4c04f91e7169d027e05781f516aa018434086a301862d4c14b821d019a2d645a8830903662d741398e3c811f2d6c22780a3237e0c1c5ae82a1025902360578d5280bf002c20d8421169e0a84090404f817a0136342806080232d3c0c68758801b311c135400b811a2d846ef804d16da0a941258011009e2d3c04780c70016017c5a9400b811a2d840068b57003e01345b6800b16d244bc5ad8b33238a1fa202fc1831a5d01360468b61001a2d5c125808f02710046125808d16c2013c5a7842116ce106c0068b5700162da40478011030606345a98b5d02222ccc8a28b6c8023013c5a7800d16ae0a740278b4f0836023c063801116da0a943af4011802200345ab808d16c2013c5a7804d011e151402f86971a761b240f2405f811a2d840068b570a8a163c0058b69013e2d4400f806700d2048c5ac8b63079a125c05690ab0aee3e7a008c00d16ae002c5b4809f16a202345b080ab0022019c0348b5916c6097c24b8b6d09ce15dc2a28f9f024500460278113169d0036006825516b609845ae86a9001a096c5ac8067011e09545ad80bd009e2d3c026826116ba063434e87130156002c5b4809f16a202345b08011083610845b384fd01ae137c5b184811e590046006825516b602f40278b4f04c22d740c6825b16b2019c04780c71a5d00360058b69013e2d4406d804f169e023c063801f00462c1c125800d00222db412382a507aa07cc05682971a6e06345ae865d23ba0b5c8554011801a2d94125808d16c2013c5a78b3300222d4c599808d16c2) (ReplayFast.packedGroup 6 0x3562284c5f91f3913f62578d80870312a41c044eb8cd2414226dc4ab1fbd13262bc857f07a63c7a263cfa92115120e0218ce2887f09546b3443d854e373221cc5e9055d10de3388ffa8867376c78a442d82022e6a215c0df1e81108617682a48817143428886fc87f70c240d643dd86ee36641ba43db8cda32421ecc3df1ebe02621e4c2e30f9d0f161f58e88878703fc1a1841481cf3da4073841287830ccc20843bf9d26189a1ddc617204e0be47c643b7839a3e4a1dac0e308110e7e071815687333d0c1cbc2b3057228821cacf35212d0dfe61e80fd05210df605684db0b5e0df431b91f086fb127c24d8dd30bd217ac7d186651c8616021bdd113071a02b21b3c5a91be10d6e2f7860f22b617b21acc57f0af20d5e12f85b686ab45ac2ea43538966104218ac27f05150c4e13081f2860b136416bc3f117250af648a894311422502152c4511c050a8602885eb1d010046008855a853f0bb469f429d9b2215fa14cc3eb0712210420b42958c2613542d9865e823f46ec751811f1ccd0a26678878504b71bb43998cf8849f362c331419983321b04350424b808600fc0be42438346090605182fe847f0fd41f98029043b07a467b420981aa3eba102c4ad0202104c1f683ef21360a4a0f2c35d0c3a0fa42f983431dca33dc67d802883c711a434c41e18b3a1854334866083bf3e1484641dda1ca28920dac58d0b1225120d6c4bf1cfa121a0d5c57f04720f3c76341a994ee2bb20d3c0270432097c77c41a5871236d20c8c6690b3a0e248f8418f8a7a10920c6c52300a1062e16684948313084416d8238830b454c6c9418388d20dca0c0c67118fd057e89a900d0a2e3a6c82341538b36033a09cc5a11b5504de2cd85cd0c6e0eca089c0fd052504460f88cf681d3010c09640c79a0e1b0a05ec1a10a1102d61e680ac813f12ec55f409d953e1304562409b958e2a8456c40998bd20ab2047c05503c9023616f80f10529017e2fa913280bb0cec8a1405b8bce102a02cc2110afd01461c4857e809f18dc1d5404b9b0e34b4015c0d32039004e53b86488023179c155400d839a3b8a005c637221100162db83cf0afd000e1c18df0800300445a7920b000200140618b5b04862d7411f8b59048a2db41208b57013a02640088b4f00062d84027868123ae106c02f842316ce04445b440038002090c5ae823f16b209145b6824116ae027404c8005015e0294599800b160e155463d82a320d6106c8e491d70d010006000809b00222d3c00280af16662d948e78ddf16c22ccc1dd83bd16d22db42aa808e800300445a7800302a6000c02786810e061b440088b4f031e2da40c38b51002601445ab8001011a2d6c005800d054600ac5b0804b16aa081c5ac81b31cde38f4163823a809700147308011169e0284599800b160e07945af83130f1e0d4c5b3841b00b604445b6402b800a39840088b4f031e2da40c38b5116662c1c0478de1047900360028e610006013c34487550dbe1a043688011169e061c5a8801300a22d5c000808d16b602bc0518e4316b200ac5aa8ef50a722dac2e4800c805706a41024003802601445ab8001011a2d6c0088b4f000a02bc599804b1a4e00ac001803300621d7c5af8b55052e02d2000c011169e001405780a31666019c0328093000200245ac8b511aa60b3434086a31b36043a028c011169e01445aa81a700b21a04690829d03b901660288b55166600c402e4051813e2d6c0098011169e00140518b3300b201440c3818f03062d445b48b531cc2013c340868b1a421c7405e8b611bea2db46af865d052e0c0c6878298817b00140088b4f03062d4c730818f16d2061c5a880a501422ccc0058b071bc202f45af8137057902f60238319005206940d881df087614e46cc405180a2001202cc011169e00140578b3300ce01940498b5916a23bb402c409f80222d3c00280af1666030c5a981831b1902360088b4f000a030c5a9818300a302bc599804b1a11004e0088b4f000a02bc5998b5d031a004c2b08b56802700445a78b33000a004c5ad80c316a62d7405781f516aa00c43b48d5300123772009c005015e2ccc0258011169e2d740c6808d0d2e1b243a4868100262d5c14f815e8027004c0088b4f16ba0634599804b000a02bc04687490d0201445af809f005600c45aa80b5835a001405180a11666002c0f985390052440418c8b630ed62d8204fc011169e2d740c68b3300960014057808d1a4d0146599803300a102365ae8011169e00040048ddd00a300140578d2280272d74009805116ad0176046800480a301440048001052e00445a7818d000a02bc69e8b3280a300445a7818d16660a5c02886a716b501460028b3303e2027a009c01103b60aa2008c011016a2d5a008c0050026030c008805d00a21c0c5b2801108360ee48e28358816b004c59981f516aa00c40028b330026027c29c8b650186004420d8e5f00bb04c42198b6080a31a04027d1d90009004e008801316c210f45b4843316ce2ccc5ad804f0e362d941dd84eb1ca5004e5ad805116ae0904008841b00ba1a043818d21238a077c009835680bb0a24599405196b6004400280af01460284599800b160e047402e8b61086610e4220843d16ce33ec5b481f31b3a0d9c5b6802916d60f2401585c1018e014202ec005015e2ccc36a87030022047420d805d16d2))) (q (q (ReplayFast.packedGroup 6 0x38ac1a686d900460fd48788ee119ee047c0f1834f07a2076c25c8f130d8a38946e28dfb075e0de436f8549137e272422b84848a9315242c189da8dbf26942c189a883cb00d416f82e30c4218fc46087910dbe115c45e8f1b056e08ac0f285988dbf0b8c16f8f490d9e012417182df117e00d446081ad0c7e047436f88bd19a61c9439087770e8613d425c86bb233a31f44638f9911891b7e3c886d58b32079478d46cf83261a6608e8a1a835b1c740d64651a0963db4896424385da1942111c9bd08ae26820d6c459006a012416f82e30572088c15b80df12de25a44b688b90fba115c0ca83e3026a06b44bc84690c2a00d402482e305b618e48c782430cc2198c0d1912f01461b7a282c4b90d75116631f80df1735088e31f80df17360b7c16d82e3056e1c741114261897e19420decb9b1f5500d602482e305be00d423181bd0a0a098415b845889a70f3c1c8445981be116417486390c7e113c15989c5119226ac38786d684c306f428286390c7e0b6c01a844f04c2134c231804905c60b7c34c82b313ca271446481350f021bc437986bd0f161c4c36a8b108d330adc0de4505837a0b6c23182df0d9d09264c4824911ad06f616f826105b60b8c024803508c606f431c84d3072a0bb428284b90d320ae44698a0f026a1cac34a469992da22e432889768a0b0bb431c863f089e134c180850503261a6406f84590e5e08ac0718faa8e5f25b445c8977026a051c5f3469985da1a644b688b912ee04d467985f90d6a31d466386eb0c960b04162858f0bba080c24583790af91a66263822b026a1a6467944d38c2a134c12746cd8e721cdc37987890d991cae37886f30e6e1e2c7dd84868e3b037c895471b826a2a0c07189c48a2f145c298426185b600d422782608e27271467988c88e1f12e4280470d85da04d467986b518ea1bac366470b841615f2384c025003a042a37ec017003e2202130c63f04c11bee31f863922cd09861d38cf704c2370c18146f58b5a37c228bc51703ae14da374d00b1f9d1b5e09a83e30fea3d5a328c135051100d616d863f08ca370c01a865100aa029c18182b08ca318e431f84650a02142c26880351c6a10fe08e86d8846b10fc11a424981c628c2111c965119a038c4f3403588ca18e402482e305be0b6c32884c7006a088c09a8f4a84573fd445c42238d9e06f64b282b913e100d631c846505b61ba402482e3028e303c01a822b0dad00d6232863905b61ba402482e3028e303c01a8bfb04461b5a01ac46505b6012417181470c721ba46078035170e08bc36b403588ca18e416d86e900920b8c0a38c0f0492080c5f582df0ca2086c0358035046a09d41cc858303791ba672c8d948dbf0b6c171814705fe301c1838c0e8db706fc0e580288db318746898e2a8daf0c1c60346d583264452368c2ed0d9b442c88346c385d23d5a359c6b31852170461c46b38b9216fc61746af8b062662024c2db0092055c353c11d0d851a761c48ee68d2f27240ca88c28c9f0ae44ca415787e218fc31e86390d4d0126234863905be1a7402483b702ad012634b869d07e20b8c16f82db0c7e18f431c80490c9e1abc36686d10d6625bc8d889eb07122e4c74090d9229e12e409986d7220d1ace16d82df05c61a5c35786cd0c7218f431f869d0092193c75b86d50fba1aca36ac3f10daa23341c48b931d020bb48a784b902661a5436bd0530de61e2c2a746d58daa414c7d546d585721b5482989f08dab038c1f8869b02663a02368c4cb086d1b36357864f05c618fc16d86390c7a0b7c34e869700920fc474086cd20a61b3e15982b713111b3630181330c720bd43c086f30f163f82357c2e30c7e0b6c31c863d05be1a7434b80490d52414c1ca46a987e2136478886151bc6111a327c63905be1a740abc6510d8d01260ab85830c9e01244fa82b3132901261c483f1093612846ec84b902661aa44b889ff11a227b40248a128d532c443c286ed0f020acc4c1464f8c9e0fc43538a668c9f0c1483c89d882af193c3548157060a288a354c3f114e21a9e26c8d770d5e1a9a0abc3f1060a2c2c7408a9915d623d452589e30266065407187e31c3a055a327c3f10c9e12e44478de3088e183c1cc464f8c9e1e1437686a9071227dc15989988d530fc425081330d52261c15989ee8d531a54354464f962227dc4f782ed0c9a193c1c485ff0b1e37c450e46979b5e1a741f882df05b618fc31e86390c5e116c78d83330d2e1b1c30e85991fe233ec78246c98aee17b2363ce371fa51b16157911905591a5e22f8b9b0d2e03fc00ac01516851b0e30e8d151c551b0663781f304c60bc2359cd730d6318e42ea46af8ae2126a356c6e905151a7686b869c8d531e044ba46a787e23efa351cf5513a91a8631c862a886310c4490469d8c720b7c2c48585233a275415c862b15e91a6e7a086999c3a1a52024c69501c601243784697a17e132c7db469585da350a349c52301fd1a2e7b189828d0f050c250468587ca1314212467d85ea3372304d0ad0c12289233cca7715b503fe07780ff0051078e30c81e28cef18047fb45498bf615221e1c475078519963348e1e8cb712cc61345b38a3645722ccc45f22ad165e23d91688b27015439745818c86428a284c6210a110a5633582948ac3129c705455780c63d422a8c2dd20c1153e6788a7e8a9b0ef4685454b8032) (ReplayFast.packedGroup 6 0x4d473246ff8b1229ba197c6a50dfe0cba387cc73082d1b7e82b91608dab051c06e45b58cd616d2367c5ed0d8b0fe41fb80288d43064c8ff469f987630d42a28c2081ab0354786469b8a2a1bd41ac46958cd6140229acf0d236a14d2349c059079e3862345ca7b15d22af42288a968cc72b7c55884c115ed15260f481f68a5f148c107857a8a3f31bc2bd451785b6084411b44cd82820fe406e445993a213144d843f5a01e2b8a1d2c5210d250e8e0758174873f0fc4223439d92aa160c4af40cd871a1294266849e8193032434f80cc873705d47658d0c85d7019c0318ba4853319c4257825b8baa0ebc0608222847f19a45eb42358a2e402c74d4223875e356c1d541e183c229942c6895483c3162c2c48930807b18e47e582e311e60b8c01e82e303c20edc46c41e185c646740f041e58c7e18e423d8ca283c316144794115879e3b12057c20f0a46446a02ec617099e3c3a024c33b053100f62c188ec806b11d402e401588ea228a006c6a105c600f4006919d11e6160c2c288ed11b200d419e8014806b1a84006803d05c646744798583039a23b200ac5830a6e23b2006c035007a0124350800d05be0b6c31f8639015e28f456481352062187400a8a89208a038c08a86ef0de21c8c35e8737080e38c46ff832b073a01ac1bc83b114bd045609a8d430d2a0b9c1848aed0cc633cc25c905b0d6902be02486a1007a02bc08a90d7159d045601e80490d4202bc31c8fcb0b062b5a057c0af026a1a8401e82df05b60454515858921ae1a2a08ac6a1007a0b6c31c8fcb076e29242c18a42815f18fc16d8049007a00343508195015e038c1cf86b90e461ad466386eb0566045417381e1074e07720f0c6390c7e0b6c024803d001a1a840ca80af01c60e7c35c87230d6a331c37586e50566045417386150cc2198c25c83d5209621ec51c8a0f062a381c15881bb040607b434c80ad017e08d208acd4314720f8c6ff840706f20cac1cd83ab145502be0ca803d00921a8400682df05b607845418a31026a3eac0578d430de21af438e91ae815f0b6c1718049007a1a840a3811d0c3a0a5c5188859083618e4173830705d643f41588a9b03da198433183d5015a02bc1398be517be2ce405f811516fa32ac60941e1807a1a84006863f03c246946d782b322e628620f0c63f05be00d400a400d8d42003401e82df0c72012401a82e305b6262446489cf032a271409a81e50c7e088c4f089c503c2096c37b8785061e099c2e9858f0b3a2b4c4f241e185ce0bb40f089e48447262446489c5026a273c0ca82230e8613dc1eb899b1b5e26ac1f18eb30b0601ac71089d68447262446489c5026a273c0ca86b70e661c4c82580df173626aa0f2c2df006a12e431c803d009227144e784bf13ca185432f859d05be00f44f0858321ae275a0dec58313ad003601e803500920b7c31c86190d4200344e789c5037a12e425f89e50b52197a0dec2df007a1a8416d800d13120794024803505c606f4111823e858345f44eb4223938a04d44e781950c72088c4d5904b0dae1ce439989770df21d0c1b2830f09ee37ac13385c71e26174c4f0423f837a26244e28135139e065411189ab0dae46ac4bb42238ffa18fc5cd822301be25dc3898e1d0d8506f64c486190c720b9c17689e50b521982085c6ef0de21c8c35e873719a60e7c276904a8077332c714400d807a1a8416d800d21ce0b6c350803d001a20c4111803a801b00ec01e80490d42003443d82231f8900360f28035007a1a840de803b047e09fc16f8135235e1a6c15986b50dd60b04173810b072a003467f8a190493160c1cc410b87d200d417182df0c7e18f428f810b035908fe3e582b30446285201dc0350d4200ec0889030807708fc16f8049007a079435081bd007604447e2403b84fe04d48d786b90d6a1b943918cc70dd60c5416082e7007646ac7d5403b87c6412c6ff8407097a0e6c295803b0e0108fe16d803d0d420acc08889f0837b00d401e82e300921a840f282df05b618fc06f80e3047e065422c82490e3609fc01e86a105be18fc31c81bd023a00340f882a9151e0b9c16086ed0dee160c1878a9704ce37da11fcb9b1511079608881e4844718fc31e83e90a3e06b20f2c2df05c600f40f2902911910796171803d0d423f1a01ec2b90079005622d80150da906b61f48b9b08be166407f8319082100f601a82df05c600f4085c017003e014c6498129025e117c085403d83ca00d402482df035a0b6c31f8639007a26044bf82b7032a259430e811d08d21b544be845719a61c9c39086bf0e860574434912d09f2262c25c83a30cc6137417e86bb12f602b47f6823e807b079401a804905be18840d6863f056e00f44b7896d032a33cc35c872303c63eac6d791a512ce16244b841e388ae334a01ec1e5006a012416f81ad0c7e1b5489586cf007a1adc3908cf302ba26f44d0806b1ed60cac1d283b3132100f616f82e30c7a18fc36a811d0dee00f47c091b51c5643c4173852f061e099c100403d8e9e18f431f82df05c61b540f28035009206b416d863903c6088c01e8fcb0dbd088e3b78743023a26f411189bf225a3f6425c89c118fa1aea01ec3e303ca04d401a82df05c606b431f8cf30d721ad43918cc719a6101c6ff848708ae0e6c1bc84b913260ec435d83f50079078e36a811d0c3a11a43848045236a)) (q (ReplayFast.packedGroup 6 0x10e419883870dbe013c558826719c20eec57b48d98c2e07241dd45c58572230a2ddc0dd0b7644dc2a585690cc5152e65481cf226e0b642fa861b03e20abc2a582770a3a37342af45bb8ad2161c2e285bb1172186c0f88f9b21320abc17c90a10222046476a81fd0db624f235dc1130d75233615c89828d77230408c80288b5b0ae44ea40dd8b5a037435d88d90a361a9c46648d991b217d408988bd11821b7c46648d98ad2188c31288b911b20ae434b898313b226cc17684c1192d23660f8904c91a30f4405648cd8ad22bcc55788bf8b8a16ec76a46bb8ad216cc356c2b913a644dc331c58712a101262598048844f0f8407186ad080903762d688eb1482188c31282b9032a275408988c101ba2bdc1768261192e2b3425c86630d8a1aea06ec8c1022622f42fa88eb1482185c45f85eb0a4210e41bf80ed02320a4c89582ad025a04a406e822708ea068c0a380a520d60dc46c48769172523060f481c103f922fe2f687cb0dbe1b3c5468ab1159a194609a86508227073c08948bd8bea186c28d81f1213243ec3f481fc8b5b2b7c45e856915ba031e0f8861b0a36156c2d585ad055e031c15548bd95be15a42d98adc91730ae44e948418412401a1f9c3f3108108162388204899712b470a439f89960e7a455c671095e142a452c38f0af122660a6878082fb12dc0be48958b5616b405648818b563b241e58df090f720c4149486d9d62122a432d167015921661088fd690a709b413980ac8ea7028c0d144b5896a206420983ef21d516d617e85b482430484096419f8962067a00bc0170ea51c3e00b870e9097005c790471d802e1c72367c0170d9d1b1600b86c48dbf005c36f43a5802e0e920d6c0170359120e00b84828db7005c36d40ff802e03fa11ac0170469079600b81e48993005c26446e9802e1ba21bdc01706f50dfe00b837e86ab005c1aa4845802e3fba14ec0170539081600b8204816b005c05a4209802e082228ec0170a39210600b8efe823f005c08f4139802e04e2418c0171cb91fe600b87f89043005c6ab45a5802e169240ec0172331205e00b8eb4859f005c1674811802e465a406c0171b7d202600b8c3c82bf005c0af4551802e15423fec01721c103ce00b80f28feb005c88047ef802e43ba3f4c01721351f8e00b8e9a8fbb005c6b34401802e10023ebc0171e611f4e00b8dfa815b005c0564029802e00a23e5c01718e51d7e2fa875e8f8b148483147c385f20e9a3ddc4391c311ede1f0845320b9067e00b866b033d1ece2868e8e8323005c334859d03223e942ce8389034a3b6c38b85e704ba19920c8c017015602940c847af9ba6127a3d0c0df0525194625d86508f3b0de48a747018cd209d45eb417d85c60204867817d06f240b225ec4bd0e0116ce0f885b28f2b16746e24791804641b21a5c5e9064e1cac6dc43398b5e3faa165c0170a2a0e242bf821705961b141a58db68597005c1c485150afe085c740878f197a0b2c1a58339232d1e3e00b8e8102822e4c1c482cd053a15f465080731dcd1dee8828773818209ea3b5c3d51b1d1da61c480510afa146c6d246fd85ba3b4a37bc0170d8a212c014450785ba38ea21cc0171b210df6076827686a7068428342fb899e396a13bc017216d099e25486408393005c0e0909b0a421b3a0c8c38d06f9061617d85b10cc103e603a851681530cdc1a940a7802e040c87a40a1802e00841378277015a0e0c8744057894a389a02ac4a71c91014e0e88e1280430b8c040823a803f0bbc1524017803e0adc15c80a90fba005c3ca8dcb233607443dd858b102d005e054801f056e0ae43ee81851012029c050805700aa014c0108017029603e44108c63089e11ec23487cb192620340ca812907c2037c20287210e8644b46d684b9102207f40ff837103a207241a6819104f5061623a8101207d03e600f82b701522024631814b0152007c15b805308f611a43e58c93101a065409480df19c102a602a8053055210e417380f918c611d423d87cb01521da467790d11a5a32a406f81850f421e7462e87b2830b06543b5913703a2099c0c2858b0fad0616152818484cf22641528852830b1f0c2c58852803f3b5c02a80530dee229400f87fd0566207421c80f9015211ec37e8cfd0b0a211207cc05700a611a4890401f9dae015c00f913b10d9007e76b86f7114a007c227847508f621643e583e1030a03e486e85870fa5061602a826704d207dc0e487d2803f3b5c37b88a500aa014c81f812f01be04040c9885907c2007c0c28e1b061e1f4c13381c903ed1bde76b87730dee21b23b9c46918c51bde20d87731dae015489c86f703f903e676b801f01be03e42028edf0e4e1be4187477380ae02a423d83748def1f4c0e8858b1129061602b86f70e42451c203401f8bea015402982e70552207417782e9115620c469682d91e2e037c07c81331c8e1ebc3f7886d003e1f2c6688f40803f007c0c246fd80a604bc0ce86fc8ed744dc0e887c50b1621923b4c6171da11d9e76d85eb1725102e287840a8ec7114c632475f85b206023acc4ad234d1d4e362874f842e0b52239c5790afe097c8594341868211cc662863717651d263088e948e7f29dc39ec2b908b340ec22c89bc876b0ed407186ac8e77018c0348b828e5f0194699472b89260f34193471d8d9e391a38dc58315fd1bfe2c186fe8e27) (ReplayFast.packedGroup 6 0x10b452b418f87c213042fd8d2d05b2037c3db8e090f0e1c7c33b8729031d03260b683d9213e032415c8a4515222ad44ec9137022633bc46088ef087a1944568443d92ae16342168a66819305b413083d9057217ec0648929134a29e467784c10e22236a064c2610bf605b40648cef130626cc210c2ed051313041f08d4518ba1fdc64b40c984c217ec0b68297084210f47dc84a307c623541768ed904860a243c288df0e42351462e8c650072032246aca3311aa08143a0912c894728dc47182ed0e2110f689b811304c217ec0b6843d05da230436284a318ba455415287f781be04346aa44a385da237c49e8195192e12e45c9858d14ad10f6089913702da248c2c688c1085a289a210c98313661a5c210442d8d8a2e4c254838920ce088a1ecc43d019a45b44b7426187b205b43118261147e335445c43d982da188c1308a3f15e617e456e862115163cdc15c89d3195234b416c81cf0382037c82f8acb0d8a33bc1ec88e912d22aba1ecc61d0bea33bc1bf83a711d23734173819520fa38ba130c16d0c462bcc2fc8add05da098431288b919de04044748291032a18fc64b842d203509860b6862315e62b7417685f90c422a2c79b82b913a633bc474819504c2325c1528acb09723ccc557416d8ace188c1ec843d02da2aec57384a3152a33544ae44a388aa159c31183e10572277c6548d2d05b2044c67788c101da41743f480df11e21ae43a28f41032a44b40998dad09722b541c786c5094505b631286230ace05b43fb493586760dda3fbc2b9129505b61ec8623087a05b467787f708ea03ec74481310bd6066c1ba88c59e3213223fbc5670c4622cc15c87f7134d05b61ec8623087a159c0b68cd51166130415c88c5225a162c3a58859120d22ce15c89b482db159c311816d0fee162c15c89352262269a3fbc4c112e21c7c3908c750fed05b62b38623057205b221ec61d023a1214234912b19ee0e9c0f4837506ee0d74022834d04121e3c83442af887a0aba1ecc3d91165257615c89de9167159c31182b913be44dc2c5895c87b3189415c85f9019a45b44b785670c4622cc67789cb130a26d414f84c10f0a1e1c390872d12e2269c744830307b125c62948c649167159c31188b31297272c89b858b129522ce2fc85670c4622cc1538985136a231417684c10e23065464b42a788ea040415383330e2122ce2b3862302da25c446291370b1622ca4b8c4c10bf2159c0ca912d192e1d0c29482ed0e421d8c517416d936a44dc2c5893e828720640b684a722a2050a4b7c303074d25a60ca8ce092cf11d41ba495987ea2b0a4a8c7170af924861f584a70d0e034c250491591de255c0368a6691eb029427148cd8b361732213cbb705210f9e89f8784821f19dc8d483e118ca0f9c2128427021e32b48dc48aba13a2a12432ca751db91f7617e80ac8e7f0bdc056442986ca146c7cb4419821210a219bc4b30692104c208833701fd0d2625983ed0f9603fc1a484188d7712a4773849b00e61b12053c0a71c9d1ab6338843706aa22aa342d0870159188e06685bb8c3607c444f448588b60fa42cc8cd71dca0f0c712836106ba00a43a987dd03d207fa21ec1e900520ccc21e8372819b03342b3856b090a0ae486191370abf162c4ac455b9e320dc2242c61b03e2426489381fd0fd21b6c066856b057203762c58908819b0374066836388c238940d0843f08c202b412bc36106e9081626285fd18ea1ca476e853d0d090336310825706c6037423d80cd0c2e0ae43519187054e0c7410242a79182044c35d855b0051099689381fd106200a4102cdcd06e50336132836311d603745588af7019a2b34262824314820ae44ea820505b234b44608a8d0f6e0dfc06f84530f0e121476e83790b1e14842bc40cd86c6037431084a5019a1a8c16c913111820dfc4a9858d14c60e3c19883aa819b0d8c06e825708f6157c2f382b913aa44dc4a985bb03da0a9c096812f0342375406680ac8b7718840ff81fd1cd601442c68a688abf0d8c06e82570c4211ec15c86a3230e044c46086cf0a4210e435d855b81da04b2214c0f500510d8e12b85690d59095e12b80dd0b6a19ac1328362881f11ec335886486c711ec30d81f12132449c8d081fd0db632343f4813106ee142c2078f0c855f13141f282ab055e0b9c0868d44869f0ccc07f425781ba095c84c81f10c36449c8d081fd0db6004413d80bda15602f2008c61b0021095e13280dd213207c430d847b234207f41a791270fd21b6c7868131191a004612b825900210d3e2f983eb1d2e03bc241426584ca0d3c67785ac869f15a467788b884cb037413285b5033f11ec0cf426581ba06740f8861b213211ec09881fd01ee03ac28e80290556157c2ad81af04ca10a41b18db3015a140c09f90aa81bb0d3c06e84db99de424a1a7c34f19de03721a7c5ad01ba33bc1a744298d9646821a7c34f0ad2037445c85b3234207c446690a102221b2c1549149021a3a2415c82ed136645544d2434f8ad2037431086250c4622e430d81f11f3642646fc8cf7055e0b9c17b8673214246840fe810d02321b6c13d80a50a3613942af855b09b60d3c2c7873f0c961e1c39684290a970ae44d940dd81ba16ec56f856915ba152c84945bb8b76037415c89d5226e32a44a981cf038216345318d2d01be0b642fa88eb032a3354076837f151a))))) (q (q (q (ReplayFast.packedGroup 6 0x9da47cc8f9167614f459f4915800a15ea483c25f043123fe47d8c8b000a148465348fb887215ea47cc53f168d027e55e8ad7098a2bfa04dc09f01351c664768a4314321b5c56745b581be336204dcaab15d6131404d409f9542027c04d439f8c3a119408e839e80bb0be402e4353852a16d41a980ac8e1f23ac09a8acc8b2744ac08e861d19ee32bc0f4859304120f1228cc2630cc10d1e38c83470a32075c38748df87c238b2289c51311bd230e461899f08aa268a478c4971a7123be72287f521d10dae12a81f2846b17d41b5408d811a08d23fbc7cb041a3b32008c255002118262fe86088e77115465d45078956141a126c0650e7506ae0d5857a801f093400741718fee05c20c1c331030523a61988c948e8301141a6423d87de0fb43f482928187040423a812d026217d43a080c3234207fc89e89671ed208f2472c343066610643e58f0a91c707ac0fe48df8c261b3a13bc809004609da12bc46904ad236e31c8232919711ec46548d584f62162116c22d1c210df616c837d1a59232e19e837690cb232c43289fc9197115c22a89fa918b11ec09848c388ae114c4d848c1939a115c4d448ab8262034409743c188ea104c23a83c101fd222666991a9154921de7dc895890cb114c5024859a37e07fa420cfe91155027604e84bf155120c623490c8903336bc19d855b1ac91fde15b82b912e51ede66b80fb08ea3a241f781208e8b17440fa855c8e83040423a81a3026110c6218858b121d1cf600e80828e2b03a40ec4711857223e2157c2af04651a5649088188ca3117c1f484b30152188e07f8b9a8ad32b4425d8ab489b722241484459894a017a064c5f5195234b40e081cf01da14744204087810e032428a8e131b6e3e4480681d30a2a17c430b84db0d9e17b40128119055a40d465f82f102ee16bc22c44db8be220c2266c0a504f5128e12c81fe890b0bc40bb85af0721116619e8390881f01e41d7417f8ffa05fa132c40f09aa1a52043c265010e15a40648e1303a214547c882b90b0e241a043c0c91b6e384c0e885151f22021c15c8909067a10b62c68998884340340e98028881311d41bb4087810e0e06797827902723dd21b5c2e121d9021e064840d0192435c043434f827215ea044c15f0be214548784087811203240af80190f1a0464075916d025204b40cd87fd010e0d3c16e813b02723dec86f434f8606447c1ec408981920224153c275039a0802044c2650192057c00c900d0be2145436f8089089e10b2044c2650192057c00c85f1201a145436f85091b6e0cac0298119004a02240c982a70ba207fc2c791ef06ea049c1a784cd06d626b41c087210e860ae44e8845909e90dae1b5886514ea1e243a384f521110dae1c0871f18ea0daa1a7c0c902be00642f8900d0a2a1b7c13280530f1a128c1a78509057210242c6890111f61084481440992f6263c2108992811303240af81190252037c6db832b003217c480685150dbe014c3c68089135a0ae448689bb13a2267446583e1032a3a62044c40904ca03240af80190be2403428a86df0a1236dc195805302321e3404487850e420e041a740898192057c08c80190be2403428a86df0f1a02240298485210e17442bc911f05ce1cfc326838d0e791026064815f023204a406f8265003217c480685150dbe14243c6808900a61024251c2b9121a16344ce4409819214548b6900d043215ec6db832b090a10243c244858b1e192c173911f087b031409c44098e4210241a7c2b9069d0dae39e864884cb03240af8019201a17c4753861b03e23b3c1b58264885b0f741ba80a5118910ae05283dc87f7167c76243f5a3da17321ecc59f0ba10f16234918287033bc42048c6501be1334866434f931a163447f42f3931e163448042af9f9208da153c27903450986260912c84870e0427240cd814a068a064c0cd0192188c102836301910816338847b06ea0ddc66f8d9882db0ae44cb40c9819a1e54064410f908a1752064c16d021e03241539092831f11d440c834f10ed043e0b6810f01920a9c850410f8c4a03240c780fb021e121466a85f302da152c15c847520663a241e2812d068617a41f782af137d063e08780c9090a33540b6818f08aa152a0c7ccd50a96130415c88c308ea24d489689950e96163442c8904821f032413085fb02da0f640c7862501f633bc08784c10572260c23a82ed0262064c64b418f8c4a0f6406482610bf605b408784c105720a9c34b898305da325a087c2b9054e26ca064c16d0192136c087826102da032454283d9154e3fa457182b9139244dc08988c11a5a252406f91a90e3e1634102818e821f05b406484db02da032451d8ae307b2239415c89c9226e044c4608949021e090c2c6818f958610b452d410f89720fd456186c51726163452d40c982da0f6484f80c9021e2a440c78cef2141063e0b68ab511de065415c89d91a5a0b6489b811311821edc06f86b90e8a05746d68915085a2b42087c0c902da0f6484f82610bf6043c53c818f19de423a0c7c4c111b606548968c970e860ae417386b7134a3c5c69681330855043e13085fb02da043c67782b913660f8414482e7206e1c5409983fb137d043e13085fb02da0a5c15c843d0982063c4618697225a0a943a187450e820bcc390872d18ea043a21ec16d13660b6489b81131182417c49e8a9d0b1a) (q (ReplayFast.packedGroup 6 0x46488e8b9320821da20abc1130bea055c3e28276838b07440f381c4848f160c0a7858b08ae24da11ec23d0b06162c492412f8d8604bc638423d9246161c520423189b218543548637049d07be56f85871291079e2c181d083cb0cec11e41d19236161c50b41c58b1624720dac795000906ce2cd8428835312dc1c48e4106f5060e3b38ace825f080c09982a081cf06d449540d9810223a2061c33f06ed01160118686800b00140e88ee3035100160c1800503ca060c31f800505be0b8431c812f000a060c31c8045018609e417082df12f218fc07382d903660a340e081c50c3e173404d8d8901b1026e04d8370838b068c8c741b384f20a4c0fe80ed01fa31bc4bd41a9a01a0daa0a8c4770efd04be2ea8bb704f2088c1e7884482371fe41af40d98bea21ea061c5cf22e2216204dcf1923da009c1928972808b060c31c88cd000b060c16c82e1013611ec002812d1bc604c431f80e70186014c09782df0c720a4c0e081cf04620fdc6c4811b01b2327474085010706139a002c1830136032c061812f05b20b7c146804501da098c21c81b306b22224002851e8137060c06182df05c20544146809b03ce04c204dc18305b20b8416f805312f2030c31f815108620a341808469013505460c182d905be030c0978293008a03b421c831c829f162c2c1894c81cf04045cd847501ce04b2061c053025e060c16c82df05c218fc31c80c308f611040658255051a073c0968de312a602ac0f781ff1cd60c8c2ae831906ca0d3428082a109cd032e23d86fa8187060c17080c305b20b7c45a86f500a6073c097831b069a0e241d481c10ff217d41f9851b051a18e466682850862032c3a98c8d1cd207fc2bd824701b6053c0d489570e31053e218830102a20712065c4e1060204a46f1814f019621dc0d443f78ff210e41fb4441825e0ccc47281c10526238c20c412f825e060c31c862d0bce0b7c66682d9063b0c742bd8c8112ea07f2097d0b10882060c2a9812f05c217d424e861f02620334838449d8aa604bc14981cf038211040c182df05c20b64098812d0ea6046c21c89588883060c644863f0aa604bc16c830105be0b8423484310137026c09481e78ea6323442c409b8c3e17d41428de3024a13c42f5849d09c2026c065cbdb186230440658b40825f154c097893503060a3416f82d901da03f413180270a4606cc1b4836e825f060c2a9828d025e006c1b5412f926a060c146855305be0b8416c863f0bea03b4131852303660d640f388fb0b6e3204109915b03ee32342f6812f08820dba49ac183051a154c16c82df08d203b407e8263004e148c0d9836906e1098e21c82628aa7146c0c1855305b20b7c2fa88b5126a07fc640857b0aaa0dc20a8c4e1060221dc4b38bdb182205445da49358a3639ac882857b191a04a46b48370916b154c1494889a20a09ea2a9c18305be0a3447182d90a3617d410081fd220615ec2bf80ed01fa154c75f802884c7256488282630a3f147c0fb45b78af6320420bc5b703ed079e2b88263000b15d400281e7037108f611e841690ef1fd47ac46f58a361bd4734857e893b378c24e41c589c2316c04dc09b0b06161c43b81c48feb160c2c588b48b6f405c1d941b38156029448a827b036607da131c36d064625a413181f6870f0cc41c38bdc830733bc0c144cd8136160c43b44a393061bfc57a41a7834e252a1fbc359015625621b6c0a3014a16da1afc52112e50c8e12c827a863b0c7413184a2863b16dc2668858830717d43fa837d063a0d7c0c18319009e31fc3fa85f506fa060c6e6832306be0c74012896f07ee12a421d849a83070c743fa837d03060cc41b64745834204ba0c1c47b06be0c743fa837d03060fde012896f09520fdc24d84e507aa3be204ec09d12690e16313876f0e42222454c85871275060e18e87f503060df21afc31d0fea0df4012838512dd0c763fa837d0bea0d7c23e831c86bf25e43fa837d0bea0c7618e835d06460d7a18ec3750fea0df42fa84690e8a187c18e83708e8b1fd44c58ca90b361d120daccd3235206d452a492b930a16242c5892a93171fd483291310ad11fd689b87f4810b021411949578b06255a4c3c58515e92616499858d149d0956100825503f925e6811847f0c623c544b0c0cd07b90dae100836b03f91fd63fa8809851e073c0e089210cf21484404425f8a420e3c4bc89610af2097c4ac47f5851e073c0e881c110121484012856912e61fd4190837092f3146c1c789788cf315fc4838578882711dc20986371989043e2cf810e873b19e41ce49838b0a160c532497f815215a24bec1390b9925ee09c88fa84ab095413d49798afe1bd410c49759cd607fa4b9d0f70af125c61c7868692df0514442496984f645da38cc719151d012e0258f8b025d259e04d89670ad62ad46a58ad08acb159404d4967813615ac43b49618a4215fc190831b06dd256610c891492af2a5c51088f315ae1b5c5244953a2de02b24a5c3870afd1276821849c925f2a346698acc925b0e346f245698ad2161c2c28583125915a62b489530b1a298a2b4c5890b1624ba2b2c94b013a15947dc8568813b027456a84bb1575252e49a856512b124d604e8ae68cf3161c2c58af486bf0d7c1929014835329dc0d4867909762b020e2c9610b06255a053cdcb038a029a1f9c51b1eee0fcc0144921870e) (ReplayFast.packedGroup 6 0x12a402c835907aa1eba0d5c2db042206aa131d1930082062212fc3891db60db411140c9912a032212dc5950d5509562c4858b1221093e529806d127108661788c15043202ac762424b841e06aa116c5fd077d07ee2d482f0839f3c648f6857c838328f451884511469069e1259048828f16c42d780ac821f00fc116410381ea161452d40e781ce297a07ec38909523a0424f85eb0ca63b6a078c58b123d03b62288a0081cf114452c40c7821e24c42c2895e81372a241968a5e802f32fc3304005800a07ec65a8005802e069c002837d1df2167c16c828f039e24840734005834e001417091371c9e0a3c08180f10382044a002c017049e001489b81a70136031c0d38017049e001489b828f01da03f40a340c7818e005a127c795002f44dc00b4053895e079200bc01700a60e72123d0cb07b908f62b488a103c107ee83b8004836b032c05641a7836a001483b81a683df3d9c57c41e795662a3c7048ae083cb11ec13241d195722a4c2288ae4839315fc2bc85b11cd10716242831b02ed06d665a81a7802e44dc02981e082af07cc189851880ab0d0c02a412784ba046e2bd857d0a420e42087c58d0b0e29ba00bd137002d0346014820901a2111a07acadf0b12297200bc053002d012e32c89dd0af1005e00b804b0b4616ec00240c785221ac45db808384f204e2025c04b018e020c08781cf002e026c16c837d12423be42cf80e7908a1754198804e8137073c0e0809b01ce0a440898119224e449415485e7059238f41a7409b839e07040fa809b01cf03b4089409b8d620a42025c083018e026c08781cf0382012c08087cb08ea136a04dc3a719ee03d40f6802506fa0c0a025c10f039e005c04d80ed0096039c1be811b0b3e21140ff411b887223ec2bc821507161a12073c10f039e070400b811b02ae020c04d80ed021e073c00b88fb22da39a2025c09b01da043c14680df018e14240418cef1ada005c0fa81a70096167c1ee81270879012e0e7843906fa07b467781c1010e17d406488fb0af23afc15182d10096113c313876f0e42039a0d3c10f013603b40e781c1002e046c64088fb02af0dc48f68f1906bd026e08781cf0382005c69681570136046e6c4811b0699055e2138016821f0a3c31c8017021e2eda0a3c439022607a40dc863f0c722edc2ba825a822710e40d3802881eb044c2fa8cf703d203d2084c029071e0a72064c439114a00a2063c795002d020e0da80178106031c0e781c10f96005c22784db12fe1062063c1c5010632a40644083838a22f4041408f8c2e0bf46a040838bea071400b80c705b232a469681c1039e023c677837d0ad2248477c836d01060cc41d6408f8c2e0be481382ab055a034c04787f11b9a079207ac4390dbd031e07a80c7051a20242b440f5818e07140898017089e042421c87e9034e15a2063c0c7038a044c67780f5002e0a4c14780ed028e10e40ab895903d20724123884082af07b488281fa818f071407a8017089e031c0e08157051a113c12f837e82af044c67782910c7e04240e086c512e21fa2063c1c501ea33bc08985f505260a3c076863f0872055c2f480c70d0d0726065827b03ed055e36781e9154606e207ac1c5002e044c07a81c90382074407685f50c2e055a0f2c44f06e5074630b844f0bea04240ab41c98226185c2fa829301da072467b81e902ad072630b843902ae17b40138c9e82af10e40148ebf0af215fc2d8821881eb044c30b844f0bea055c07a81c901da042608c812c81eb044c2fa829301da10e4367802703d207dc3bd8889014a0da41b7869d0699032614980f5021210e42b4828f0c7e0a4c08381a7083207a419d8416818f0e242b44017802e15a406384b303c9031e080801799de005a022c50d0a8d005e0e280870bea044c02282d9195234b41be81c101be03b406381d10c36395c0f88f9b019214746e6871d002e0b9c2b1858f1a0a0e142fe90c50b062ad20e8c1c50226011469680ed018e037c65481c106fa0b6404385f503a2148436f85090c4e1db463a83850ad2248477c858f06da19240418c9d099907460e28113008a34b407680c71952070416c86c50ad210e44908b931db6053e1ea8358818f32a416c85f511b101160e281ef018e07bc0e28087008a15a411e81470a12189c3b7814f095e079a022c1ef038a021c35385090c4e1dbc390856903a20e2425485e90bce011433c41ef838a16cc0e28087049e09542b4823d095e079c3b781ee83cf15a4390873303ce09dc2c38a8d159a1c3c1314277926625144588ef1026a0cac6ff83790755079e39987210b06162c0f38937128e098e6ff8ef106f20cac1d54255838a021c11e814f03df3abc0f7866315dd07be2c1855e829f15a41c9876f0eee1adc39087330e8e053c0f78255151a2b34387892f11d63bc47008dff01be0cac0358379052218fc1d842558b0e24cc4a288b107c63bc46698135225a122c01c84bc829f1dbc39987210d6e053c3fa85830b16079c49b89471c0237fc778806b06f20cac1d6424f838a185c043815703a21c943bb8eaf0c4e17f449f8587156d07462b481c5049e09542c38a8d03a22ac212ac1c51266074449e424f8b06162c49b894103a346a40e887a0828f044c2fa8cf7028e07a436f84390bd603b46c141e78fea160c2c58135128d07461c481c10cf2044c2fa81c90d8a))) (q (q (ReplayFast.packedGroup 6 0x91e15c80dc847f00140f6420d92c204c20f6c02b05720bea015c005005507a60f48704813308348ac402b8056011630d81f1224e426436d836a8057011411f811d08ca1d141cf912b0d3200ac0f6807f013107b6022823f03da0474232874506ca06fc0e58360847f01147ff8045047e067425882e308f60c4c04084fd02f63164874866b11e107b60f6826d03fd08fe022834908f642c41ba83311e32327411f820110a2073a11fc349008a11ec1ba8f19193a42c41988229039d027612383dd1cc60dd2022c045013a05b608e86d902d9076e075817e82db095c3fe86988163095c34c80b51ee2080204ec04502da02740438393023a086c23482570db22d2c0588bcd035b01e4056409d808a0274006861d04ae1a6489580b50ea63dc41008f0d0fa608dc0d6918b0ba215cc87141ad808a02742c182b9118105b62928045013a021c1b281bb02da0c4c38083730c4e1dbc3a687210b122dd41e2416d889e44ac384874106ed02766d7800d06ca06fc0e581ad094e0a4c0d684a70b320eec1ae80290f96110a022c08707fe02740b68275078208fc15887750eda1d4463a804482db021c04e8275047e0ffc1e082b10eea1d4415481ff03b616240b6850d1ff2151a04ec09d07fe0f0415480870c4e0c4c040858304b10276208827507fe0f04043823f05621dd43b6875118ea0984022c275047e0aa410081ff0ba206fc0e581db0b1e01144ae8649097202743628b9284c30f0415887770e8e162415c898f04c22672208c3ff07820aa404386270ede1ddc390874708220c4a1ffc3ff037341bc0dc4443823203bc36a43ff806a0d940df81cb015218dc7e58035062501fe03f833f19290fbe46f8626873701ec07b839b02510c9e8b2857f0b560c9a1e2c52d0bb614342018a5086e717e42fd837285630ae47b2409988d2047436c861d0b2602b426e83c50606026212cc2b9139a26dc46f89a883ef1c84371874d0a5a3e1c14383ff0ec902d634c83ef05621f5c0fb4053816a07b402940b58cd6185c257847b224e13f4858850103420cc426a86db04b202d43e98c9c88230f042c182b9136e273446389a918ca06541958dad197a270a1b0c461015a205c268836108861b7a1f7c61d000a44ac8938f0c87830ae44614349800a0c4a0dcc2e3206611d47448343066617ac1f787ef0db607a40dc81f70fee39c424e40a98f960f0201ac4b3067611d401a8411015203bc2f583490db607a40fb8d2b07650c4e15c8312896b12c40ce8d80893b11d407d84b48853146c886859b229e10a410a83830ff910a616e84b7085112162ad8bdc88db12dc03e8f5c888f12dc03e8f3e8863082c74e442d83b21e441a64395993a15e42bf80771095053e0a7857881fb03f41f985eb072903f625b82dd01fa3f741f94429885210c421640fd827e03f2220c4ab1bd21bda21ec51b112a413a218c13b21a510b677c857b042e00a2214c0f71de50fce1c490c0872b12dc1c48edb1e4a04fc3b543738b1229b20a6c005029a18942b3856b06e618841cc81710f2a453c2cd839506f20e247ba8fa903be0fcc1df8faa87e714a474f414d856e188400283f304920534380842687e700141f944278c421066002839487f7051c8c641e387121a520a6c005056e0dcc0f1862107f6077c0a68fa9097e106422a8daf06f910662fc8417996e0c24369414d83c63ea431083fb03be12fc7d584571d561b4c0a682e70436383c20b43fb856e18842c1858b07323ffc38843f788e2142a0a6c7770e8e1dbc39987210b1605321bfc1351d05078e002837303c6090c1fb41e3800a0dfc15b862106e600141fd822f03be086c20b8fab045e190c0f144178c42115c75587770ef21d1c37c82b9045644b44b287df0fb6065426182ed09f234142a6830e87f700141fbc2b707e7162c38843ed914611b40f143bf86761022191d01106450ec61c484a91d6e0ebc03c80ad02721c2a133c211200908be33884af0712099c1d78079045e04e42e941918b3a064476d85eb0bce1e3c33243a989520e246f8840f1129099e254838904ce178c76d840f027103762c180dc84870e2402c8e0f0bd61e3a0f1c3891b5e0cec1218560829b22bc48c8913122e115c0f18e83029a21a21d3c1551ede0b821b2c0051c260d941d3864e853b17ac14e43a7800a0d9470982b9074e3f442c68904874f16144ea4385823a11943a286a70cd60e121c5c00d05c90d9600285891c260d9410082750572162c47e436585720d9217ec5490051096617e81ed1d8609640fb43858c2e051c32f8ec309aa1f721bfc62104910df615c82b712d50dce31080050b121b1a15ac2b510c903d62c180f486d707c40fe436586260d9217dc58b05f50da623d895286cb27542c2899484ab162c2c490bb04a90d7e20d860886b314844a540a987da02a21a0c05b06810a263008288869b00143be4187830e1cba192c0ab0d35042e071810a8647030440e431d8b3a3dd2189c5890d5d0bee2c488fc85c30164349839085b3084470c82d1912a2452086c10d04590b2681c884a855b0ae413b42ab8a2a15fc1fd82f084c3264c13088ba855317f42fd88b2853b0d2c2bc4295a1c614d2149c3e908be187408e9068851f0d1419a855081e7085c079427784ee10b4484428d852a16a4309836705f63b1213bc5850b0e23f2132c3891db6) (ReplayFast.packedGroup 6 0x39e04e847d048e0e7204ec013013a05f407380892125039e0cf916d01ce02740be80132126103484483c122ea021c0e882b082fb05f43ca819f833e027400981898b5a161c673417d82fa02240be809d010e06240df89bb08aa103415889ad03a31dbc1f087211c7e100a0dfc09d02fa0624043840d07820ac43b6877718ea1d1c416878d05e506b62fc84c117c237b465b419f83121e3413b4189857202720bec09d0312087408e81f108d208240be4189802642842fc8087057226cc08fc4550982105a04ed07700260274570894f1b6e0cf42c68a5e813b0274044809d0d32087408e846904121c5406682011ee207f204ed077013a242c00989d71b6e0cf42c6899a813b047c3ca809c81cf19a47f984eb0159027683b809d081a36dc195833d0312039c2c68a7281cf36dc195833d031216345298a5901ce09620c4c963128624e42288258813b047c2dd801320ee2acc57c89550c02224c44b8af1047a16341df8a8f08a20f8404e415d9216161c4f04131957a161c4a1411f823e41dc6db833d018d047e83b839c82330ae44df411189520e24343410b8ae615d487f41058bfe325a07cc58f01d3145476d409d8262027439080dd81c203941438c6508161d9206cd10511fd03561c7814f088101fe171847b096206740408e0d00fe036406a8c95193a03ac62c80290706148c125911109cd03162cf85cc817b0bb425f837f026a1b3204fce4521d20cac1bc8e9e813b31741848ce0811f09d428b8155042201d4047834e8137383c0df815505ee023c16c827301f1023e290813b08721b6c03d818880f304d44e2405d80ba0c540dd823b046601ac101815d1c3a368a02ec6e10dce1bac35e8da302ba080c035823680ab01e4062402b820a0152009c013013600ac335805d1f9a023c26a80ad033e032c1dd402b81ba004c04d852500220d8c10281ed215200ac37f871b0b062af4707815504860b9c0998e6515ad026e00980dd0a4a004404d83850cd6185c23d809c8137149406e8013002211ec854802b06c6081404d80bd0dfe12bc03f90b1066246441f08f09000a160c4f08a4915f62bfc057827f05da14340148bcb023212e404f9151025903560ce808121d2316424b817a817b08142c18a9681371494102839c8023001430d8111008a46841b590b10022361419f8369017a0d4c2cb842c8027042c06e80050a4a45b4009861d023a0874895869908d2082406680b51ee2080407480d50e2a047c71583550cae0c0c834824304ad004e0858795021645b445080dd000a00ac1138275008a08040f481cb04c206b44e78aad15da3c24009832b03a2026a009cae50a1a2ab41f0858914be17442c782a908063a3c38f827f18ea28f41218012835b00140d6832b065a07448c28f0301ce2964539850d1e1207da0e8cfcb0c6e156c1d541ad84ea08040dd80050b1209b42e8858f055206b44dc828b13c906b62c781ad0b02074428682968553113c2cf83dc852f0a2c14b85dd04fe100c51a871f048631d400942979d1e0ed480188e105270e2487441d195720744145c3e70ced06b65608afd07c21144784850d0b3e3a3c13f8a4d035a145a136c99b14d6039c52c8a730a1a09b2130ca89153629f4260858914a617442c7859f0cee0f743c4844f0e8e13d4896819311ba08fe70680eb11dd089e08588a10056089c2c5894e844f00ac06e810b000a228413085b9052e0a2c11f8227214908fe195823f090a0dc478c83ab075a18dc2ea85cd04f21cf48f64227844e14342c582bd12c61144136c28904da0c241438ce0851716ec08542618056162c49c425998ca1c7c3908c750e8620b2113c58b12b5042e83b810a82631d0c3c2882c8217042c1958a87026105f638a80b08263037412c810b04c200142c1832b005627845748a9715f62af4345850d07c2181409881f715fe14ac0df8a4904fe19ec11387570dc223cc39a828b0102037c754817d15ad07de26082890a5214ac18481f71cf504c6015813084c341dc130410ba0ee042a136c3e10c0a3a3a085c58304b20374002802b0a4a27845748a9704c22bec136811d043a44ac234820911e60e7405880e901aa38ac7a282e71d02055456b8a49026a042c6a1426d8a1a00ac54b8ae913c214943458abd07c21814632871f0e4a19ec524839d0bbe06fc707828718d62bfa130c02b0a4a01141ce4259805641dc37f425786ee20c43a040ef939e3ce44d540dd81de0374123c471183a1d640d0916d11a20dd20f6c02b215204c6292839c81df091c09880ef08ea037413a82010db60ccc1bb40dd81ba091c01a802b08ea33ac37f40859cfe0212098c24701ba011423a812d026204643a980cd0ada07b419983430db60bf20dfc2f91c1d02be0df80ae848f0efc11fc02b0a4a08f20f6c4151cea0dba06ec1b90a4a00ac837823c8187010c0ec402b800a03741b1823f0a4a00ac06e81f1043a07b434c8469019a02d47b882010186076211fc16d01b9082608e861d225611a407580f7005208241ae844883e336bc1f4845f0be6047430e836501d20d3206ec00500560ae40f8879501b907c60f8802b047e0814123423f857208fc015808707820ac43b6877718ea1d1c2c58903121a20b448041f1857200ac30d81f1113e037205ed1a100220dac23d90b10d5a310c13d81af031a02f211fc3bf047d)) (q (ReplayFast.packedGroup 6 0x85c35d8138810b021407e407389520e24150818d034a15fc2be81050bd604e424d8073016906fe1c48ee70952090c0df86fd044606fc254864101821ac20dfcee70bca430412184a91aba088a0ddc60107c23a32001c003141d033e44a80ce8373117481041ad89b23ed20d5c51500b2071c0eb9195071e00a20d4c11b2022383a0d3c621033f00441cc411f823e0e2477390e9035201f421c8113042601420c8c583031f001407540b7816e081c0188d28831301ec11b4183895e3ec20bec01113fa0acc00289a281ff17ec07f41719882150462f40ef822a0862059c8c301dd01be059869100dd05b6333860b05fe19820a7cb130c8105062f78667190504b609f8154824b00440028faa823f04f41fc8e80823b0f7c250817882331e341558db681f303e43254111802200140b8410f80224042085c36d19160aba084c44711dd04160a0810881ff181c2ff8a2481e700447d540f18a06068479782711afe0dd2075c011212103a6008837d1ee626e206ec7550add03460058532819b053c24d40b59dce327447a40af982a112c78340a981be1a82022c101008a104a03fc5151c9a084429b81ab00a2098a023c011060101162f480450521010e73585ce8057166c8a7910d008e10a428d802b00861562015c321089600ac07940478b36443402385d11cd607f2023cc8104ea1742021c5e91d11002e005846d0f1a01fa005c0b500fe0074023800b0cda414c8db914f07ea0dc2005c0b500fe010c01f80cd008e034431b800b015e0ddc1b885070896066c09284c91a5a447405440d1816a01fc021803f01a2066c4be40d18016175413c897c819b39ac64081fe816b36dc0d780b5051e39ac08585d0816b06bc6db87e31c7a0b1c05a859f019a18dc2ea810f0fae0e8a066cdb70fc614542f88641034e172c8718d11054607fa05ac5cd0c6e03ac0d340b180222212057c1af1c7a0b1c0d340a983c209548484087802205c203fc1af000a0762001c003059602c450c4003810e02bc50a807f1442000c0c88a25071202c450c80e902ee042c07c802301520442058c0f1010f01fc51080030322289446980af142a0e248a78a1f04860ec40ee8a07032a130408282a5089e078c5004003829601fc5108003010d02be03f8a21045e021e043891e80ff1e3403f40a987d60fc45008a0708a2392c14540898952099412f407f8b062862001c8d3010200f4002827512ee145c74e89f10e02080c51281dd1b46022400186f3142a281c010c78b053d000e0408a15096e0ec450784bf000a09d44bb80210a2e3a740dd89f121ca080c105807f04fe1bbc37982bf0dca1e2c2c783150a9e000c06f817e811346b446940878b161e3450c408587120fcc79285eb072900e61f085ff0982114433b828b215e1e143c387890e421cb43a38e09084a13d401c876106a20cba03fcd431b4604d41018e9d11a50176105823880a73afc1c840458c72331201ac6cb046d006e3598c371876170c6164011800a004200acc7708aa16f465c4013802a063c1f5801b03620212008c01100263ffc022816d00690116008801304ea00d430e811d043a11a489586990402017438481cb1e1a38ac068811906aa421c05f85171ac1004e01a83630022435c0298013008a03742d64045806a087402980870c4200440098651008a44ac34c88b9212601fc06f81930bf6115c33f8cb707be1412029c035011200d4029821d08d244ac12b805d8b320d7407f4053806a0874104801300a62b8401a821d0ca201fc4eb811d0022003447680e3032a1a643a980cd016202d40fa8e2b05ce1f4c11b80a90f86017452140a984220c0a029c631006b004401a8fff0022435c0298013006a22840c4808702fa004405485fd023d014e01a80111ffe014c86b801080a7004c01a88a10022014c054c7011459014e00880450c8600d4450801300222b8455980a900fe014c0578288815309d410081cb03d2004c4508ae1156613041df81b908ea063c05488ed041a10ac567863f032a037c157870d0422290a01ac01121ae00d208cc8ab025a03ac0d14035802641dc3519077006a004c25180dd8b0a193a03fd08f151d014e4208451151d00d6008801320ee011401a86a30312067c858832b0676014c03f8a2d01ba021c847876308a63d8206ec9d711da2a3c07183e1080e1c7c63a8f4d015f0b9c70781ee806b00440229077002600d4040906f0312067c0be8605015e021c1e083ef211d02be01a906f002641dc5478011072601140cf8119145a05f40c482e3015e026c06e874303060e6c11f418388a2064c0cd84f51b5a051c25c81828233004c0c4860502fa1a8c7bf87850f0e1dc406e80870782189a06ec7210c0a275c44b8893151e079c22883e101b900d6008804520ee004c01a8189033e05f430281ad010e17141e0908f0c4e0f843b787770cfe1c843a380e318ca1a5c1958dad197a04620d6c9d711da2a3c071819508a2382439387210d7e1d0c7c18dad00d61a74567410d87c206b4260810c833f22e4578409d8bde02720c4c54b156505f68498ae0813b199c643401180220d8c04e4011813a004423d8205234245b413c895280230044156809d0022004c465818881cf12b41fb401180220e0404e4011813a004485488cb018d004604e8363013a004c23e895501ce0044102858715e9) (ReplayFast.packedGroup 6 0x6c602c815482cb2054095c2b303bd0366443815501e9033e02c80cf09560364454807500ca019c096882f058a1bcc3c5829f10d6223c26b84b9015a19f421f881a81b301d4040806500ce04b406c812b17f23494606412b80ca019c1eb8849104a0b14379878b053e3d3441c843d0245036604080d907ae042e42482ed10490366032806717f208941838c04819f020406c4059819e016409e807500f610e42bc857f041e212c2204059846219b4333808100ca01a4033805901b203d42c288490077209401d883a81eb01940348067115220bc43c803b80760b1206cc83d0b0a221a02cc0cf00f604ec21c8058819f036411886671df605840b2807b010217bc0678de9093211041c6843903620d6c30886291ca204aa067c0f50462199c06c90d70cda0204067810b028722a42c288488217199c77d811500ca042c4158875043a219a08acd0d0896183c77e844c821708a433685ef0216048c306851b064e17b2085c5ff00ca019c11685890982352441240cf80ea01ec09d80cf0f76367c70740f58462435c336808101e9036611886670cda020470980d9021603d206cc07500f60204096813b04222184067814308720362085c2311c26199c77d866d02c205ac03d808105c6019c11d81f911b61b2c08584410052112c6868391022a31e405583cf0a363df488e812303e630fc2b2869f09de315211dc025071e0522119c01118dd042e03a8081021614bc1c68895191507e60b0816b00f60b8c2f7820f044a15dc0148c790bda184430681f8846305ac2f78c84845b219c2c1886a84572e745e88545177900be045800900c6019c59a8ba9005e2e8a082c4790cde041471142278f7a08163018d48836b211c1d385150b12225a09bc06500d237fc636884c823f018c29f8541177e15d4175410d80d2018c5e28b98820f004440f40fd80ca018c71886b50dd63c8c4198243108e16240d5889681d3004440240a980221e5a015c02b000a1e5408f402b8056188405480f30206115c10280fd0656041c0868a8701d1047e2c181a6820f00440a680a90056188407980fd065a0834195810308ae08142c585670ad6021c0cf8e85026e10a40748081121e0a2207ec0a90c4200ac079810308ae081407e85670ad6021c0cf81b304b203a207ec0a90c42004401580f30206115c102814d0b123aac086820d0ede03a43908ef103ee03f408f40a9802233bc0a6402b802205340838011029a188466b8205020603a40158e8908aa3aac3bb87470eda1ca43b7873318ee130436982510bf218841ef83eb036a08b421281f7078e353439d80a910d100ae008814d0c42159c2b580870056067a111ce050f250776075820713ad061e291824a80f301e44c4416d9aa208ea009c0130811050e013810a824f0534075401387d20f0c6d783330026129c0858ee50051042e291812680270ccc66b845b1b5e004400685f31736042c77583a50c46083c29781150b42004c0ee83750876050a085cb9b0be60034320833307d20f0c66b845b1b5e00441d28623041e14bc08581150caa0b3c118410b8666335c6d7800d0be6083c297857f022a0e3400986190215049e10781158af6134c2bf4101a15a0d7c5604089828a32ca024c61705b60be48128fcd0592198201ccccf024e05b200ac585002a00e40c381150c860a7c66087850b0601241f68a8a802b0054260860105da065480f8c96809300e40c387330b0645345654015822a00e400a8111030e16e4260804901121e1433e858300222862044c0150e66160c8a68ace80930ea41ce4039830e045400a85b902960aec20d85390b223dfc2c187850f121bb439087330e8e453401c8089151e0124567408985760224540865b020226fc1598011141502260a5864309d20fb404485eb1726139483381a307aa33b44948bd8843b0bb473241878f1a045610e8115030e160c8118a60843b061c08a8341043a3304528421da046061e00a8187022a044410e902f14a50876260860108a208743a1878509e616f4324421d8e423e2463241879306005626088bf002904567bf87890e8e1e2c37c84c105da065427b85c7061d00e6260845107c200e4202889909e9010e3368042817711bc25785ef0cde190442b83eb022a078a054c0bb030d007e177801f18ba02a48aa4219802208aa0c4c2e30311084e008837c841b004471b420980223ea2103c0111eb50816008842683fb069c4f041f78022131a0f8d0210865012e2f3804a83df17c428941ed97961e14293913e83d341fc31b862e8087010c7094135826a468c16241e78e7e383a0efc10307b627342c189c91b6e0cf42c2899283bb0b6c13341d183a20f6c4e741d18c42040e00881de81eb03d408141ab835601fa0dfc005033d06d6116829b0da50636008818c834b12cc1a3418d800a260415989ea808b11dc0224033894a133c3358d78805b00b40198bb882cf051c3dd4139895e38ca08ac1671d0101b6127806d22f104161aa867101e2173205ac0110d8d01ce28a8d6300e5020e10a82e480e73cbc28a85f1220a01cc7ba85310b3e04540da805680e7020c60a404380860bc2027c92705da258a020c041037e0e240274041848606fc33880fd095219a431c86350712453c03980b5042e1a7410a804110a2088c36290670f1e204418f8ead10b102d61c480730ece)))) (q (q (q (ReplayFast.packedGroup 6 0x6343e68f3b0bfe048c7f180198b0e221a004c4ef02de2f8a000c01d207a00047da8feb0022090441040018002007400786670c1617bc00c8009199e019c0328bf10aae19942b8816f0ef62f8c1858bee8013007400780010032197403380651802199c30580090af60194033851b0a46048c78c8bf50a8a2fb40088156801300642ab903d0cce17bc0a580090126019403384d91d8e2fcc0b7857b02362f8c29184b70c8201f4089817317f202445ea8199085e2fea00cd03d0c1617bc0328063190215dc2ba8ccf20821004395849300ee137c5bc8b8b086a3ef47958b8080030074305800f0bde00042ba8feb199e062c8204001803a00d481e86670c16001400785ef029600240318067004e125c06b84951a1a0524029841b1f7e2dbc011801901a612dc320851503b200040b18b95171a1c1c3528d19006d009e7da8f4700220bfa00ec667001e17bc00e80270072003c032806900ce2fdc12e895100d201940338bf7001e00e465f81b70cce00742f7859d02de1dec5f4830d180500e6007801d0cce182c2f7806500d2019c667803917ee302c2b9866502de1dec5f4830b180500e6007801d006b199c2f7802782d205ac320401d8c1617bc034806300ce2e9c126801d1f6a333c24a857308e50076031806900ce2e9c12680111c85003e2f7806900c6019c01d801d00b200e401a8ba7049a003c7da8feb0292036c903400f80ba00ec01a806300d2019c5d38059001e2ec46838400801f01a401a80630076003c5e38099003a01641268d0d16e600e45e18009012e024c04a808d0c8e106c41a884905d2045c2c2825a801f017400e8059007600d41268d0d007201a40318d011762009c00784670889003e20d806900c609346868b7300ce2e9c007905306ad003e045809700d2018c29c8555001e2e62013c03b00c601a401a8059049a34045d8801d1a1a2dcc01c8bc3004e107c23f8bc0813300d401d8e8a80bb007402c803b006a00e419c806300d2019c5d380ab049a052406d8d0d16e62f0c2f78303176201741e98573177617b4211860f004d01761268d0d00d2018c5e18bc70af202342338c9a806b00e402c801d007617bc031805d015640f41e783cb060600d407b8d0d1dfa0e0c2bb85ed022a18443068099024631bc051822a80bb00e402c801d007617bc058803500ba182c04e805280bb018c0338d01174201744298e9c80bb019c03185571a1a2dbc5d5844b022a0bac2118026806b00ec01c805905c63fac01a80630076019c5d680391fd62eac2ab8059003a0b8c5d0805d011a04547d3907b1136160c01740b18072016400e803b00c615d47f581090c1e1844306830102463c6463780f7045634340584109807201642ba8feb0bde349407b8efd0d9103de01c8feb00b200ec032806317122e2c5bf80d98c8e035641a80cd85d20326008882281630264051c02700c602345df842316ed02660318bb5175e2dc4211886310e212fc42f408d8c8e009c44684bb10fd00e600e8059007617bc0468039079a277426f87c509c500e665285ef00d2018c0338ba7049a12542f6809909c615cc00880388133018c0348067174e0f541e8851b019a048a046c09d09c60f34745405980b2050417180b100b2050404682cd1d3a004485c408d813204ec08480598076018c0348059003a00ec0088e0f011a40f4808408d8bde014c28b86110c1642e202ec06300ce2eb45d58647174101660338211174d0076096829305c617bc00e86671da5007625583c9007601940318067003a2dec6928b7f005e1614085402f91520bb4417401d80d2017401d806300ce2e9c6928bb106122e446ea801d00b200ba02ecefb005d016624b806300d2019c01d8ba7041612ac49682e302fd00be00e83f10c1e04f404684ab079200ec17185ef0296018c879838f00b20dec064805d04163a94241868f000211ac017401d803a419c02cc0a5014604f401d80d521b60e3c25583c905c617bc0bf80f7088205b4107852f1916016411c40d585c600ec255806900c6019c24c8ba7041e1b1407b817e804f21c41768828803b00ec00e85eb093213242bc88950246018c0348067174e08cc086401d807612ac1e48027003a0b8c07b80c901aa15ec2bc820b071a05fa06ac2e300c6019c28d812301aa08e411b81cf05d62eb40fa8545172d035628d812309560b8c0348063041615dc0bf849b07a203366f3823317310326034806300ce22540648ba70ae60332064c38d0aea322c11b4027827a0b8c21c8027005205b4107852f220a0b42013c13d0872009c06480d4811b0fac83940598c1a120a01dc2e30bde00ec3338ed3036200ec3338005010201646e780d9011a050e2c4883a811b0194034808d1bfd03662c48836811b02342c487e4811b1ce43798f230b12209202cc1b10076199c002806500d2016441588750fe63c8c3788dcf0e6e37fc42a4059807602040a18515038a14c201dc05902aa0b8c01d8b370cda373c040806500d2036441a887f109221746ff87390b121bcc44d8f23011a200a06cc2e300762cdc3368dcf0102033c06c883b0b12435c43a41438452384a06cc06500d238a439b87890e721bcc25f8067058a2c444508804819f0194034806710e606340be8fa1058900ee02c8081019e03640a181b10076161441e403b80ca01a403385850075) (ReplayFast.packedGroup 6 0x20a42608d3f203244b401784510e92209a005c00900160b6c12181ab001e20f42c4888280170024000800b0f32063433784a508c6017c41487e10c02009c417803505de42a40174035806a1614412403580ca018c05d88271c62160c35a882b18ea03e2005c009000201940318067058a1bc435e800b006a00dc3d38e310b0a05f441e847703c500de0328067058a1bcc3c590d50246429c004403580ca019c16286f30f1643540918009214e077c0ea85831105002e37886bd001200040328063001600dc01c80350f4e074416f905902b500e63fd8459110d00de0048037110e42a4159881a806f00240008037004e1e9a01bc06500c638c4004803502a205f201ac009004f1294082401d80021fec11187f300e6077a00dc00100ca019c1628798801f12947d8400b8cda19bc44340098012229c00585870fa9002e00488a70b06435c44b400980021ec403280690016222c70286b5198e002443e8d4d1c52122443788ad097219a430a8e38801300043d8800b1116381435a86eb001220cc020800f112e211c35a86eb001220cc0d5858d0fa9003e00087b10016222c70286b50dd6002441980410035002e007885b0be6002c43e800100ae001400e87d505ca01042c68846803b002c43e8073112e08bc00dc589108d003e005887d00e6225c00087b1000a1ffc07e800e801701cc44b867100021ec403280630902002c39c86bf0de6056400481931066039c42d8e310ffe1d7c0da800f8b161f52005c06500d237fc244848b10b612e41f284cb10dd002679180088003000408380010566002600287fe800311f4008800b0012007423f8c8f0022002c007800119d2059400d80190fb2161c454401b80361ef2000c47f191e00440058001001e17bc01380350f7a161c2c6881b100e19b4641403580320acc401401985de0062013c06500d2223440a908310c5007640982b30fd9006603280691c52351c894400b99b60002004c001001e021416e8b3700121f042c287d080132cdc2c3858d1085000600880090002003c032806900c6019c180800b0f7e20d440282ef1816312c5d8816902d61f3c417826918ae094c3b9400b801e000400483010bde0194034806300161f6441182e918162ec40b4816b0b0e1eac454400b801e0004004830100ca01a40318067058a0bb43798c0b18962ec43c5816902d6002c33e864d003217fc2c381231fc6206a005c06500ce0b14379878b0de21cdc03484b900162054714829f102643cc407400b8972019403382c50de61e2c378873700d23eb42c7800b0f9a38a480c87c921e61f1a005c5870b161f3c38b83251121002600280110016002425c806500ce00743f082050fbd007600780090972002c008801900ca019c15988051a9217dc44e801b8b0e206a00cc06500ce089c3df400b801e006400080110fb2208c2c388a900160acc6e58802803300040048efb00ca019c00c883500220c0441182e917e1006600080091df60194033801900220c0440282ef17e10066032806705da011c5f8400980ce006c0048001003a035400c401d80ce006c0048001003a0044180880505de314200ec0010012019c00d82ed0033011c6284009803a048c00d800f0012443400c40098002006c013800900c6019c00883011742058461284ef1899009e00d8009006a009a00ec01b0012009c01a8009006e007400d81610002003c033801106023094180806708d6313c67484ed003100de004801b004e00040318067006a011c5d0403585de0044017c2ed1009009e000806300ce00bc013804701b22e82017c001001e00d2013c83500c6019c5d68d01019a2e8200ec53900360024000800f00c6019c78c8027003a00bc438803505d6107423f8ba8806b1f640b4816b0b0e1f3c454402f80ca019c26085ff1e7620a2013c5391e32006c000802701b2019c624853d18a5009e000804680370004004800f0036009c2ba85771fca1dec0b08d251855009e000857500363f946928063176a2f445e4802f0b7e2f3a00dc5751fca006c2bb800f001200042f780191dfa17b4307860d006a048c2c880368037002400d860f0aee17bc77e85ec8037018c0078001003a009c2ba801b007200d47f181231e32047c5e94039806e13042c387c6806f161c3ec401b801e000400e85770aea32042f7816902d605847f286410ef600d400d84ef09da319c3148c6923f6048c78c8170806b22a4260886a804f15d46408b9f02c2308c2778c40801300242ba80090002003c032806300ce15dc0138b89183e00dc60b8fe50ef630242e188a901ea20bc255888f1a9218044354027801215dc000800f00ca018c0138b85183600dc7f280350ef630142e08c18806f003c01b4027801215dc00780010072009c01bc019008600da013c0270b9a00d645480f5098212ac01a40398c6e19b400c8027115203d42608035911e21aa013c3d70b0e1f043ec8edb097e1f22004c00100ca019c5fe802718022fe401a8008803300643e6400985e2003c2f780370aae01940338008806f1f342c58882806b0194033866d17fe16fc008802f06022fc2013c06500ce2ff4000800f079e15c40138bf90cda163c2ab806500ce00743bd84ef17de2f8c05f882117fe2fc42e4802e804f163c2ab8001001e17bc032806702de2f8c00e84ef17f100760328067111a)) (q (ReplayFast.packedGroup 6 0xcac1968db71431000630580010a4a002c3ca84a28003182c09286430042017c02b800b0c1618540bc86130222011c30b85f70bce012c532889300c6144428789870b3a0a042bc8c6f06f23c6466480e501c200046e3801c80c7299425d827d21023a3c3198dc08097182c02b805f097609f4005861502f2184c08880470c2e17dc6db900d06560cd43608e8f1986012c2a1853b1889017e305800b14be1e542c28ae880bb179c6b1400b8bce358c02e860b0c2a05e402b86130222011c30b85f70bce017c3ca8ae914422af457a8ad704fa143425d90851d1e3704392832b06f238242bc8f4f19ea002a02fc05d0c161e5454b405d8b06015c2f38d630c16081a02bc60b000a1e540fe8057037901662f385e91db619645c940578bce3e443058795000a0572023c60b008e185430580050166185c15a40478c2a0014059861700ae0acc02340578c16185400280b30c2e3f6a029c0d10231007647c801c809314548ca86e8808f03b4503404583ae384a021c5f1052900060008674808340ac40c403ba2ca044201cc2f50506180c1f084c11a7e11440f640378b0e245a01ac3db1419009e4e1801120a900860138020805f070c28a8db70392358c0774027800a32d40fb4021800a271c0088a10803b2cf45a285451699006e3018f3c801f09d474e400d85ba04fc28a80d105a9002e0a3861e800300440004009839a01fa000c00900020ae400287de80130adc000c0010016002400287b88013002c000801105661ef2000c587001a00140048001001e077c3fd82230cda32d435b862b10063f543f5400f80220acc00483db1035003623e8008801700340048197001e0014005800100ca01a4031801b0fda1e4c0ef802107c60654436401b8022006c007800b004e00d400e802e806b213c0be8e17026d009e0068b8f00110076032806900c61cc200dc00d001e0024005800100ca01a43d2879f1bfe1ce43798f230f32009c333862b0091003e0068e9100110036005800100ca01a4031800d10fe1ed4007885d1bfe1ce435f8e3102b6200c00cc0df21b9003e0048019001a223433780010f6a002c43f806500d2018c317887107ca21b40c980e6801b0064005800900ca01a400d800d10e600740be800f0d6a331c24688630c1e004440a82b3008a077a007c019001a002c00d801d02fa21cc004806500c6056c06f800f031a0bb473281e910c5003e0048019001a006c03280630016056c06f82db003a05f423b8001006a220c2c4800f107900d60d282110a2a0b841948176803b21cc004806500d2018c1fe8dff019e1ce435f8e3102b616d40ef400da1ae0024005800d10ea007416f87ed215200be1598812803b002c004818302850036004866f003617bc032806900c6019c01780350b12219c0068641095a21546ff83e30e7204d435f8585105638c40ad85b5003900d6004806500d2123439b8789098a0f940338135162239941738e0f21522012017c00900ca018c03380390e721cdc35f86f30f12056c16280df006e0b6c01a84c51cca42a4588802e806f00240328063030600dc4128e3119b21f9201cc00900ca01a46ff848d091212e401b800d109a20e4433846f0b0610dc4354037801219bc2f78641030612b441b403585b60034414401b800200643d380350e6e004400d4035801219bc00580010f4a01940348dff091a1e7c31787a2803700043cb80190f4e002c00486f10f12006c7d682db0422163c0c181a88033002c00080350f6a1e9400c80a8806b001401a8037100500d6005800500ca01a470286b5198e38a43f682b30022204a007c3372286008c04481868017003c0058035000a200a007c035001e00242f780050c16199c3f08e3309521f942c2889d0ff500d6159800b0192003c00485ef0066199c01a818d102a0b6c01c40358012199c00785ef006a129c7198749100900d600780e90076002433385ef05b638cc2548035100e202c70280e30d721c8c7048585101e414c40d403b801e002c00485ef00021ed43cc866705b60acc3cb80399c6600d6813848f1f99009e1598796801f000400780050f260acc054400f801600242f7800f004e129c01a888d0cde00dc8998802806f0acc0644035800a00cc0ef82b300222052013c00f00ca018c01380050066077c7e0817c804f003c005800908fa2232007c00b0012019403180671c0a200435a86eb1e460b0c173800f0042032470286bf0e9600147da81ad09721fac228912c804300143f3400f8016002406480050cce1d243ef400b801600240328067004e381435a8c750dd60b1401a80210072162401d800f006e20aa007c00b0012019403380271c0a1ad437582c5006a008463a80390b1200ec33681ab20a6003a01dc82f0356224201bc5ef006d00e62f78825108600de108866d1c66054c09185ff02aa383c24882e71d0e15f2010c03500ca019c00580271c0a1ad437582c50042002425482430f9e20ba01ac06500ce002c0138e050d6a1bac1628643000216e42c28583006a090c41585151f2a099201ac825035620fa013c001004e090c0d5879b0b121ea2013c00100161e6400d86f30f160a7c3d18009004e19b43d690d50b0a048c1d4879a804f18ac0044021800218e416d800d001e1e6400d87a30de60082007c00900ca019c70286b50d7e31d4375874b058a) (ReplayFast.packedGroup 6 0x23e0158988811b00ac4bb408b805626aa044c02b1271021e015894e810b00ac4b14083805629ca03fc02b149901f60158ac080f700ac57640778056289203ac02b124d01c601589f080df00ac518406d80562792034c02b123d019e01588d680cb00ac47b40638056250a030c02b1215017e01588c880bb00ac470405b8056234a02cc02b11b9015e1668d2480a3023c04d404b85ae0052015c02b0c4201143c6804b0b1a0014028802b00b100ce86b8044805700440a68cef0022053401586210065014e1ec81e680a300447f340318b1202d2006c00d006100ce0ce84b1006501360ce84b1008a0a14019d0b50065011e0089008808b00140ee40018002011a021c001190900ee0008ef6806f00040c040358002321a013c001190500960008e32804312a400a401f800a02d200ac005004a18c400a89af002225b40108035137e00941a089a108fe009c00f81de806b00d400a80050b06270a01ac3db004900561598011004a00542c18034802b0acc0128011141600d400a8587122e3e9c2c289f280631454029402d8b1e164401d4015802a009e002847d03ed005601283db000a009c01b802d000a00440fb80430566233c4f48021002a00c2021c00503ee004401b804312d900de00281df05660044504402d800a00b4095802d004a001401b89c300870084002863108fe26bc00f8ce51342016c2c189be806f0acc016c011005900c63188a02805b28342c18a0b001200da012c00503ed008e0008138800f148c01182170e9e01440a24001800e00048c54007800207fc00082010022001c2f18c6f1b4215ea003c025160a00048bf802d0436010c0128b2d00622cc42aa8b2706e214e403086810d061c0c3468f8f0eba2cac188800722f601145874031848a170c135804d0db900b60f58043004a18ec2f8863d0c6a17bc2f985f500ae01742aa8b2d166209141de85c300622c546218f29018600b45918b0f0766053c5a483a100de069c03640318062170c122821f1691017602b81eb0086009429c85f10bea2c9c7fe837118862c540188df30d021c0c7c78b2b0aea02dc58b4057804a2c12021c02500022c7a012c0430002009458e85bf16421554000802516022c741b88b19077202e429c91cd00c20c4400383170d062c6c346917b1612011600085f10be617d40f5820118861a3c10d839300e1009629c80010be217cc2fa802522fe01142e085c9165e1554592837103d60804621821b23f21a0434187030d1a3e3c594831b22f61a3c3ad8b0c808b009429c85f523f2069c06e8688804b2c0c2e48042800317cc0228001004a0294055863b0bc6178431a8881018a245413d82250442015c1d7836480af0e0c1b24045804a18d406285e1110217bc05280ab0c7617c42f1827b09460fec48a8383044a0eba012c02508f620342cb88530bc62222021c5ef0bea067a012c5ef0be217d401285ef108a214c2f8839c8067160c0cf402580560772007c211001d005e1378430801703ec0bf4001802e0094310800b0f2a0014000810301e6067c04384571f3238fc3b7872108ae1e540028621033e3bc42c28c65041202d418282128003000401981fb0b523b8c7ca8ea7035e02bc1a281ee804b00140088126802f005c005802b000a1e3407540178066005c012815e802f00040058011002e00ac021805d008a0b7465980330be214540e986cf00ae108487185ed209218dc1a5829d06ce16bc0a3805f0182216202fc7fd02e90176005802b000a384c0754057815616c410a811a808b005c09d815f0065010e0028e4d01d500be0aa821105ba010c11c81cb0a2e09cc017404380ea01ec0aa802f8276059a00bc005001600ac075802f000214540218017071207247c94017800200bc02185150be212ac70981c9071e0e3421081c303a604f487190f9209218e40228907002d011617885b10ffa04a2021c5150be2011470981c70d9d00be01790d7006500be005802b000a03ac0178e128067002c015818e8017002c02184b10cd600cc0ce81e509fa02ac2d8820b0235010e02b87950085015e0088587000a3f9a021c621037d002e00580050022053446580ea80170014005866b006600041b28011029a03ac0398515008623140178db70342061414688d48017004402e40018bc2185c000866b0016015c023805d829a016600290d701d5015e0008059000a017402b807304ed015e02e80570ad1017602c80010cd6179c02f80630c16001402e82c080bf000402c866b0c16179c002805d00be018e2ce85790ba60e0c422405f832207f202cc2b90017002c709860b000201640058073039a031a02cc05d0017002c02bc31d0001002e000860b0cd6179c2f0800509461e0c06584b507f6002a023c4b11909002e0a380ad0af6082c04140018c160494000804700161614025c0050419002e00580478c1600760028795033d002e0008191000a182c30980470002002c3b7872100b236dc1958ef10411002e7cc80868003002c000801d0902182c30b8002803b182c30b800b13f21e542c28a2080170acc02b400180ae182c3098111008e185c30a85f70bce05e4005800114fa281c13e801d1d1e1434559879521ae04c200eca5906560cb42988ab28003002c305861502f2011c30b80011402285450789f90976007420187210e863c743ca8a20803b))) (q (q (ReplayFast.packedGroup 5 0x9c70790bd00020024108804505b600b443082af007e001c1ac802902aa034c6968248805b009c1918e0e804f383c85c8516804b008403083aa802710340dc83bf002602ea006c001001a01142c5800100470014015400f802201a2000c02f001e008c09d8e0f00ae000402890b91a2201e2011c00f033a0b7400784b102f639340078caf0452372c026800a801f003c011802d05ba084402182d3004a19ca007ce4d05ba003c013821105a60094060400f801e393401380c0801f04cc023800f0062025403882ef212a399403940319c9a00c2023ce4d008a009c023407983121eea013c027001e19ca01bc037015901ce04b8013013901b605b807b097601f200ac49f002901861c48014806f135c00a402d827e0052011c4ab0029006e67581f08017002c0fe8583008a161404c83b70189002e00580610b16163401b80448017002c04c85890059002e3ca806d001601cc338822f0046006a039c79500da002c0ef80bf0022023458887850dda017c047812f0035017e0128e0e8017017c00581fd018a16142c180991f4e0112005c05f0f2a01b403980450b16162403080990076005c007803d006a020425b829303be023c7508015017e01e4005808a80f312dc04083e301961ff47d940738f1a02642c690d700c100de3c680988037005403c808f00361ce43798781013500b615380448037052c04782ed0e26028c1c5802d0406006c178857d008a0de42c58dff00c2004c045402d811e0bb401681fd05861bcc3c580cd019e193425f81df00e600dc02285890131033e2eb8645019503361768f3b1cda175c088879d091500b604784810b7216142c180c5013201147d3805f00f20bb438980a30026022c0168dff06f2305400dc58f0036026a016c2ed0e721cdc3798789058a441c10185d9005a192a065c4870e721cdc37987890da102fe25c84bf0982005416b80a281370044046408381c63382038c01101350156159821880a70654048402b80560182024c27f04fa01c2018c589008900960028025009200c40224025804a09d42ea80550ba2014c688402584ea020c01280cb034602fc28b40cb9f86066c2d2810f0ff900960418671004a13ec27f80f10ba5020e008830105fe169c2e840478b12020a015c02b008d000e0158002819300ac0804079805601e2027c02b009d031e015811c818b00ac0ae40c380560702060c02b094502ee01581e0807b00ac01e40b98056400205bc02b202502ce0158a7c816300ac50340af805628d2054c02b1559028e01589b8813b00ac529409b805627e204cc02b1335025e0158a58812b00ac52f40938056239a048c02b116d) (ReplayFast.packedGroup 4 0x1c3c680450b1600b4000806300060024005809100ea0214027871300c20a62005c58b046a00aa004c0010f1a01142c5800300ea0214044800700c6021c01c800e80071e34022858b000202240038063010a00b40018087008a162c006809100a6020c01440038f1a01142c58001005a1d7c0154001805a001c000800300fe00240338fff000202bc03f806f031a06540418ce10032002a004c06f007643a40c680c3013e0182001c0070f1a011400880090006005400b805b0126019402e803900b1005e1c380a6802b0024001803d005a002c00b805480133ffc0164003805a000400880b9000e1e340228009024a03241f0800300f601dc2288283002a01b436b401580c200948a7832b0f660442001c71300c2000c012914f05060cac088850d0376038c0144009800202e4064878d008a02cc03e80a9016202f4141802100c200248a7806b022220042868133018e005425c8bca802f12dc01a8081002e0e1c0508ea103b61b6a003c00500160044013839700221e5420c878d008a00bc0088795000202e40d9811101fe143400282751f96448c00585d10c6e01242c78e6d0f0a1d9400380610096103c01b402f8f1a01142c58022805b06fc013c587004e008a014c0050015009e2c18032801300841d7400787c603ca000c05f0022)) (q (ReplayFast.packedGroup 2 0x4c002400780020f6c318800108fe408c83a83750bce0ddc1ee8f19063202ac0528859003609ec7c890e91b121d0409040058f6e0f74052801a800711fc000c00121ae0012000c005000201040014005800a01142c480b5077e00060138001000606fc15380450b12007a001c0230b1a007a000c027003a) (ReplayFast.packedGroup 0 0x18001000a001a000cceb000100160008c9908ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26993 : (runProg 6 (evenMask 217) (s26993,get4 s26993 0) p26993).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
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
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h64 h69 h76 h79 h84 h89 h96 h100 h104 h116 h117
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26993 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4310,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),Z5471,(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1022 u68 68) 84) u92 92) u116 116)⟩,⟨Z2151,Z7342,Z2151,Z2151⟩,(R u57 Z3030 57)⟩,⟨⟨Z293,Z4650,Z293,Z293⟩,⟨(R u57 Z1244 57),Z5762,(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2295,Z3351⟩,⟨⟨(R u76 Z482 76),Z5199,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z5986 u68 68),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R Z2501 u104 104),Z3635⟩,⟨⟨(R u7 Z707 7),Z5333,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1899,Z6925,Z1899,Z1899⟩,(R (R u117 Z2771 117) u125 125),Z3880⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4366,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1103,Z5506,Z1103,Z1103⟩,⟨Z2198,(R Z7421 u116 116),Z2198,Z2198⟩,Z3071⟩,⟨⟨(R u71 Z319 71),Z4703,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1384,Z5793,Z1384,Z1384⟩,(R Z2346 u125 125),Z3413⟩,⟨⟨(R Z545 u79 79),Z5221,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u65 Z1698 65),Z6530,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 (R u117 Z2550 117) 121),Z3708⟩,⟨⟨(R u76 Z802 76),Z5374,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1937,Z6973,Z1937,Z1937⟩,(R u117 Z2855 117),Z4086⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4535,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1135 7),Z5574,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2235,(R Z7626 u104 104),Z2235,Z2235⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,⟨⟨(R u71 Z363 71),Z4945,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5816,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,Z2407,Z3470⟩,⟨⟨Z644,Z5282,Z644,Z644⟩,⟨(R u100 Z1752 100),(R Z6853 u68 68),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2623,Z3758⟩,⟨⟨(R u84 Z892 84),Z5392,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1992 7),Z7023,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2885,Z4211⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4594,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u71 Z1172 71),Z5738,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2273 100),Z7827,(R u100 Z2273 100),(R u100 Z2273 100)⟩,(R Z3259 u125 125)⟩,⟨⟨Z450,Z5027,Z450,Z450⟩,⟨(R u126 Z1545 126),Z5841,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R Z2450 u79 79),Z3563⟩,⟨⟨Z680,Z5311,Z680,Z680⟩,⟨(R u100 Z1796 100),Z6894,(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R Z2664 u116 116),Z3830⟩,⟨⟨(R Z941 u20 20),Z5415,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u57 Z2086 57),Z7287,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2949 121),Z4259⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4330,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1049 u53 53),Z5481,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z2162 u46 46) u58 58),Z7350,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z298 u69 69),Z4666,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u28 Z1302 28),Z5772,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R (R Z2319 u46 46) u61 61),Z3357⟩,⟨⟨Z486,Z5205,Z486,Z486⟩,⟨(R u32 (R u28 Z1612 28) 32),Z6058,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,(R Z2505 u104 104),Z3649⟩,⟨⟨(R u7 Z719 7),Z5338,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u117 Z1905 117),Z6929,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u62 (R u54 Z2789 54) 62),Z3885⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4387,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1108,Z5539,Z1108,Z1108⟩,⟨Z2214,(R Z7439 u104 104),Z2214,Z2214⟩,Z3103⟩,⟨⟨(R u71 Z329 71),Z4727,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1388 u89 89) u92 92),Z5797,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R u126 Z2382 126),Z3427⟩,⟨⟨(R (R u76 (R Z593 u68 68) 76) u92 92),Z5234,(R (R u76 (R Z593 u68 68) 76) u92 92),(R (R u76 (R Z593 u68 68) 76) u92 92)⟩,⟨(R u65 Z1704 65),(R Z6654 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u54 Z2572 54),Z3716⟩,⟨⟨(R u1 Z817 1),Z5379,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1957,Z6978,Z1957,Z1957⟩,(R u117 Z2862 117),Z4099⟩⟩,⟨⟨⟨Z88,Z4551,Z88,Z88⟩,⟨(R u7 Z1143 7),Z5584,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2239,Z7653,Z2239,Z2239⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u1 Z389 1),Z4950,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1476,Z5821,Z1476,Z1476⟩,Z2427,Z3501⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z5292,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1756,(R Z6878 u68 68),Z1756,Z1756⟩,Z2637,Z3763⟩,⟨⟨(R u84 Z901 84),Z5397,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1997 7),(R Z7028 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2897,Z4223⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4603,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u32 Z1197 32),Z5744,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u100 (R u76 Z2277 76) 100),(R (R Z7848 u104 104) u116 116),(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,(R u126 Z3292 126)⟩,⟨⟨(R Z462 u12 12),Z5042,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u32 Z1554 32),Z5850,(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2454,Z3570⟩,⟨⟨Z686,Z5317,Z686,Z686⟩,⟨Z1817,Z6898,Z1817,Z1817⟩,Z2671,Z3840⟩,⟨⟨(R u84 Z945 84),Z5423,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u121 Z2112 121),Z7301,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u121 Z2956 121),Z4278⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4338,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u117 Z1058 117),Z5487,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2183,Z7367,Z2183,Z2183⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z306 7),Z4683,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1337 u89 89) u92 92),Z5778,(R (R Z1337 u89 89) u92 92),(R (R Z1337 u89 89) u92 92)⟩,Z2330,Z3380⟩,⟨⟨(R Z515 u12 12),Z5211,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1659,Z6146,Z1659,Z1659⟩,(R u57 Z2522 57),Z3665⟩,⟨⟨(R u7 Z725 7),Z5365,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1919 u69 69),Z6940,(R Z1919 u69 69),(R Z1919 u69 69)⟩,Z2830,Z4058⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4414,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1119,Z5549,Z1119,Z1119⟩,⟨Z2223,Z7458,Z2223,Z2223⟩,(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R u7 Z335 7),Z4931,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1393 u89 89),Z5804,(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R u126 Z2390 126),Z3446⟩,⟨⟨(R (R u76 (R Z598 u68 68) 76) u92 92),Z5266,(R (R u76 (R Z598 u68 68) 76) u92 92),(R (R u76 (R Z598 u68 68) 76) u92 92)⟩,⟨(R u100 Z1739 100),(R Z6710 u116 116),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R (R Z2607 u116 116) u118 118),Z3733⟩,⟨⟨(R u65 Z847 65),Z5383,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1975 u118 118),Z7003,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u117 Z2866 117),Z4115⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4562,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1149 7),Z5712,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2243,Z7657,Z2243,Z2243⟩,Z3243⟩,⟨⟨(R u65 Z415 65),Z4960,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1496 u89 89) u125 125),Z5827,(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,Z2432,Z3517⟩,⟨⟨Z657,Z5298,Z657,Z657⟩,⟨Z1779,Z6885,Z1779,Z1779⟩,Z2656,Z3789⟩,⟨⟨(R u84 Z905 84),Z5402,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u71 Z2021 71),Z7035,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R Z2927 u104 104) u116 116) u118 118),Z4243⟩⟩,⟨⟨⟨Z270,Z4619,Z270,Z270⟩,⟨(R u84 Z1215 84),Z5751,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u76 Z2281 76),(R u126 Z3304 126)⟩,⟨⟨Z472,Z5050,Z472,Z472⟩,⟨(R u32 Z1562 32),Z5855,(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2472,Z3595⟩,⟨⟨Z693,Z5321,Z693,Z693⟩,⟨(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),Z6908,(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1867 u68 68) 100) u104 104) u116 116)⟩,(R u117 Z2757 117),Z3860⟩,⟨⟨(R u84 Z952 84),Z5429,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u121 Z2121 121),Z7334,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 (R u121 Z2996 121) 126),Z4290⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4351,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1070 u69 69),Z5497,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z2188,(R (R Z7390 u104 104) u116 116),Z2188,Z2188⟩,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z314 7),Z4690,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 Z1346 28),Z5787,(R u28 Z1346 28),(R u28 Z1346 28)⟩,Z2339,Z3386⟩,⟨⟨(R u76 Z522 76),Z5215,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u65 Z1689 65),Z6506,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u121 Z2542 121),Z3690⟩,⟨⟨(R Z780 u12 12),Z5370,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1928,Z6965,Z1928,Z1928⟩,(R Z2851 u53 53),Z4067⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4519,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1127 u118 118),Z5564,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2230,(R Z7482 u104 104),Z2230,Z2230⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z341 7),Z4937,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5809,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2401,Z3454⟩,⟨⟨Z625,Z5275,Z625,Z625⟩,⟨Z1744,(R Z6768 u68 68),Z1744,Z1744⟩,Z2613,Z3741⟩,⟨⟨(R Z859 u89 89),Z5388,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u7 Z1984 7),(R Z7014 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2878,Z4191⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4582,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u71 Z1165 71),Z5723,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2269,Z7702,Z2269,Z2269⟩,Z3254⟩,⟨⟨(R u65 Z428 65),Z5010,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1533 126),Z5836,(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2439,Z3545⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5304,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1790 u36 36),Z6889,(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R Z2660 u116 116),Z3821⟩,⟨⟨Z915,Z5407,Z915,Z915⟩,⟨(R Z2052 u36 36),Z7073,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z2941 57),Z4251⟩⟩,⟨⟨⟨Z289,Z4639,Z289,Z289⟩,⟨(R u84 Z1227 84),Z5755,(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u100 Z2285 100),Z3322⟩,⟨⟨(R u76 Z478 76),Z5193,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1592,Z5862,Z1592,Z1592⟩,(R (R Z2480 u46 46) u64 64),Z3619⟩,⟨⟨Z701,Z5326,Z701,Z701⟩,⟨Z1871,Z6919,Z1871,Z1871⟩,(R (R (R u117 Z2766 117) u118 118) u125 125),Z3864⟩,⟨⟨(R (R (R u84 Z1018 84) u92 92) u116 116),Z5462,(R (R (R u84 Z1018 84) u92 92) u116 116),(R (R (R u84 Z1018 84) u92 92) u116 116)⟩,⟨(R u121 Z2128 121),(R Z7338 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z3019 57),Z4302⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4311,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1023,Z5473,Z1023,Z1023⟩,⟨(R (R Z2157 u46 46) u58 58),Z7347,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R u57 Z3031 57)⟩,⟨⟨(R Z294 u69 69),Z4651,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u57 Z1248 57),Z5766,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2310,Z3352⟩,⟨⟨Z483,Z5201,Z483,Z483⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z6010 u68 68) u104 104),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R Z2502 u104 104),Z3642⟩,⟨⟨(R u7 Z710 7),Z5334,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u117 Z1900 117),Z6926,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R u62 (R u54 Z2783 54) 62),Z3881⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4367,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1104,Z5507,Z1104,Z1104⟩,⟨Z2207,Z7422,Z2207,Z2207⟩,(R u28 Z3080 28)⟩,⟨⟨(R u71 Z321 71),Z4707,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1385,Z5794,Z1385,Z1385⟩,(R Z2347 u125 125),Z3422⟩,⟨⟨(R u76 Z573 76),Z5229,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u65 Z1700 65),(R Z6622 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 (R u117 Z2551 117) 121),Z3710⟩,⟨⟨(R (R Z808 u79 79) u96 96),Z5375,(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨(R u54 Z1940 54),Z6974,(R u54 Z1940 54),(R u54 Z1940 54)⟩,Z2856,Z4087⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4543,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1137 7),Z5575,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2236,Z7627,Z2236,Z2236⟩,Z3211⟩,⟨⟨(R u71 Z368 71),Z4946,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5817,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,Z2411,Z3491⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z5283,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R u100 Z1753 100),(R Z6866 u68 68),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2629,Z3759⟩,⟨⟨(R u84 Z894 84),Z5394,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1993 7),Z7024,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2888,Z4214⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4595,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1174 71),Z5740,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2274,(R Z7830 u116 116),Z2274,Z2274⟩,(R Z3260 u125 125)⟩,⟨⟨Z459,Z5030,Z459,Z459⟩,⟨(R u126 Z1546 126),Z5842,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2451 u79 79),Z3564⟩,⟨⟨Z681,Z5312,Z681,Z681⟩,⟨(R u100 Z1797 100),Z6895,(R u100 Z1797 100),(R u100 Z1797 100)⟩,Z2665,Z3833⟩,⟨⟨(R Z942 u20 20),Z5416,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u57 Z2089 57),Z7295,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2951 121),Z4270⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4331,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u117 Z1053 117),Z5482,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2175,Z7364,Z2175,Z2175⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z302 7),Z4667,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5774,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R (R Z2320 u46 46) u61 61),Z3359⟩,⟨⟨Z491,Z5206,Z491,Z491⟩,⟨(R u32 Z1614 32),Z6078,(R u32 Z1614 32),(R u32 Z1614 32)⟩,(R Z2506 u104 104),Z3651⟩,⟨⟨(R u7 Z720 7),Z5339,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u117 Z1909 117),Z6931,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u62 (R u54 Z2790 54) 62),Z3886⟩⟩,⟨⟨⟨Z35,Z4399,Z35,Z35⟩,⟨Z1113,Z5540,Z1113,Z1113⟩,⟨Z2217,Z7441,Z2217,Z2217⟩,(R Z3118 u116 116)⟩,⟨⟨(R u71 Z332 71),Z4730,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1389 u89 89) u92 92),Z5799,(R (R Z1389 u89 89) u92 92),(R (R Z1389 u89 89) u92 92)⟩,(R u126 Z2384 126),Z3428⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5258,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1712,(R Z6666 u116 116),Z1712,Z1712⟩,(R u54 Z2579 54),Z3718⟩,⟨⟨(R u1 Z823 1),Z5380,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1971 u104 104) u118 118),Z6979,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u117 Z2863 117),Z4103⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4554,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1145 7),Z5585,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2240,Z7654,Z2240,Z2240⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u1 Z392 1),Z4951,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1481,Z5823,Z1481,Z1481⟩,Z2428,Z3503⟩,⟨⟨Z652,Z5293,Z652,Z652⟩,⟨Z1757,(R (R Z6879 u68 68) u116 116),Z1757,Z1757⟩,Z2651,Z3764⟩,⟨⟨(R u84 Z902 84),Z5398,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u71 Z2016 71),Z7031,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2913,Z4226⟩⟩,⟨⟨⟨Z247,Z4611,Z247,Z247⟩,⟨(R Z1205 u20 20),Z5745,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u76 Z2278 76),(R Z7852 u116 116),(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u126 Z3293 126)⟩,⟨⟨(R u76 Z467 76),Z5044,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u32 Z1556 32),Z5851,(R u32 Z1556 32),(R u32 Z1556 32)⟩,Z2459,Z3589⟩,⟨⟨Z687,Z5318,Z687,Z687⟩,⟨(R u100 Z1846 100),(R Z6899 u116 116),(R u100 Z1846 100),(R u100 Z1846 100)⟩,Z2677,Z3854⟩,⟨⟨(R u84 Z947 84),Z5424,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u121 Z2115 121),Z7316,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2961 121),Z4279⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4339,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u117 Z1062 117),Z5488,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2185,(R Z7368 u116 116),Z2185,Z2185⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z308 7),Z4685,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1338 u89 89) u92 92),Z5781,(R (R Z1338 u89 89) u92 92),(R (R Z1338 u89 89) u92 92)⟩,Z2332,Z3382⟩,⟨⟨(R Z517 u12 12),Z5212,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u1 Z1663 1),(R Z6162 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2535 121),Z3670⟩,⟨⟨Z758,Z5366,Z758,Z758⟩,⟨Z1924,Z6942,Z1924,Z1924⟩,(R Z2848 u53 53),Z4059⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4415,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1124 u118 118),Z5553,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2224,Z7460,Z2224,Z2224⟩,(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R u7 Z338 7),Z4932,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5805,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R u126 Z2391 126),Z3449⟩,⟨⟨Z599,Z5271,Z599,Z599⟩,⟨(R u100 Z1740 100),(R Z6713 u68 68),(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R (R Z2608 u116 116) u118 118),Z3735⟩,⟨⟨(R u65 Z849 65),Z5384,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1976 u104 104) u118 118),Z7005,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,Z2868,Z4118⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4566,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1158 71),Z5715,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2245,(R Z7658 u116 116),Z2245,Z2245⟩,Z3245⟩,⟨⟨(R u65 Z418 65),Z4964,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1497 u125 125),Z5830,(R Z1497 u125 125),(R Z1497 u125 125)⟩,Z2433,Z3519⟩,⟨⟨Z663,Z5300,Z663,Z663⟩,⟨(R Z1787 u36 36),Z6886,(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2657,Z3795⟩,⟨⟨(R u84 Z906 84),Z5403,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u71 Z2022 71),(R Z7036 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R Z2928 u104 104) u118 118),Z4246⟩⟩,⟨⟨⟨Z286,Z4623,Z286,Z286⟩,⟨(R u84 Z1220 84),Z5752,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u100 Z2282 100),(R Z3315 u96 96)⟩,⟨⟨Z473,Z5054,Z473,Z473⟩,⟨(R u32 Z1563 32),Z5856,(R u32 Z1563 32),(R u32 Z1563 32)⟩,(R (R Z2475 u46 46) u64 64),Z3596⟩,⟨⟨Z695,Z5322,Z695,Z695⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),Z6911,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,(R u117 Z2758 117),Z3861⟩,⟨⟨Z969,Z5456,Z969,Z969⟩,⟨(R u121 Z2123 121),Z7335,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 (R u121 Z2997 121) 126),Z4291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4359,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,Z5498,Z1076,Z1076⟩,⟨Z2189,(R Z7391 u104 104),Z2189,Z2189⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z315 7),Z4691,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u28 Z1347 28),Z5788,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R Z2342 u125 125),Z3388⟩,⟨⟨(R u76 Z523 76),Z5216,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u65 Z1692 65),Z6510,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u121 (R u117 Z2544 117) 121),Z3691⟩,⟨⟨(R u76 Z795 76),Z5371,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u54 Z1930 54),Z6967,(R u54 Z1930 54),(R u54 Z1930 54)⟩,(R u117 Z2852 117),Z4079⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4523,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1128 u118 118),Z5566,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2232,(R Z7488 u116 116),Z2232,Z2232⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z343 7),Z4941,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1447,Z5810,Z1447,Z1447⟩,Z2402,Z3455⟩,⟨⟨Z631,Z5276,Z631,Z631⟩,⟨(R u100 Z1749 100),(R Z6811 u68 68),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2616,Z3750⟩,⟨⟨Z864,Z5389,Z864,Z864⟩,⟨(R u7 Z1986 7),Z7016,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u54 Z2879 54),Z4194⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4583,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u71 Z1167 71),Z5732,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2270 100),(R Z7794 u116 116),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3255⟩,⟨⟨(R u65 Z431 65),Z5015,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u126 Z1535 126),Z5837,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2441,Z3546⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5305,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1791,Z6890,Z1791,Z1791⟩,(R Z2661 u116 116),Z3823⟩,⟨⟨Z917,Z5409,Z917,Z917⟩,⟨(R Z2053 u36 36),Z7142,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z2945 57),Z4253⟩⟩,⟨⟨⟨Z290,Z4642,Z290,Z290⟩,⟨(R Z1232 u96 96),Z5758,(R Z1232 u96 96),(R Z1232 u96 96)⟩,(R u100 (R u76 Z2286 76) 100),Z3323⟩,⟨⟨(R u76 Z479 76),Z5194,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1594,Z5866,Z1594,Z1594⟩,Z2484,Z3620⟩,⟨⟨Z702,Z5329,Z702,Z702⟩,⟨Z1893,Z6920,Z1893,Z1893⟩,(R (R (R u117 Z2767 117) u118 118) u125 125),Z3866⟩,⟨⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z5464,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z2131,Z7339,Z2131,Z2131⟩,(R u57 Z3020 57),Z4303⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4315,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1044,Z5474,Z1044,Z1044⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z7348 u104 104),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z295 u69 69),Z4655,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1288,Z5768,Z1288,Z1288⟩,(R (R Z2316 u46 46) u61 61),Z3353⟩,⟨⟨Z484,Z5202,Z484,Z484⟩,⟨(R (R Z1604 u79 79) u96 96),(R (R Z6022 u68 68) u116 116),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,Z2503,Z3645⟩,⟨⟨(R u7 Z714 7),Z5335,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1902,(R Z6927 u104 104),Z1902,Z1902⟩,(R u62 (R u54 Z2786 54) 62),Z3882⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4379,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,Z5508,Z1105,Z1105⟩,⟨Z2210,Z7425,Z2210,Z2210⟩,(R u28 Z3091 28)⟩,⟨⟨(R u71 Z322 71),Z4722,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1386,Z5795,Z1386,Z1386⟩,(R u126 Z2377 126),Z3424⟩,⟨⟨(R u76 Z579 76),Z5232,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u65 Z1701 65),(R Z6634 u104 104),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2560,Z3713⟩,⟨⟨Z811,Z5376,Z811,Z811⟩,⟨(R u54 Z1943 54),Z6975,(R u54 Z1943 54),(R u54 Z1943 54)⟩,Z2859,Z4091⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4546,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1139 7),Z5576,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2237,(R Z7630 u116 116),Z2237,Z2237⟩,Z3228⟩,⟨⟨(R (R Z386 u68 68) u104 104),Z4947,(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5818,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,Z2413,Z3498⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z5286,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u100 Z1754 100),(R (R Z6867 u68 68) u116 116),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2632,Z3760⟩,⟨⟨Z895,Z5395,Z895,Z895⟩,⟨(R u7 Z1995 7),(R Z7025 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u54 Z2890 54),Z4218⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4598,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1175 71),Z5741,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u76 Z2275 76),Z7831,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R Z3263 u125 125)⟩,⟨⟨Z460,Z5036,Z460,Z460⟩,⟨(R Z1547 u96 96),Z5845,(R Z1547 u96 96),(R Z1547 u96 96)⟩,(R Z2452 u79 79),Z3566⟩,⟨⟨Z683,Z5313,Z683,Z683⟩,⟨(R u100 Z1799 100),(R Z6896 u104 104),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z2667,Z3835⟩,⟨⟨Z943,Z5417,Z943,Z943⟩,⟨(R u57 Z2095 57),Z7296,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2952 121),Z4271⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4334,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1054,Z5485,Z1054,Z1054⟩,⟨Z2177,(R Z7365 u104 104),Z2177,Z2177⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z304 7),Z4671,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1331,Z5776,Z1331,Z1331⟩,(R Z2321 u61 61),Z3373⟩,⟨⟨Z493,Z5207,Z493,Z493⟩,⟨(R u32 (R u28 Z1623 28) 32),(R Z6082 u104 104),(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,(R u57 Z2509 57),Z3661⟩,⟨⟨(R u7 Z722 7),Z5363,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u117 Z1911 117),Z6934,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u62 (R u54 Z2792 54) 62),Z3955⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4403,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1114,Z5545,Z1114,Z1114⟩,⟨Z2220,(R Z7442 u116 116),Z2220,Z2220⟩,(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4731,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨(R (R Z1390 u89 89) u92 92),Z5800,(R (R Z1390 u89 89) u92 92),(R (R Z1390 u89 89) u92 92)⟩,(R u126 Z2386 126),Z3430⟩,⟨⟨(R (R u76 (R Z596 u68 68) 76) u92 92),Z5262,(R (R u76 (R Z596 u68 68) 76) u92 92),(R (R u76 (R Z596 u68 68) 76) u92 92)⟩,⟨Z1729,(R (R Z6682 u104 104) u116 116),Z1729,Z1729⟩,(R Z2584 u58 58),Z3719⟩,⟨⟨(R u65 Z840 65),Z5381,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1973 u104 104) u118 118),Z6981,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u117 Z2864 117),Z4111⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4555,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1146 7),Z5586,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2241,(R Z7655 u104 104),Z2241,Z2241⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u1 Z398 1),Z4952,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1487,Z5825,Z1487,Z1487⟩,Z2429,Z3505⟩,⟨⟨Z653,Z5295,Z653,Z653⟩,⟨Z1763,(R (R Z6883 u68 68) u116 116),Z1763,Z1763⟩,Z2652,Z3776⟩,⟨⟨(R u84 Z903 84),Z5400,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u71 Z2018 71),(R Z7032 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R Z2925 u104 104) u116 116) u118 118),Z4227⟩⟩,⟨⟨⟨Z267,Z4614,Z267,Z267⟩,⟨(R u84 Z1209 84),Z5746,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R u100 Z2279 100),(R u126 Z3301 126)⟩,⟨⟨(R u76 Z469 76),Z5045,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u32 Z1557 32),Z5852,(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2461,Z3591⟩,⟨⟨Z689,Z5319,Z689,Z689⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z6900,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,(R (R Z2689 u20 20) u36 36),Z3858⟩,⟨⟨(R u84 Z948 84),Z5425,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u121 Z2117 121),Z7320,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R (R u121 (R Z2964 u89 89) 121) u125 125),Z4283⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4343,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u117 Z1064 117),Z5492,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2186,Z7373,Z2186,Z2186⟩,(R u121 Z3056 121)⟩,⟨⟨(R u7 Z309 7),Z4686,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1340 u92 92),Z5782,(R Z1340 u92 92),(R Z1340 u92 92)⟩,Z2334,Z3384⟩,⟨⟨(R Z518 u12 12),Z5213,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u1 Z1666 1),(R Z6394 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u121 (R u117 Z2538 117) 121),Z3675⟩,⟨⟨(R u32 Z774 32),Z5367,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨Z1925,Z6947,Z1925,Z1925⟩,(R Z2849 u53 53),Z4062⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4419,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1125 u118 118),Z5557,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2226,(R Z7472 u116 116),Z2226,Z2226⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z339 7),Z4934,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1398 28),Z5806,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u126 Z2393 126),Z3451⟩,⟨⟨Z609,Z5272,Z609,Z609⟩,⟨(R u100 Z1741 100),(R Z6719 u68 68),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R Z2611 u118 118),Z3737⟩,⟨⟨(R u65 Z853 65),Z5385,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1977,Z7006,Z1977,Z1977⟩,Z2869,Z4119⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4567,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1161 71),Z5717,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2248,(R (R Z7680 u104 104) u116 116),Z2248,Z2248⟩,Z3246⟩,⟨⟨(R u65 Z422 65),Z4973,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1498 u89 89) u125 125),Z5831,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,Z2435,Z3521⟩,⟨⟨(R Z674 u46 46),Z5301,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R Z1788 u36 36),Z6887,(R Z1788 u36 36),(R Z1788 u36 36)⟩,Z2658,Z3799⟩,⟨⟨Z908,Z5405,Z908,Z908⟩,⟨(R u71 Z2023 71),Z7056,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R (R Z2930 u104 104) u116 116) u118 118),Z4247⟩⟩,⟨⟨⟨Z287,Z4627,Z287,Z287⟩,⟨(R u84 Z1221 84),Z5753,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u100 (R u76 Z2283 76) 100),Z3317⟩,⟨⟨Z476,Z5055,Z476,Z476⟩,⟨Z1566,Z5860,Z1566,Z1566⟩,(R (R Z2477 u46 46) u64 64),Z3613⟩,⟨⟨Z699,Z5324,Z699,Z699⟩,⟨(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116),Z6913,(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u116 116)⟩,(R u117 Z2761 117),Z3862⟩,⟨⟨(R u84 Z997 84),Z5458,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u121 Z2125 121),Z7336,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 (R u121 Z2998 121) 126),Z4294⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4362,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,Z5500,Z1077,Z1077⟩,⟨Z2194,Z7392,Z2194,Z2194⟩,(R u121 Z3060 121)⟩,⟨⟨(R u7 Z316 7),Z4699,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u28 Z1349 28),Z5790,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2344 u125 125),Z3390⟩,⟨⟨(R u76 Z529 76),Z5219,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u65 Z1694 65),(R Z6514 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u121 Z2547 121),Z3696⟩,⟨⟨(R u76 Z797 76),Z5372,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1931,Z6968,Z1931,Z1931⟩,(R u117 Z2853 117),Z4082⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4527,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1129,Z5570,Z1129,Z1129⟩,⟨Z2233,Z7602,Z2233,Z2233⟩,(R u126 Z3206 126)⟩,⟨⟨(R u7 Z344 7),Z4942,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1461,Z5814,Z1461,Z1461⟩,Z2403,Z3456⟩,⟨⟨Z632,Z5279,Z632,Z632⟩,⟨(R u100 Z1750 100),(R (R Z6816 u68 68) u116 116),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2619,Z3754⟩,⟨⟨(R Z887 u20 20),Z5390,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1987 7),Z7019,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u54 Z2881 54),Z4195⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4587,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u71 Z1169 71),Z5735,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2271,Z7804,Z2271,Z2271⟩,Z3257⟩,⟨⟨(R Z436 u89 89),Z5019,(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u126 Z1536 126),Z5838,(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2444,Z3547⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5306,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u100 Z1793 100),Z6892,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R Z2662 u116 116),Z3824⟩,⟨⟨(R Z938 u20 20),Z5410,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z2055 u36 36),(R Z7158 u104 104),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z2947 57),Z4254⟩⟩,⟨⟨⟨Z291,Z4643,Z291,Z291⟩,⟨(R u57 Z1239 57),Z5759,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u76 Z2287 76),Z3326⟩,⟨⟨(R u76 Z480 76),Z5197,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1597,Z5868,Z1597,Z1597⟩,Z2487,Z3632⟩,⟨⟨Z703,Z5330,Z703,Z703⟩,⟨(R Z1894 u53 53),Z6921,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125),Z3868⟩,⟨⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),Z5466,(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,⟨Z2136,Z7340,Z2136,Z2136⟩,(R u57 Z3021 57),Z4306⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4327,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1046 u53 53),Z5479,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7349,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R u57 Z3033 57)⟩,⟨⟨(R Z296 u69 69),Z4663,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u28 Z1291 28),Z5771,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R (R Z2318 u46 46) u61 61),Z3355⟩,⟨⟨Z485,Z5203,Z485,Z485⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6030,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R Z2504 u104 104),Z3647⟩,⟨⟨(R u7 Z716 7),Z5337,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u117 Z1903 117),Z6928,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u62 (R u54 Z2787 54) 62),Z3883⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4383,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1107,Z5536,Z1107,Z1107⟩,⟨Z2212,Z7430,Z2212,Z2212⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z328 71),Z4723,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1387,Z5796,Z1387,Z1387⟩,(R u126 Z2380 126),Z3425⟩,⟨⟨(R u76 Z585 76),Z5233,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u65 Z1703 65),(R Z6646 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u54 Z2566 54),Z3715⟩,⟨⟨(R u1 Z814 1),Z5377,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1946 u46 46),Z6976,(R Z1946 u46 46),(R Z1946 u46 46)⟩,Z2860,Z4095⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4547,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1141 7),Z5580,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2238,Z7631,Z2238,Z2238⟩,Z3231⟩,⟨⟨Z387,Z4949,Z387,Z387⟩,⟨Z1475,Z5820,Z1475,Z1475⟩,Z2426,Z3500⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z5289,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1755,(R Z6868 u68 68),Z1755,Z1755⟩,Z2635,Z3762⟩,⟨⟨Z897,Z5396,Z897,Z897⟩,⟨(R u7 Z1996 7),Z7026,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u54 Z2894 54),Z4219⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4599,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,Z5742,Z1182,Z1182⟩,⟨(R u100 Z2276 100),(R Z7845 u104 104),(R u100 Z2276 100),(R u100 Z2276 100)⟩,(R u126 Z3291 126)⟩,⟨⟨(R Z461 u12 12),Z5040,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1553,Z5846,Z1553,Z1553⟩,(R Z2453 u79 79),Z3569⟩,⟨⟨Z684,Z5316,Z684,Z684⟩,⟨Z1805,Z6897,Z1805,Z1805⟩,Z2668,Z3837⟩,⟨⟨(R u84 Z944 84),Z5421,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u57 Z2099 57),Z7298,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u121 Z2955 121),Z4275⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4335,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u117 Z1056 117),Z5486,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2180,Z7366,Z2180,Z2180⟩,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z305 7),Z4675,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1336 u89 89) u92 92),Z5777,(R (R Z1336 u89 89) u92 92),(R (R Z1336 u89 89) u92 92)⟩,Z2325,Z3375⟩,⟨⟨(R Z514 u12 12),Z5208,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z6094 u116 116),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,(R u57 Z2521 57),Z3663⟩,⟨⟨(R u7 Z723 7),Z5364,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u117 Z1914 117),Z6937,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2825,Z3967⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4411,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1116,Z5546,Z1116,Z1116⟩,⟨Z2222,Z7443,Z2222,Z2222⟩,(R Z3120 u92 92)⟩,⟨⟨Z334,Z4922,Z334,Z334⟩,⟨(R (R Z1391 u89 89) u92 92),Z5802,(R (R Z1391 u89 89) u92 92),(R (R Z1391 u89 89) u92 92)⟩,(R u126 Z2388 126),Z3445⟩,⟨⟨(R (R u76 (R Z597 u68 68) 76) u92 92),Z5265,(R (R u76 (R Z597 u68 68) 76) u92 92),(R (R u76 (R Z597 u68 68) 76) u92 92)⟩,⟨(R Z1735 u36 36),(R Z6686 u104 104),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2596,Z3722⟩,⟨⟨(R u65 Z843 65),Z5382,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1974 u104 104) u118 118),Z7002,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u117 Z2865 117),Z4114⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4559,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),Z5711,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2242,Z7656,Z2242,Z2242⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u1 Z402 1),Z4958,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1495 u89 89) u125 125),Z5826,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,Z2430,Z3506⟩,⟨⟨Z654,Z5296,Z654,Z654⟩,⟨Z1765,Z6884,Z1765,Z1765⟩,Z2655,Z3786⟩,⟨⟨(R u84 Z904 84),Z5401,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u71 Z2019 71),(R Z7034 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R Z2926 u116 116) u118 118),Z4235⟩⟩,⟨⟨⟨Z269,Z4615,Z269,Z269⟩,⟨Z1212,Z5750,Z1212,Z1212⟩,Z2280,(R u126 Z3302 126)⟩,⟨⟨(R u76 Z470 76),Z5046,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u32 Z1560 32),Z5854,(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2463,Z3593⟩,⟨⟨Z692,Z5320,Z692,Z692⟩,⟨(R (R u100 (R Z1866 u68 68) 100) u104 104),Z6905,(R (R u100 (R Z1866 u68 68) 100) u104 104),(R (R u100 (R Z1866 u68 68) 100) u104 104)⟩,(R (R Z2691 u20 20) u36 36),Z3859⟩,⟨⟨(R u84 Z950 84),Z5428,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u121 Z2119 121),Z7332,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 (R u121 Z2992 121) 126),Z4286⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4346,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u117 Z1067 117),Z5496,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2187,(R Z7389 u104 104),Z2187,Z2187⟩,(R u121 Z3057 121)⟩,⟨⟨(R u7 Z310 7),Z4687,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1341,Z5786,Z1341,Z1341⟩,Z2336,Z3385⟩,⟨⟨Z519,Z5214,Z519,Z519⟩,⟨(R u1 Z1672 1),(R Z6486 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u121 Z2541 121),Z3689⟩,⟨⟨(R u32 Z778 32),Z5368,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u54 Z1927 54),Z6959,(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z2850,Z4063⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4515,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1126 u118 118),Z5560,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2228,(R (R Z7481 u104 104) u116 116),Z2228,Z2228⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z340 7),Z4935,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5808,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,(R u126 Z2394 126),Z3452⟩,⟨⟨Z615,Z5274,Z615,Z615⟩,⟨Z1743,(R Z6761 u68 68),Z1743,Z1743⟩,(R (R Z2612 u116 116) u118 118),Z3739⟩,⟨⟨(R u65 Z856 65),Z5387,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1981 7),Z7012,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2876,Z4190⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4571,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1163 71),Z5719,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2254,Z7699,Z2254,Z2254⟩,Z3247⟩,⟨⟨(R u65 Z424 65),Z4977,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1499 u89 89) u125 125),Z5835,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,Z2438,Z3524⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5302,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1789 u36 36),Z6888,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z2659,Z3818⟩,⟨⟨Z909,Z5406,Z909,Z909⟩,⟨Z2044,Z7059,Z2044,Z2044⟩,(R u57 Z2940 57),Z4250⟩⟩,⟨⟨⟨Z288,Z4631,Z288,Z288⟩,⟨Z1224,Z5754,Z1224,Z1224⟩,(R u76 Z2284 76),Z3318⟩,⟨⟨(R u76 Z477 76),Z5056,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1590,Z5861,Z1590,Z1590⟩,(R (R Z2478 u46 46) u64 64),Z3615⟩,⟨⟨Z700,Z5325,Z700,Z700⟩,⟨(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116),Z6916,(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116),(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u116 116)⟩,(R u117 Z2764 117),Z3863⟩,⟨⟨(R (R u84 (R Z1017 u68 68) 84) u92 92),Z5461,(R (R u84 (R Z1017 u68 68) 84) u92 92),(R (R u84 (R Z1017 u68 68) 84) u92 92)⟩,⟨(R u121 Z2126 121),Z7337,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3018,Z4295⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4363,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u54 Z1089 54),Z5501,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨Z2196,Z7396,Z2196,Z2196⟩,Z3069⟩,⟨⟨(R u7 Z317 7),Z4702,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1358,Z5791,Z1358,Z1358⟩,(R Z2345 u125 125),Z3412⟩,⟨⟨Z535,Z5220,Z535,Z535⟩,⟨(R u65 Z1695 65),(R Z6526 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2548 121),Z3707⟩,⟨⟨Z799,Z5373,Z799,Z799⟩,⟨(R u54 Z1936 54),Z6970,(R u54 Z1936 54),(R u54 Z1936 54)⟩,(R u117 Z2854 117),Z4083⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4531,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1132 7),Z5572,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2234,Z7615,Z2234,Z2234⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 Z362 71),Z4944,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5815,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,Z2404,Z3458⟩,⟨⟨Z635,Z5280,Z635,Z635⟩,⟨(R u100 Z1751 100),(R Z6817 u68 68),(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2620,Z3756⟩,⟨⟨(R u84 Z891 84),Z5391,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u7 Z1990 7),Z7021,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2884,Z4199⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4591,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u71 Z1171 71),Z5736,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u76 Z2272 76),(R Z7826 u104 104),(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R Z3258 u125 125)⟩,⟨⟨Z440,Z5023,Z440,Z440⟩,⟨(R u126 Z1544 126),Z5840,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2449 u79 79),Z3550⟩,⟨⟨Z679,Z5310,Z679,Z679⟩,⟨(R u100 Z1794 100),Z6893,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R Z2663 u116 116),Z3825⟩,⟨⟨(R Z940 u20 20),Z5411,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2083,Z7177,Z2083,Z2083⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z4255⟩⟩,⟨⟨⟨Z292,Z4647,Z292,Z292⟩,⟨(R u57 Z1242 57),Z5761,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u100 (R u76 Z2288 76) 100),Z3337⟩,⟨⟨(R u76 Z481 76),Z5198,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5872,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,Z2493,Z3633⟩,⟨⟨Z704,Z5332,Z704,Z704⟩,⟨(R Z1897 u53 53),Z6923,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125),Z3875⟩,⟨⟨(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),Z5467,(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116),(R (R (R u84 (R Z1021 u68 68) 84) u92 92) u116 116)⟩,⟨Z2145,(R Z7341 u116 116),Z2145,Z2145⟩,(R u57 Z3029 57),Z4307⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26993 ok26993)
