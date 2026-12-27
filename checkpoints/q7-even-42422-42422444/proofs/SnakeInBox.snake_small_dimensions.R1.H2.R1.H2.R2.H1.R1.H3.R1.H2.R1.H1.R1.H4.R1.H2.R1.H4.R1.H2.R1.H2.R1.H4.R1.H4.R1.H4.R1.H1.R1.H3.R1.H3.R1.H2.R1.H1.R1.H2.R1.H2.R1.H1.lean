import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s41621 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 7453277329477995986980) (lf 57349)) (node (lf 1335331) (lf 963869283418030132) (lf 1335331) (lf 1335331)) (node (lf 46734412161093) (lf 1130511268542185492) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108016365720846502) (lf 7231952413996934955016) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 106507) (lf 102263910383674) (lf 972870983906623530) (lf 106507)) (node (lf 7046897673) (lf 7896125300132025040954) (lf 7046897673) (lf 7046897673)) (node (lf 58829979623499) (lf 1130504672546062372) (lf 58829979623499) (lf 58829979623499)) (node (lf 2040053) (lf 76970511826956) (lf 2040053) (lf 2040053))) (node (node (lf 1543675923) (lf 16644964487) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 131956429389900) (lf 16040452263) (lf 16040452263)) (node (lf 8043744303020015894674) (lf 1130522266074546232) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3326229) (lf 855765297221861396) (lf 3326229) (lf 3326229))) (node (node (lf 118759605059732) (lf 8412535047308448284716) (lf 118759605059732) (lf 118759605059732)) (node (lf 135801968320663) (lf 1130480481410842632) (lf 135801968320663) (lf 135801968320663)) (node (lf 122610245001371) (lf 666607517010395144) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260741) (lf 1071939182069088278) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1204357) (lf 918820095219302428) (lf 90166933454884) (lf 1204357)) (node (lf 3557138469) (lf 136351522308148) (lf 3557138469) (lf 3557138469)) (node (lf 125907571875973) (lf 1130500273559961622) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175177957) (lf 74772159971336) (lf 16175177957) (lf 16175177957))) (node (node (lf 95118293082253) (lf 112157300195339) (lf 101160439038008) (lf 95118293082253)) (node (lf 6862972516324592599178) (lf 1035951072080609338) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 1103478676869480486) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117028512710705334) (lf 7231871351402665394188) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1220629) (lf 7527091322972686172188) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 136354475966548) (lf 12282405043) (lf 12282405043)) (node (lf 48934106488855) (lf 1130525565414785092) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277089) (lf 7231916391796985692180) (lf 3277089) (lf 3277089))) (node (node (lf 120407194837147) (lf 1117004869317263404) (lf 120407194837147) (lf 120407194837147)) (node (lf 1515701) (lf 1130507969201946632) (lf 1515701) (lf 1515701)) (node (lf 122610245099679) (lf 6125012661583527231496) (lf 122610245099679) (lf 122610245099679)) (node (lf 3457357) (lf 7453232287984164061210) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1409359877) (lf 981879286095626284) (lf 828753597881057318) (lf 1409359877)) (node (lf 1026919682631049348) (lf 8412634131997808754742) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 98531217821735768159698950) (lf 1130500273828397082) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957436235982) (lf 6124985642184786214924) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 81605370723245044590002182) (lf 136353804247126) (lf 1071961172301447230) (lf 81605370723245044590002182)) (node (lf 97318390292621) (lf 1117009269242888264) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 1103483075184492586) (lf 5436465223) (lf 5436465223)) (node (lf 7449862207) (lf 855760900383555596) (lf 7449862207) (lf 7449862207))) (node (node (lf 14295408773) (lf 1117004868243521564) (lf 14295408773) (lf 14295408773)) (node (lf 1387139475112755220) (lf 136355549724758) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 48934106603593) (lf 138002266128458) (lf 48934106603593) (lf 48934106603593)) (node (lf 3522861) (lf 693636811356061718) (lf 3522861) (lf 3522861))) (node (node (lf 1279038238836817932) (lf 8486529189186280128556) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1126004372998013082) (lf 1130488178260787212) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15504023779) (lf 6493992579054663139336) (lf 15504023779) (lf 15504023779)) (node (lf 3490135) (lf 91264163037216) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221798021) (lf 963870384875814966) (lf 1071947978162110502) (lf 13221798021)) (node (lf 7046750245) (lf 1035951071812173878) (lf 7046750245) (lf 7046750245)) (node (lf 48933166948361) (lf 138000520839200) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023669) (lf 6051225687487578062860) (lf 2023669) (lf 2023669))) (node (node (lf 1187857) (lf 16644833415) (lf 118754235842630) (lf 1187857)) (node (lf 4228259887) (lf 1035937872572366920) (lf 4228259887) (lf 4228259887)) (node (lf 1513254010252492816) (lf 1103489672657010736) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 3326217) (lf 972854492306014220) (lf 3326217) (lf 3326217))) (node (node (lf 14429708439) (lf 1080990364875931676) (lf 14429708439) (lf 14429708439)) (node (lf 65424633159703) (lf 136354744500324) (lf 65424633159703) (lf 65424633159703)) (node (lf 15101272277) (lf 630578716770140168) (lf 15101272277) (lf 15101272277)) (node (lf 3227961) (lf 8191183113528157863958) (lf 3227961) (lf 3227961))) (node (node (lf 4228112407) (lf 1008916279773954100) (lf 4228112407) (lf 4228112407)) (node (lf 1556664) (lf 1130525561656688652) (lf 1556664) (lf 1556664)) (node (lf 1099004218327990436) (lf 8191102041038283653128) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3506533) (lf 111056043720736) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548869) (lf 3539315) (lf 828752496758816804) (lf 548869)) (node (lf 11208532131) (lf 1117012566435643444) (lf 11208532131) (lf 11208532131)) (node (lf 97926090784102505085681668) (lf 137998642053140) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1108016365720846502) (lf 828737105206640648) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1155211) (lf 136351925231674) (lf 855780691592855600) (lf 1155211)) (node (lf 58827026571307) (lf 954865382698156090) (lf 58827026571307) (lf 58827026571307)) (node (lf 99740291233317385855918090) (lf 134701180829732) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974951) (lf 6272631652368769122316) (lf 974951) (lf 974951))) (node (node (lf 1812127763) (lf 7379472334386467536924) (lf 1812127763) (lf 1812127763)) (node (lf 11879702701) (lf 1117018065604477004) (lf 11879702701) (lf 11879702701)) (node (lf 1531272257522515988) (lf 1130511271360757822) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3277079) (lf 972858889278324756) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 8043618180232095678508) (lf 1269787) (lf 1269787)) (node (lf 9076626847213796245654) (lf 1130488177992351752) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1126021967331803290) (lf 6124994647185017716744) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227975) (lf 855768595756744730) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204359) (lf 136349911932956) (lf 765703203097755686) (lf 1204359)) (node (lf 99517413499043) (lf 1008908583326662710) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412670172896167502018) (lf 137998776188950) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676909) (lf 8191264170624869285896) (lf 15906676909) (lf 15906676909))) (node (node (lf 112710479093893) (lf 136353133191244) (lf 909828286778523704) (lf 112710479093893)) (node (lf 837765199679471754) (lf 1117018064396517434) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1495237412451287052) (lf 1130507971215212582) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1121531563521802424) (lf 8781397853597086302220) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10182981046450943836164) (lf 837755299711893532) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550856883) (lf 136355549708372) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748119) (lf 138002265882694) (lf 119311441748119) (lf 119311441748119)) (node (lf 3260711) (lf 855765298430066708) (lf 3260711) (lf 3260711))) (node (node (lf 120409073868947) (lf 1008923975818592300) (lf 120409073868947) (lf 120409073868947)) (node (lf 1531963) (lf 137997836664840) (lf 1531963) (lf 1531963)) (node (lf 1008928926708908190) (lf 693629114103578632) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211601) (lf 7231889373497756303386) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483134469) (lf 131952938418187) (lf 909818389160575014) (lf 2483134469)) (node (lf 6912663591) (lf 1008922876978036790) (lf 6912663591) (lf 6912663591)) (node (lf 57729259987013) (lf 137999044624410) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080995317645164718) (lf 7010429357724455305228) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1433745) (lf 1035947770391609434) (lf 909834883848290372) (lf 1433745)) (node (lf 97318390243469) (lf 963880278534307912) (lf 97318390243469) (lf 97318390243469)) (node (lf 6375989323) (lf 1130511270018580522) (lf 6375989323) (lf 6375989323)) (node (lf 3195139) (lf 8781532961585907662860) (lf 3195139) (lf 3195139))) (node (node (lf 117110136348821) (lf 1008923974744850460) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098979476296319140) (lf 131956429504602) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123709622509781) (lf 16442523728) (lf 123709622509781) (lf 123709622509781)) (node (lf 3309873) (lf 855766396733489174) (lf 3309873) (lf 3309873))) (node (node (lf 10537353364) (lf 136350985437228) (lf 10537353364) (lf 10537353364)) (node (lf 34638576148527) (lf 1130494775330652172) (lf 34638576148527) (lf 34638576148527)) (node (lf 15504007331) (lf 7453223270889304653832) (lf 15504007331) (lf 15504007331)) (node (lf 3359067) (lf 828755793682972704) (lf 3359067) (lf 3359067)))) (node (node (node (lf 319495) (lf 100064887128118) (lf 828755795293700138) (lf 319495)) (node (lf 3825524745) (lf 1117018064128081974) (lf 3825524745) (lf 3825524745)) (node (lf 57729796874249) (lf 138002265882656) (lf 57729796874249) (lf 57729796874249)) (node (lf 2007219) (lf 7010456379322219577356) (lf 2007219) (lf 2007219))) (node (node (lf 5435957261) (lf 125351439925259) (lf 111057654382666) (lf 5435957261)) (node (lf 7449468971) (lf 136352864485448) (lf 7449468971) (lf 7449468971)) (node (lf 5704933395) (lf 134701986218032) (lf 5704933395) (lf 5704933395)) (node (lf 3260685) (lf 6051225691885624573972) (lf 3260685) (lf 3260685))) (node (node (lf 10134659209) (lf 6862999537914772619308) (lf 10134659209) (lf 10134659209)) (node (lf 93696104730988573316399126) (lf 16107962474) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 136904298930377) (lf 7010393326728413020168) (lf 136904298930377) (lf 136904298930377)) (node (lf 3440955) (lf 855766399552307222) (lf 3440955) (lf 3440955))) (node (node (lf 12819095707) (lf 1117002670830846004) (lf 12819095707) (lf 12819095707)) (node (lf 1597507) (lf 1130485979774369812) (lf 1597507) (lf 1597507)) (node (lf 61029942616135) (lf 6789167505832317108232) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457383) (lf 130849266532384) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 286731) (lf 3219847) (lf 7453367401470543560740) (lf 286731)) (node (lf 11476983971) (lf 131956429193268) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853827) (lf 137998642249748) (lf 117111478853827) (lf 117111478853827)) (node (lf 7047258185) (lf 8191210127429340741640) (lf 7047258185) (lf 7047258185))) (node (node (lf 1155085) (lf 1026930675532202056) (lf 909823888732012592) (lf 1155085)) (node (lf 90067113590792198824411146) (lf 963872581952913466) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 120410282221763) (lf 137999715794980) (lf 120410282221763) (lf 120410282221763)) (node (lf 7986798647) (lf 7453223273088327909388) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 8486276978811053899804) (lf 12013707411) (lf 12013707411)) (node (lf 16174686381) (lf 1008923978502946900) (lf 16174686381) (lf 16174686381)) (node (lf 1098997070630109380) (lf 1130522266477199422) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3244315) (lf 6789140490831622602772) (lf 3244315) (lf 3244315))) (node (node (lf 50031738724379) (lf 7896107278036934131756) (lf 50031738724379) (lf 50031738724379)) (node (lf 3825655861) (lf 1103473177297993736) (lf 3825655861) (lf 3825655861)) (node (lf 6376087639) (lf 7231799291609604079624) (lf 6376087639) (lf 6376087639)) (node (lf 3457353) (lf 972862187813208090) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335435) (lf 810742499986800684) (lf 792724800862027814) (lf 1335435)) (node (lf 125906229502117) (lf 7527172402059630149686) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 1130525562327777302) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449960551) (lf 8191327221019652587528) (lf 7449960551) (lf 7449960551))) (node (node (lf 7526974222789667537028) (lf 136353670029396) (lf 999900279326097464) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 131953878450234) (lf 24741897609229) (lf 24741897609229)) (node (lf 130305886822541) (lf 1130514568285077542) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056379) (lf 765688909446594572) (lf 2056379) (lf 2056379))) (node (node (lf 14295408787) (lf 8486403079600620503068) (lf 14295408787) (lf 14295408787)) (node (lf 12550824083) (lf 1026943874704900182) (lf 12550824083) (lf 12550824083)) (node (lf 135804653068439) (lf 138003608223814) (lf 135804653068439) (lf 135804653068439)) (node (lf 3162411) (lf 909808493958610964) (lf 3162411) (lf 3162411))) (node (node (lf 8043618171440365453450) (lf 8486484153190006341676) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1414164371814563866) (lf 1130522262853320712) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15101313240) (lf 747672307484590088) (lf 15101313240) (lf 15101313240)) (node (lf 3375445) (lf 84667764621338) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000343173) (lf 918833285130780683) (lf 8191264187117543702566) (lf 10000343173)) (node (lf 819750800901554310) (lf 963870382929657910) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453641) (lf 1130525562596212762) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507124990128) (lf 666609716033650700) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1695883) (lf 136354072313863) (lf 111056043720774) (lf 1695883)) (node (lf 792728653582860428) (lf 1026943873765376072) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449862223) (lf 134701583564842) (lf 7449862223) (lf 7449862223)) (node (lf 3285391) (lf 1071933684510670860) (lf 3285391) (lf 3285391))) (node (node (lf 10256632915856606773254) (lf 1117012564825030684) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1499191) (lf 1080990369036681306) (lf 1499191) (lf 1499191)) (node (lf 123709622509769) (lf 138003205652568) (lf 123709622509769) (lf 123709622509769)) (node (lf 3424565) (lf 6789140491931134230550) (lf 3424565) (lf 3424565))) (node (node (lf 1302559) (lf 819754095341912116) (lf 1302559) (lf 1302559)) (node (lf 12819325111) (lf 1130504670935449612) (lf 12819325111) (lf 12819325111)) (node (lf 1603338648727339044) (lf 6494001586253917896712) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3211615) (lf 101162049536032) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1368199) (lf 900822189384204346) (lf 855777393057972266) (lf 1368199)) (node (lf 3288637449) (lf 131953610014774) (lf 3288637449) (lf 3288637449)) (node (lf 14497161412) (lf 16442523680) (lf 14497161412) (lf 14497161412)) (node (lf 2023603) (lf 693631313797922828) (lf 2023603) (lf 2023603))) (node (node (lf 3288604689) (lf 136354743804004) (lf 118754235842640) (lf 3288604689)) (node (lf 11879702699) (lf 1117009269511323724) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 1130525564072607792) (lf 14698586323) (lf 14698586323)) (node (lf 3211535) (lf 7231817312605183361044) (lf 3211535) (lf 3211535))) (node (node (lf 14563860617) (lf 1008905284120641580) (lf 14563860617) (lf 14563860617)) (node (lf 101717107859607) (lf 1117019166726733924) (lf 101717107859607) (lf 101717107859607)) (node (lf 9150593986187843240136) (lf 630578721601978376) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3244351) (lf 999881586957139990) (lf 3244351) (lf 3244351))) (node (node (lf 14966841503) (lf 8486421107193269551156) (lf 14966841503) (lf 14966841503)) (node (lf 13624713411) (lf 1130493676355878932) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 7453250292487068925960) (lf 61029808136231) (lf 61029808136231)) (node (lf 3441003) (lf 7453232293481722200100) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548899) (lf 3539327) (lf 8781532974780047196196) (lf 548899)) (node (lf 15235113123) (lf 1117018063993864244) (lf 15235113123) (lf 15235113123)) (node (lf 117111747322053) (lf 1103472078725873686) (lf 117111747322053) (lf 117111747322053)) (node (lf 1630363545429098538) (lf 882780299124572168) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 81000833945388945089052676) (lf 136352864723016) (lf 999895881279586352) (lf 81000833945388945089052676)) (node (lf 96218878664867) (lf 8486484160886587736122) (lf 96218878664867) (lf 96218878664867)) (node (lf 981896882577490058) (lf 134701181108260) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 16712130743) (lf 6272640659568023879692) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161207443) (lf 1008905283046899740) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 1026943874570682452) (lf 1466419) (lf 1466419)) (node (lf 1098997070629994644) (lf 134703328313412) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3522845) (lf 6789149498030877360148) (lf 3522845) (lf 3522845))) (node (node (lf 85232590831888008332066826) (lf 1117002670293975084) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136901614297269) (lf 1103478674856214536) (lf 136901614297269) (lf 136901614297269)) (node (lf 123710025195679) (lf 7969669054559328321544) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260747) (lf 6272631660065350516762) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1597603) (lf 837764092583575559) (lf 7453313359374526644262) (lf 1597603)) (node (lf 1026919682631049378) (lf 8486403093894271664182) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 56630687899719) (lf 137999044313114) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927759) (lf 5534689831825006821388) (lf 7449927759) (lf 7449927759))) (node (node (lf 253969) (lf 123159664713814) (lf 909831583702794302) (lf 253969)) (node (lf 1351106279510458380) (lf 8486421118188385828936) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 1062962225558880396) (lf 134701315325990) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 974943) (lf 8191183108030599725068) (lf 974943) (lf 974943))) (node (node (lf 10537312389) (lf 1008918477186629660) (lf 10537312389) (lf 10537312389)) (node (lf 1387139475112869924) (lf 136354475982934) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1108004270019068054) (lf 134703731048522) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3375405) (lf 1071938082557460500) (lf 3375405) (lf 3375405))) (node (node (lf 18143888236557) (lf 1035951071141085228) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 1130534357481406472) (lf 105015911211163) (lf 105015911211163)) (node (lf 1859683) (lf 74772159660040) (lf 1859683) (lf 1859683)) (node (lf 3539285) (lf 972862188887408666) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074117765) (lf 131953475354635) (lf 1071947978161913894) (lf 11074117765)) (node (lf 8486322024707295297670) (lf 981884781439172662) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933703852101) (lf 134701180551200) (lf 48933703852101) (lf 48933703852101)) (node (lf 811091) (lf 8781316788803793485836) (lf 811091) (lf 811091))) (node (node (lf 1433759) (lf 126458870685798) (lf 118753162035270) (lf 1433759)) (node (lf 1062946280693858444) (lf 136354475868232) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130856783569098) (lf 138000118644778) (lf 130856783569098) (lf 130856783569098)) (node (lf 3178761) (lf 909804097522712588) (lf 3178761) (lf 3178761))) (node (node (lf 84023517546408279781031942) (lf 131956428996636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638307680295) (lf 136355549757530) (lf 34638307680295) (lf 34638307680295)) (node (lf 14564384969) (lf 138004682096744) (lf 14564384969) (lf 14564384969)) (node (lf 3359031) (lf 765694407004733462) (lf 3359031) (lf 3359031))) (node (node (lf 6375612447) (lf 1116994974249336884) (lf 6375612447) (lf 6375612447)) (node (lf 12819292319) (lf 1130514566540247052) (lf 12819292319) (lf 12819292319)) (node (lf 125909316706469) (lf 747672309632122888) (lf 125909316706469) (lf 125909316706469)) (node (lf 3375461) (lf 107757508788256) (lf 3375461) (lf 3375461)))) (node (node (node (lf 13490004101) (lf 1026922976333217799) (lf 93465468256298) (lf 13490004101)) (node (lf 7046733833) (lf 8043681238323460374586) (lf 7046733833) (lf 7046733833)) (node (lf 14497161352) (lf 1130496975964553252) (lf 14497161352) (lf 14497161352)) (node (lf 1859795) (lf 747674506507845644) (lf 1859795) (lf 1859795))) (node (node (lf 11879456909) (lf 136354878021734) (lf 1071975465952804952) (lf 11879456909)) (node (lf 11745452199) (lf 1117012568046256204) (lf 11745452199) (lf 11745452199)) (node (lf 14430134467) (lf 1130507972423172152) (lf 14430134467) (lf 14430134467)) (node (lf 3326223) (lf 8781343814799604269076) (lf 3326223) (lf 3326223))) (node (node (lf 14564139157) (lf 1116991675177533484) (lf 14564139157) (lf 14564139157)) (node (lf 100617327796375) (lf 136354877751398) (lf 100617327796375) (lf 100617327796375)) (node (lf 1558297154224275482) (lf 6051198663690790535176) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3547567) (lf 909809595080851478) (lf 3547567) (lf 3547567))) (node (node (lf 158331889238044) (lf 8412670159695316156468) (lf 158331889238044) (lf 158331889238044)) (node (lf 15235375299) (lf 1103478675661520916) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118569510) (lf 6789194527430081380360) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3285391) (lf 6789167521225479897124) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 90117) (lf 3424627) (lf 792723701350400036) (lf 90117)) (node (lf 2885984291) (lf 1117010367412355124) (lf 2885984291) (lf 2885984291)) (node (lf 55530505183301) (lf 137998641971220) (lf 55530505183301) (lf 55530505183301)) (node (lf 130857387704486) (lf 828737102924939272) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 221195) (lf 131953878056971) (lf 93465468338218) (lf 221195)) (node (lf 10920940896786177097736) (lf 8486421110491804434490) (lf 10920940896786177097736) (lf 10920940896786177097736)) (node (lf 58829979639883) (lf 1103486373316771876) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007269) (lf 76971182915596) (lf 2007269) (lf 2007269))) (node (node (lf 1812111379) (lf 16644964363) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 136354475901004) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 1130525564609478712) (lf 1744981) (lf 1744981)) (node (lf 3162391) (lf 882786895388737556) (lf 3162391) (lf 3162391))) (node (node (lf 972878684649324680) (lf 8486322023603420708908) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 7010591510958326464662) (lf 1103463281693196296) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 666607518621007880) (lf 120410684874907) (lf 120410684874907)) (node (lf 3342661) (lf 738675003700281370) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1335429) (lf 981870490002604060) (lf 999889284209819684) (lf 1335429)) (node (lf 6778363941) (lf 136355549446196) (lf 6778363941) (lf 6778363941)) (node (lf 125908377247941) (lf 1130504671606538262) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177933) (lf 972852292208869384) (lf 16175177933) (lf 16175177933))) (node (node (lf 112710479126669) (lf 131955086163979) (lf 999900278654812216) (lf 112710479126669)) (node (lf 783720904639398026) (lf 123157785428026) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 42336231399437) (lf 1130500274633703462) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905775325369) (lf 747674508655378444) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 46732801187861) (lf 819740901202378780) (lf 46732801187861) (lf 46732801187861)) (node (lf 12550840499) (lf 1117018066141347924) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 134703328591940) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293473) (lf 792714903646765076) (lf 3293473) (lf 3293473))) (node (node (lf 120407060603027) (lf 1008922876306948140) (lf 120407060603027) (lf 120407060603027)) (node (lf 16711622837) (lf 1103489669972656136) (lf 16711622837) (lf 16711622837)) (node (lf 1008928926708973774) (lf 6272586614173472079880) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3490125) (lf 747682205907861530) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483101701) (lf 123156845395979) (lf 8781478932684030279718) (lf 2483101701)) (node (lf 1368103) (lf 8486421108292781178934) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1130504671874973722) (lf 1646665) (lf 1646665)) (node (lf 131957436235950) (lf 6272559594774731063308) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1187979) (lf 136353804279894) (lf 972881980096708670) (lf 1187979)) (node (lf 95119232770189) (lf 1008923977697640520) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 1130504672948715562) (lf 6376005711) (lf 6376005711)) (node (lf 1720439936224313406) (lf 882782497476739084) (lf 1720439936224313406) (lf 1720439936224313406))) (node (node (lf 14295670933) (lf 1008922875233206300) (lf 14295670933) (lf 14295670933)) (node (lf 101716973740197) (lf 1026943874973335642) (lf 101716973740197) (lf 101716973740197)) (node (lf 1549287205854937160) (lf 1130534361910591562) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3178801) (lf 8191048005539336503318) (lf 3178801) (lf 3178801))) (node (node (lf 1279039888305586188) (lf 1117018063456993324) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1126002723126591642) (lf 137998104789004) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15369789635) (lf 6789140484234552836104) (lf 15369789635) (lf 15369789635)) (node (lf 3227993) (lf 909818389160312864) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1105927) (lf 123157517230134) (lf 7453277332776530870314) (lf 1105927)) (node (lf 3825606695) (lf 123157516992566) (lf 3825606695) (lf 3825606695)) (node (lf 57729259970569) (lf 138001057775648) (lf 57729259970569) (lf 57729259970569)) (node (lf 2056437) (lf 6125012663782550487052) (lf 2056437) (lf 2056437))) (node (node (lf 1140957193) (lf 16644833291) (lf 122052770775110) (lf 1140957193)) (node (lf 7449485359) (lf 1080990367828721736) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 1130511270421233712) (lf 1728595) (lf 1728595)) (node (lf 3178765) (lf 1071933684510949388) (lf 3178765) (lf 3178765))) (node (node (lf 14429905047) (lf 1117019161894895644) (lf 14429905047) (lf 14429905047)) (node (lf 93696104730989123407855654) (lf 126458870448230) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136903762026697) (lf 6124949611188743929864) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277113) (lf 828744801788035094) (lf 3277113) (lf 3277113))) (node (node (lf 6375596055) (lf 8412616116499787612212) (lf 6375596055) (lf 6375596055)) (node (lf 1556656) (lf 134699570495500) (lf 1556656) (lf 1556656)) (node (lf 9003074083391570215076) (lf 747672311913824264) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539301) (lf 118753162035232) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 155655) (lf 3252619) (lf 828752498369429540) (lf 155655)) (node (lf 11476967587) (lf 1026943872423198772) (lf 11476967587) (lf 11476967587)) (node (lf 97926681079912863791333380) (lf 1103500665894404116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498697) (lf 8781478916191355863048) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1269899) (lf 918844284475113544) (lf 882802290967740464) (lf 1269899)) (node (lf 58827831877675) (lf 1117009268303364154) (lf 58827831877675) (lf 58827831877675)) (node (lf 99740291233317385788735498) (lf 137999715713060) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974935) (lf 6789140486433576091660) (lf 974935) (lf 974935))) (node (node (lf 3422740499) (lf 8043555121041219354652) (lf 3422740499) (lf 3422740499)) (node (lf 132503030849709) (lf 1117019165116121164) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531270608053633044) (lf 138001460543550) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3326231) (lf 1071938082556870676) (lf 3326231) (lf 3326231))) (node (node (lf 32437673631771) (lf 837764095804915756) (lf 32437673631771) (lf 32437673631771)) (node (lf 9076653869361651826838) (lf 137997836353544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1126020317460381850) (lf 6272568599774962565128) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3260743) (lf 882790193923620890) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335431) (lf 136349911056395) (lf 6789194543922755797030) (lf 1335431)) (node (lf 125905692565667) (lf 8486340043499488362550) (lf 125905692565667) (lf 125905692565667)) (node (lf 7822338331541218279556) (lf 1130514567211335702) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906480301) (lf 909801898499457032) (lf 15906480301) (lf 15906480301))) (node (node (lf 112711552835717) (lf 123159530078219) (lf 101162049732664) (lf 112711552835717)) (node (lf 1417261) (lf 1035930175990972474) (lf 1417261) (lf 1417261)) (node (lf 130305886871749) (lf 1103489671985922086) (lf 130305886871749) (lf 130305886871749)) (node (lf 1121531563521802424) (lf 6789167508031340363788) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10182981059645083369476) (lf 1116994972638724124) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12282388643) (lf 1008926177660452950) (lf 12282388643) (lf 12282388643)) (node (lf 135804653084887) (lf 16442327110) (lf 135804653084887) (lf 135804653084887)) (node (lf 3309863) (lf 855765300040679444) (lf 3309863) (lf 3309863))) (node (node (lf 6862900449933387776138) (lf 8412679162496524402732) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576050203) (lf 1130514566271811592) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926440472734) (lf 7453178234893030866952) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3244369) (lf 765696606027989018) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 136350985674796) (lf 91264834388006) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 1117009268034928694) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 40136939708425) (lf 1130514567479771162) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407076245678) (lf 7231790286609372577804) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695889) (lf 119853881704459) (lf 107759119499332) (lf 1695889)) (node (lf 130304007577765) (lf 1080981571735568456) (lf 130304007577765) (lf 130304007577765)) (node (lf 7449731147) (lf 134701583482922) (lf 7449731147) (lf 7449731147)) (node (lf 3219847) (lf 909804095509413900) (lf 3219847) (lf 3219847))) (node (node (lf 117110136283269) (lf 1117010365801742364) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098979476296319124) (lf 136354476015706) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311441764553) (lf 16845176912) (lf 119311441764553) (lf 119311441764553)) (node (lf 3326257) (lf 82468741054486) (lf 3326257) (lf 3326257))) (node (node (lf 10537353356) (lf 136355549380652) (lf 10537353356) (lf 10537353356)) (node (lf 4228341815) (lf 1130496974353940492) (lf 4228341815) (lf 4228341815)) (node (lf 1876069) (lf 738665111048454152) (lf 1876069) (lf 1876069)) (node (lf 3440987) (lf 93463857414176) (lf 3440987) (lf 3440987)))) (node (node (node (lf 581639) (lf 136351656763446) (lf 8191183124523274141738) (lf 581639)) (node (lf 7046897703) (lf 1035927976967716918) (lf 7046897703) (lf 7046897703)) (node (lf 57730333745161) (lf 16844980256) (lf 57730333745161) (lf 57730333745161)) (node (lf 2056439) (lf 7231817308207136849932) (lf 2056439) (lf 2056439))) (node (node (lf 2214731785) (lf 131956696973323) (lf 972888577166475338) (lf 2214731785)) (node (lf 4228243495) (lf 136355549610056) (lf 4228243495) (lf 4228243495)) (node (lf 6107619411) (lf 138000521101360) (lf 6107619411) (lf 6107619411)) (node (lf 3293453) (lf 6125012668180596998164) (lf 3293453) (lf 3293453))) (node (node (lf 12416376981) (lf 7379508371979579588652) (lf 12416376981) (lf 12416376981)) (node (lf 101717107957927) (lf 16644833386) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101272265) (lf 630578719320277000) (lf 15101272265) (lf 15101272265)) (node (lf 3473723) (lf 882787995034877974) (lf 3473723) (lf 3473723))) (node (node (lf 14966579355) (lf 7822338320538517733428) (lf 14966579355) (lf 14966579355)) (node (lf 4765294659) (lf 1130488178797658132) (lf 4765294659) (lf 4765294659)) (node (lf 61029942616103) (lf 7010528434717234380808) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260777) (lf 6494001601647080685604) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 548875) (lf 3416479) (lf 7969876235535350530084) (lf 548875)) (node (lf 12013854883) (lf 136354475704372) (lf 12013854883) (lf 12013854883)) (node (lf 125907571876035) (lf 1130534358286712852) (lf 125907571876035) (lf 125907571876035)) (node (lf 1621353597059760200) (lf 8781505937789120135176) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 42333143965709) (lf 1035937874786959432) (lf 972874282441506864) (lf 42333143965709)) (node (lf 90068884478223274941366282) (lf 1117010367815008314) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8043708269824413548682) (lf 1103500666968145956) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7986667575) (lf 8191093036038052151308) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 1116987276057215004) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833297) (lf 1117010369559838804) (lf 132503030833297) (lf 132503030833297)) (node (lf 1098997070630109332) (lf 1130525565012131902) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3277083) (lf 7231862348601457147924) (lf 3277083) (lf 3277083))) (node (node (lf 50031738740763) (lf 1008916279237083180) (lf 50031738740763) (lf 50031738740763)) (node (lf 171527639580724) (lf 1130494775062216712) (lf 171527639580724) (lf 171527639580724)) (node (lf 12913148743045081579550) (lf 675614715594063880) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162443) (lf 84669374922778) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597579) (lf 810742494416699403) (lf 7010591501604692099110) (lf 1597579)) (node (lf 125905692565637) (lf 7896107283534492270646) (lf 125905692565637) (lf 125905692565637)) (node (lf 8412670172896167501956) (lf 134700241584150) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61030076833871) (lf 972852293282758664) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 7527046280383705464964) (lf 136353669611531) (lf 1071957873766760504) (lf 7527046280383705464964)) (node (lf 26941055082509) (lf 136351924961338) (lf 26941055082509) (lf 26941055082509)) (node (lf 129756131049668) (lf 137999850012710) (lf 129756131049668) (lf 129756131049668)) (node (lf 2056429) (lf 7453277316283856453644) (lf 2056429) (lf 2056429))) (node (node (lf 99516339626131) (lf 1117002669220233244) (lf 99516339626131) (lf 99516339626131)) (node (lf 6863008549520194945170) (lf 1035951073959657558) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1108007568621101266) (lf 16442523718) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3195179) (lf 972858889278717972) (lf 3195179) (lf 3195179))) (node (node (lf 8043618172539877081226) (lf 981879283881033772) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1414162721943142426) (lf 1130525561388253192) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1843422) (lf 828737101985218568) (lf 1843422) (lf 1843422)) (node (lf 3424597) (lf 84669375234074) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074084997) (lf 1026919677798285323) (lf 909818391173873702) (lf 11074084997)) (node (lf 1035923583015338118) (lf 1117010367546572854) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745223) (lf 134700510019610) (lf 57730333745223) (lf 57730333745223)) (node (lf 132507124990128) (lf 7969660049559096819724) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1302663) (lf 136354072313867) (lf 999910174259494982) (lf 1302663)) (node (lf 1062946280693907620) (lf 1035951073020133448) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972619) (lf 138000118448170) (lf 14966972619) (lf 14966972619)) (node (lf 3318163) (lf 909804095912099852) (lf 3318163) (lf 3318163))) (node (node (lf 10256777031044682629126) (lf 1026943870812586012) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638441930791) (lf 1117019166055645274) (lf 34638441930791) (lf 34638441930791)) (node (lf 136904298930391) (lf 134705073422430) (lf 136904298930391) (lf 136904298930391)) (node (lf 3473717) (lf 6789149499130388987926) (lf 3473717) (lf 3473717))) (node (node (lf 2214846491) (lf 1116992775226048564) (lf 2214846491) (lf 2214846491)) (node (lf 12819325103) (lf 1130507969470382092) (lf 12819325103) (lf 12819325103)) (node (lf 13134550210374361710628) (lf 6789149491433807593480) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3277151) (lf 104458973855776) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1122313) (lf 981886982677020730) (lf 882798992432857130) (lf 1122313)) (node (lf 7046832165) (lf 136351656525878) (lf 7046832165) (lf 7046832165)) (node (lf 118760746287240) (lf 16845176864) (lf 118760746287240) (lf 118760746287240)) (node (lf 2056419) (lf 7969687071156861091852) (lf 2056419) (lf 2056419))) (node (node (lf 5436088337) (lf 126453166194790) (lf 122052770775120) (lf 5436088337)) (node (lf 11879702695) (lf 8412679180088710447180) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 134701986414640) (lf 14295916739) (lf 14295916739)) (node (lf 3244303) (lf 693635711173345300) (lf 3244303) (lf 3244303))) (node (node (lf 14564139159) (lf 8412526040109193527340) (lf 14564139159) (lf 14564139159)) (node (lf 135802102669479) (lf 136354743533668) (lf 135802102669479) (lf 135802102669479)) (node (lf 1794139) (lf 5534689829625983565832) (lf 1794139) (lf 1794139)) (node (lf 3277119) (lf 82470351978518) (lf 3277119) (lf 3277119))) (node (node (lf 999903581552459926) (lf 918833287144243252) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 14161584323) (lf 1103473178103300116) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563847118798918) (lf 8191120055436793167880) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457387) (lf 8191102056431446442020) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16644104203) (lf 90165322760228) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 1035926877456089140) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125907840344261) (lf 1130493676490096662) (lf 125907840344261) (lf 125907840344261)) (node (lf 1630363545428901930) (lf 7969876220142187741192) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 81000834017446539126980612) (lf 136352864755784) (lf 882806686732550200) (lf 81000834017446539126980612)) (node (lf 102816082665643) (lf 981886980462428218) (lf 102816082665643) (lf 102816082665643)) (node (lf 981897982089117834) (lf 137999715991588) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577781975) (lf 6494001588452941152268) (lf 16577781975) (lf 16577781975))) (node (node (lf 12013756563) (lf 8412526031313100505116) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 1035951073825439828) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 138001863196740) (lf 1761367) (lf 1761367)) (node (lf 3178785) (lf 7231889370199221420052) (lf 3178785) (lf 3178785))) (node (node (lf 85232590957989897477251082) (lf 1008918478260371500) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1515703) (lf 1130500272620437512) (lf 1515703) (lf 1515703)) (node (lf 123710025162959) (lf 8191029983444245594120) (lf 123710025162959) (lf 123710025162959)) (node (lf 3342667) (lf 6272640667264605274138) (lf 3342667) (lf 3342667)))) (node (node (node (lf 7158066364012550996100) (lf 837764092583575563) (lf 828753596270444582) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 900819988146356278) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98530627489893313900199942) (lf 1130493676758532122) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13503516619794991923246) (lf 5682263784414951669772) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 385041) (lf 123159664312331) (lf 909831585313407038) (lf 385041)) (node (lf 1351104630041640972) (lf 1117004871196311624) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 129756131000460) (lf 137999850209318) (lf 129756131000460) (lf 129756131000460)) (node (lf 909407) (lf 828739304229896204) (lf 909407) (lf 909407))) (node (node (lf 12147990677) (lf 8412634117704157593628) (lf 12147990677) (lf 12147990677)) (node (lf 1387139475112869908) (lf 1117018066275565654) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 1108007568621101206) (lf 138002265931850) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3440941) (lf 693636808134836246) (lf 3440941) (lf 3440941))) (node (node (lf 15944730714125) (lf 123156845903916) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 1103463281961631756) (lf 102816351084699) (lf 102816351084699)) (node (lf 6913040483) (lf 999873890375434248) (lf 6913040483) (lf 6913040483)) (node (lf 3359063) (lf 747687700647411744) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221601413) (lf 136351522545716) (lf 8191327237512327004198) (lf 13221601413)) (node (lf 3288653861) (lf 1080983769550897206) (lf 3288653861) (lf 3288653861)) (node (lf 57729796874309) (lf 137999715434528) (lf 57729796874309) (lf 57729796874309)) (node (lf 811059) (lf 675616915288408076) (lf 811059) (lf 811059))) (node (node (lf 1695903) (lf 126458870415371) (lf 6979977286) (lf 1695903)) (node (lf 1433647) (lf 8486529204579442917448) (lf 1433647) (lf 1433647)) (node (lf 12396576851988690042896) (lf 1130534359763107882) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3211529) (lf 8781559983183671934988) (lf 3211529) (lf 3211529))) (node (node (lf 12282159251) (lf 136354475507740) (lf 12282159251) (lf 12282159251)) (node (lf 30239992635415) (lf 1035953273654001764) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885015) (lf 5460866824533992112136) (lf 16711885015) (lf 16711885015)) (node (lf 3408183) (lf 792716003158392854) (lf 3408183) (lf 3408183))) (node (node (lf 2080595991) (lf 7527172400960118521908) (lf 2080595991) (lf 2080595991)) (node (lf 860289795624386718) (lf 137998105182220) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 130307497435301) (lf 7453232278088559411208) (lf 130307497435301) (lf 130307497435301)) (node (lf 3391845) (lf 107759119400992) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13490069641) (lf 1026922976333217803) (lf 1071950177185087530) (lf 13490069641)) (node (lf 3825606665) (lf 8412616119798322495546) (lf 3825606665) (lf 3825606665)) (node (lf 1663051) (lf 1103478676735262756) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 828739301008474124) (lf 1859763) (lf 1859763))) (node (node (lf 11879456905) (lf 16106995723) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 1026943874033811532) (lf 12819226795) (lf 12819226795)) (node (lf 14430134419) (lf 138001057890360) (lf 14430134419) (lf 14430134419)) (node (lf 3195157) (lf 738671705165398036) (lf 3195157) (lf 3195157))) (node (node (lf 14564139145) (lf 7896026213243641315372) (lf 14564139145) (lf 14564139145)) (node (lf 105015642742935) (lf 136355549855846) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224209946) (lf 6124985639985762959368) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178821) (lf 972859988790345750) (lf 3178821) (lf 3178821))) (node (node (lf 1297054836638056464) (lf 954862084163272756) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 1017928978064244931) (lf 1130500273425743892) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 131407143526567) (lf 792708305905909768) (lf 131407143526567) (lf 131407143526567)) (node (lf 3342703) (lf 7453250307880231714852) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 155653) (lf 3473779) (lf 7231952429390097743908) (lf 155653)) (node (lf 2886000675) (lf 1008926175378751540) (lf 2886000675) (lf 2886000675)) (node (lf 55531042054213) (lf 1130514567077117972) (lf 55531042054213) (lf 55531042054213)) (node (lf 135255434215590) (lf 7453313342881852227592) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 352267) (lf 136351925198906) (lf 972870984980430890) (lf 352267)) (node (lf 1400875) (lf 918836585679126586) (lf 1400875) (lf 1400875)) (node (lf 58829979607107) (lf 1130507971080994852) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007253) (lf 972854491231813644) (lf 2007253) (lf 2007253))) (node (node (lf 3422724115) (lf 16644964491) (lf 3422724115) (lf 3422724115)) (node (lf 1450033) (lf 8486529206778466173004) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 134702523285560) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211543) (lf 81368558338068) (lf 3211543) (lf 3211543))) (node (node (lf 118759605059720) (lf 819749697295401004) (lf 118759605059720) (lf 118759605059720)) (node (lf 9076653869361651925158) (lf 1130484879457419272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126021967331868874) (lf 5682272789415183171592) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3162439) (lf 747682203089240090) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597573) (lf 85771235967004) (lf 1071946878650482724) (lf 1597573)) (node (lf 6778429477) (lf 7379535399074901999670) (lf 6778429477) (lf 6778429477)) (node (lf 125907840311429) (lf 1130507970141470742) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177901) (lf 74773770584072) (lf 16175177901) (lf 16175177901))) (node (node (lf 112711552868493) (lf 136353133158476) (lf 101162049650744) (lf 112711552868493)) (node (lf 837765199746654346) (lf 131956429242426) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 44535388872717) (lf 1103483074916057126) (lf 44535388872717) (lf 44535388872717)) (node (lf 136905708437720) (lf 7453232280287582666764) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 46732801122309) (lf 1116992773615435804) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148170915) (lf 1117019165652992084) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151174) (lf 138001863475268) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326241) (lf 792714905257377812) (lf 3326241) (lf 3326241))) (node (node (lf 120409073885339) (lf 1117009267363840044) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711622837) (lf 1130511267736879112) (lf 16711622837) (lf 16711622837)) (node (lf 8265145767599913156766) (lf 7010456377123196321800) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3539277) (lf 6494019610548032061466) (lf 3539277) (lf 3539277)))) (node (node (node (lf 4630585349) (lf 1026915279751708683) (lf 882796791127900198) (lf 4630585349)) (node (lf 3691307043) (lf 918834386655871030) (lf 3691307043) (lf 3691307043)) (node (lf 44535120453701) (lf 1130507970409906202) (lf 44535120453701) (lf 44535120453701)) (node (lf 1080995317645164718) (lf 6493920523659648335884) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1187975) (lf 123159933182042) (lf 107757508804676) (lf 1187975)) (node (lf 130303739125925) (lf 8412679177889687191624) (lf 130303739125925) (lf 130303739125925)) (node (lf 7449747535) (lf 1130507971483648042) (lf 7449747535) (lf 7449747535)) (node (lf 3162371) (lf 8191237151226128269324) (lf 3162371) (lf 3162371))) (node (node (lf 99516339626117) (lf 1117009266290098204) (lf 99516339626117) (lf 99516339626117)) (node (lf 99517816152213) (lf 1035951074228093018) (lf 99517816152213) (lf 99517816152213)) (node (lf 189121973370952) (lf 138003205521488) (lf 189121973370952) (lf 189121973370952)) (node (lf 3211569) (lf 693636812966674454) (lf 3211569) (lf 3211569))) (node (node (lf 86322065875085) (lf 1080990365949673516) (lf 86322065875085) (lf 86322065875085)) (node (lf 9224227823600260169882) (lf 1103472078054785036) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369789603) (lf 7231862342004387381256) (lf 15369789603) (lf 15369789603)) (node (lf 3277145) (lf 91264834125856) (lf 3277145) (lf 3277145)))) (node (node (node (lf 73735) (lf 1026920779927552054) (lf 792726999885283370) (lf 73735)) (node (lf 3288653833) (lf 131956429209654) (lf 3288653833) (lf 3288653833)) (node (lf 57730333810761) (lf 138001460477984) (lf 57730333810761) (lf 57730333810761)) (node (lf 2007267) (lf 6272586616372495335436) (lf 2007267) (lf 2007267))) (node (node (lf 2214731789) (lf 16644833419) (lf 130849266532422) (lf 2214731789)) (node (lf 3154468903) (lf 1117019164847685704) (lf 3154468903) (lf 3154468903)) (node (lf 5839167571) (lf 138000521019440) (lf 5839167571) (lf 5839167571)) (node (lf 3195149) (lf 675621313334919188) (lf 3195149) (lf 3195149))) (node (node (lf 118209782145171) (lf 136349911695388) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730989123407855638) (lf 131956832206950) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 14564368585) (lf 6272523563778688778248) (lf 14564368585) (lf 14564368585)) (node (lf 3359035) (lf 855766397941694486) (lf 3359035) (lf 3359035))) (node (node (lf 6375858207) (lf 8486403092794760036404) (lf 6375858207) (lf 6375858207)) (node (lf 12752191664) (lf 137998105378828) (lf 12752191664) (lf 12752191664)) (node (lf 1099008066820014244) (lf 8781397851398063046664) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3359079) (lf 6979977248) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 548871) (lf 3449251) (lf 8781478931584518651940) (lf 548871)) (node (lf 12013838499) (lf 1035951071677956148) (lf 12013838499) (lf 12013838499)) (node (lf 97926681115943860034904068) (lf 1103503964429336596) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7047274597) (lf 7231979435594699227144) (lf 7047274597) (lf 7047274597))) (node (node (lf 1400971) (lf 123158725189704) (lf 96762392526896) (lf 1400971)) (node (lf 58827831894059) (lf 8043744288718243676218) (lf 58827831894059) (lf 58827831894059)) (node (lf 113813212455107) (lf 1130514568150859812) (lf 113813212455107) (lf 113813212455107)) (node (lf 974903) (lf 7231862344203410636812) (lf 974903) (lf 974903))) (node (node (lf 10134659219) (lf 1008900885000323100) (lf 10134659219) (lf 10134659219)) (node (lf 16174686383) (lf 136353132920908) (lf 16174686383) (lf 16174686383)) (node (lf 1531272257522401300) (lf 1130514569895690302) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3162395) (lf 6125057704176870785044) (lf 3162395) (lf 3162395))) (node (node (lf 32437539397651) (lf 1116994973712465964) (lf 32437539397651) (lf 32437539397651)) (node (lf 9076653868811560468630) (lf 1103472077786349576) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956382669815962) (lf 6789077433839769534472) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293511) (lf 84667093221402) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597575) (lf 136349911965724) (lf 7453277330577507614758) (lf 1597575)) (node (lf 125906229436579) (lf 837769593363054646) (lf 125906229436579) (lf 125906229436579)) (node (lf 8412634141899923931268) (lf 137998776270870) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1080994217999302828) (lf 972852292208951304) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 112711552966797) (lf 116555346771979) (lf 972878681561825336) (lf 112711552966797)) (node (lf 26941055131685) (lf 1080990366889197626) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713566560397) (lf 1130511269750145062) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905573990584) (lf 7453250294686092181516) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 10537312403) (lf 7527172387765978988572) (lf 10537312403) (lf 10537312403)) (node (lf 12282388627) (lf 981902373625217110) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881943) (lf 16844980294) (lf 122610110881943) (lf 122610110881943)) (node (lf 3326247) (lf 81369229738004) (lf 3326247) (lf 3326247))) (node (node (lf 8043492070650799079562) (lf 1117010366875484204) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1414164371814629418) (lf 134699301863432) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1004422578034032798) (lf 693629114774667272) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3260753) (lf 7010591495007622332442) (lf 3260753) (lf 3260753)))) (node (node (node (lf 4630683653) (lf 136350984929291) (lf 999890383050162214) (lf 4630683653)) (node (lf 127005875298467) (lf 8043744286519220420662) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852103) (lf 137999044706330) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507192107185) (lf 666609715362562060) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1302667) (lf 119856096428122) (lf 972885278631592004) (lf 1302667)) (node (lf 130304007577741) (lf 1117010368754532424) (lf 130304007577741) (lf 130304007577741)) (node (lf 6375989319) (lf 138000118366250) (lf 6375989319) (lf 6375989319)) (node (lf 3227907) (lf 76971183226892) (lf 3227907) (lf 3227907))) (node (node (lf 7822230220957683957892) (lf 1008926173768138780) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1098977826827436180) (lf 1117018066544001114) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903762043093) (lf 138004682096720) (lf 136903762043093) (lf 136903762043093)) (node (lf 3375413) (lf 82470351667222) (lf 3375413) (lf 3375413))) (node (node (lf 86321998758028) (lf 7379517383576880857140) (lf 86321998758028) (lf 86321998758028)) (node (lf 4228341807) (lf 1103478675124649996) (lf 4228341807) (lf 4228341807)) (node (lf 57731139018789) (lf 738665112659066888) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473755) (lf 96762392346656) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122439) (lf 136351656099851) (lf 828755796904312874) (lf 1122439)) (node (lf 7046750217) (lf 1080990366620762166) (lf 7046750217) (lf 7046750217)) (node (lf 99135754527523827993837576) (lf 138003205521440) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 2023651) (lf 693631313126834188) (lf 2023651) (lf 2023651))) (node (node (lf 3288473609) (lf 136354743771236) (lf 999910174930747466) (lf 3288473609)) (node (lf 7449468967) (lf 1008922878454431820) (lf 7449468967) (lf 7449468967)) (node (lf 5839151123) (lf 1103500667773452336) (lf 5839151123) (lf 5839151123)) (node (lf 3326221) (lf 6789095454835348815892) (lf 3326221) (lf 3326221))) (node (node (lf 14563860629) (lf 7527082324569524437036) (lf 14563860629) (lf 14563860629)) (node (lf 105015777091751) (lf 16644964576) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711950553) (lf 7453115184498247565320) (lf 16711950553) (lf 16711950553)) (node (lf 3506491) (lf 882787995705966614) (lf 3506491) (lf 3506491))) (node (node (lf 12819095703) (lf 1008918478797242420) (lf 12819095703) (lf 12819095703)) (node (lf 5033730115) (lf 137998641659924) (lf 5033730115) (lf 5033730115)) (node (lf 57731273252903) (lf 7231889363602151653384) (lf 57731273252903) (lf 57731273252903)) (node (lf 3359083) (lf 6789149506826970382372) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 8191237164420267802660) (lf 286739)) (node (lf 15235080355) (lf 8486529193584326639668) (lf 15235080355) (lf 15235080355)) (node (lf 125907840311491) (lf 1130488178931875862) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030076604459) (lf 882780298453483528) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 42334217805837) (lf 109958276907019) (lf 96764003221552) (lf 42334217805837)) (node (lf 90068884532267570048622602) (lf 1008926175781404730) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 927853687049044106) (lf 1103503965503078436) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16712130791) (lf 738667311682322444) (lf 16712130791) (lf 16712130791))) (node (node (lf 10403111059) (lf 7379508363183486566428) (lf 10403111059) (lf 10403111059)) (node (lf 16174686353) (lf 1008926177526235220) (lf 16174686353) (lf 16174686353)) (node (lf 9002984002601856041108) (lf 138001460822078) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293467) (lf 738671709728833556) (lf 3293467) (lf 3293467))) (node (node (lf 50031738707987) (lf 8412616112101741101100) (lf 50031738707987) (lf 50031738707987)) (node (lf 12416639157) (lf 1103475376321282056) (lf 12416639157) (lf 12416639157)) (node (lf 123710025195735) (lf 7453160220494521352200) (lf 123710025195735) (lf 123710025195735)) (node (lf 3195211) (lf 1071941381091754010) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1335443) (lf 810742500255236140) (lf 7231952430489609371686) (lf 1335443)) (node (lf 125906229436549) (lf 1008916279908171830) (lf 125906229436549) (lf 125906229436549)) (node (lf 47833655337027) (lf 137998776467478) (lf 47833655337027) (lf 47833655337027)) (node (lf 7449960527) (lf 999873891047030792) (lf 7449960527) (lf 7449960527))) (node (node (lf 7527046286980976582794) (lf 136353670062164) (lf 104458973921342) (lf 7527046286980976582794)) (node (lf 1351106279510458404) (lf 136355549495354) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 112713499443340) (lf 1130522264866586662) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007277) (lf 792710507210866700) (lf 2007277) (lf 2007277))) (node (node (lf 117108525670547) (lf 7896125283639350624284) (lf 117108525670547) (lf 117108525670547)) (node (lf 1482805) (lf 123159664476246) (lf 1482805) (lf 1482805)) (node (lf 999917878962176150) (lf 16845176902) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3244331) (lf 81370840432660) (lf 3244331) (lf 3244331))) (node (node (lf 1286173) (lf 1117012565898772524) (lf 1286173) (lf 1286173)) (node (lf 105015911276715) (lf 134699302060040) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101313240) (lf 882780298318970888) (lf 15101313240) (lf 15101313240)) (node (lf 3473749) (lf 972862187813601306) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221568645) (lf 1026919680415924276) (lf 8781559997477323096102) (lf 13221568645)) (node (lf 1035927981061849222) (lf 1008926175512969270) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 137999044902938) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175186096) (lf 8191020978444014092300) (lf 16175186096) (lf 16175186096))) (node (node (lf 1433735) (lf 136354072715354) (lf 111057654333510) (lf 1433735)) (node (lf 1062946280693907596) (lf 123158724952136) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714443) (lf 1130522265135022122) (lf 16040714443) (lf 16040714443)) (node (lf 3350935) (lf 7969903243938975268876) (lf 3350935) (lf 3350935))) (node (node (lf 10256777044238822162438) (lf 1035951070067343388) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638441930775) (lf 131956025933914) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101272279) (lf 138003608305758) (lf 15101272279) (lf 15101272279)) (node (lf 3506485) (lf 747680008495218710) (lf 3506485) (lf 3506485))) (node (node (lf 2214846487) (lf 1008908583192444980) (lf 2214846487) (lf 2214846487)) (node (lf 12819325087) (lf 1130511268005314572) (lf 12819325087) (lf 12819325087)) (node (lf 1603336999258325028) (lf 7010510420318724866056) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3318163) (lf 104460584468512) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 123157785034759) (lf 8781532978078582079530) (lf 9740205138888510980100)) (node (lf 3825508361) (lf 136355549462582) (lf 3825508361) (lf 3825508361)) (node (lf 13490487432) (lf 138004682096672) (lf 13490487432) (lf 13490487432)) (node (lf 2056403) (lf 8781343810401557757964) (lf 2056403) (lf 2056403))) (node (node (lf 5436219409) (lf 136354877988966) (lf 130849266532432) (lf 5436219409)) (node (lf 12819243183) (lf 1117010369022967884) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 138000521297968) (lf 14295916691) (lf 14295916691)) (node (lf 3260687) (lf 7969687075554907602964) (lf 3260687) (lf 3260687))) (node (node (lf 12416360585) (lf 8486313016404165951532) (lf 12416360585) (lf 12416360585)) (node (lf 105015642841255) (lf 136355549839460) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909840411) (lf 5682263782215928414216) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309887) (lf 909809593470238742) (lf 3309887) (lf 3309887))) (node (node (lf 1297054836638056464) (lf 1117004869854134324) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 15235326147) (lf 1130494775867523092) (lf 15235326147) (lf 15235326147)) (node (lf 108203214782563847118798886) (lf 765686710423339016) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506539) (lf 747687705076613156) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1106053) (lf 774704907143184412) (lf 90166933372964) (lf 1106053)) (node (lf 1351717) (lf 1117019163505508404) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 1130494776001740822) (lf 125908377215173) (lf 125908377215173)) (node (lf 1630361895557480490) (lf 8191237149027105013768) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 81000834017453136398098442) (lf 981896878281670732) (lf 882806687403638840) (lf 81000834017453136398098442)) (node (lf 102815948431523) (lf 1080983769819332666) (lf 102815948431523) (lf 102815948431523)) (node (lf 1679437) (lf 1130534359360454692) (lf 1679437) (lf 1679437)) (node (lf 16577781943) (lf 6789149493632830849036) (lf 16577781943) (lf 16577781943))) (node (node (lf 14161240211) (lf 8486313007608072929308) (lf 14161240211) (lf 14161240211)) (node (lf 3959857203) (lf 123159530258516) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721031) (lf 134703328395332) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211553) (lf 765693305882492948) (lf 3211553) (lf 3211553))) (node (node (lf 85232590957989897410068490) (lf 8412634126500250615852) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622839) (lf 1103483072902791176) (lf 16711622839) (lf 16711622839)) (node (lf 123710025162911) (lf 675614717875765256) (lf 123710025162911) (lf 123710025162911)) (node (lf 3375437) (lf 6789149501329412243482) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1089541) (lf 837764098019508268) (lf 7969822193439333613606) (lf 1089541)) (node (lf 1026919682161262724) (lf 1117002670965063734) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 98531217785703672605851654) (lf 1130494776270176282) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507192058063) (lf 666609712812425228) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 647185) (lf 123159664746582) (lf 972881979022901310) (lf 647185)) (node (lf 1351106279510409228) (lf 1008922878185996360) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1695823) (lf 1130534359494672422) (lf 1695823) (lf 1695823)) (node (lf 909375) (lf 8781478918390379118604) (lf 909375) (lf 909375))) (node (node (lf 14295474325) (lf 8486421093999130017820) (lf 14295474325) (lf 14295474325)) (node (lf 11363446580124630417428) (lf 1117019165787209814) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1108007568553951382) (lf 1130522267282505802) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3457325) (lf 6051225692985136201750) (lf 3457325) (lf 3457325))) (node (node (lf 18143888187405) (lf 131956429127724) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126004372998078634) (lf 1130484879725854732) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7181475939) (lf 74773770272776) (lf 7181475939) (lf 7181475939)) (node (lf 3408215) (lf 765703198936973344) (lf 3408215) (lf 3408215)))) (node (node (node (lf 11074183301) (lf 136351521865739) (lf 972868785957175334) (lf 11074183301)) (node (lf 3825524773) (lf 1117012566569861174) (lf 3825524773) (lf 3825524773)) (node (lf 44535120437257) (lf 137999849668640) (lf 44535120437257) (lf 44535120437257)) (node (lf 679987) (lf 8191029985643268849676) (lf 679987) (lf 679987))) (node (node (lf 1695919) (lf 15033253899) (lf 130849266335814) (lf 1695919)) (node (lf 3288719403) (lf 1026930673317609544) (lf 3288719403) (lf 3288719403)) (node (lf 12396576851988690042896) (lf 1130504673351368752) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3227913) (lf 972854491232206860) (lf 3227913) (lf 3227913))) (node (node (lf 14429642899) (lf 1117018062383251484) (lf 14429642899) (lf 14429642899)) (node (lf 34638307581975) (lf 125359358820452) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709622493385) (lf 5534653800828964536328) (lf 123709622493385) (lf 123709622493385)) (node (lf 3424567) (lf 792716004769005590) (lf 3424567) (lf 3424567))) (node (node (lf 4228112411) (lf 7822320306140008218676) (lf 4228112411) (lf 4228112411)) (node (lf 12819308721) (lf 1130522263121756172) (lf 12819308721) (lf 12819308721)) (node (lf 1099008066820260036) (lf 747672310303211528) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3424613) (lf 5369282592) (lf 3424613) (lf 3424613)))) (node (node (node (lf 900799099506311300) (lf 1035930178205564986) (lf 8191264189316566958122) (lf 900799099506311300)) (node (lf 7046897713) (lf 8486403096093294919738) (lf 7046897713) (lf 7046897713)) (node (lf 50032947060803) (lf 1130500274499485732) (lf 50032947060803) (lf 50032947060803)) (node (lf 1728691) (lf 855760899175350284) (lf 1728691) (lf 1728691))) (node (node (lf 96766755176584) (lf 16643866635) (lf 96766755176584) (lf 96766755176584)) (node (lf 16040452267) (lf 1035951073288568908) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 1130514569493037112) (lf 14698569923) (lf 14698569923)) (node (lf 3227925) (lf 747678904554356756) (lf 3227925) (lf 3227925))) (node (node (lf 101165137297544) (lf 8043600165833586163756) (lf 101165137297544) (lf 101165137297544)) (node (lf 135802505322663) (lf 16644964458) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558295504352788506) (lf 6493920521460625080328) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3195205) (lf 82470352060438) (lf 3195205) (lf 3195205))) (node (node (lf 158331889238032) (lf 1117009267900710964) (lf 158331889238032) (lf 158331889238032)) (node (lf 1613893) (lf 1103486372243030036) (lf 1613893) (lf 1613893)) (node (lf 135805726941351) (lf 7453277314084833198088) (lf 135805726941351) (lf 135805726941351)) (node (lf 3482023) (lf 765702103586127908) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3506547) (lf 7453313358275015016484) (lf 286725)) (node (lf 6644097059) (lf 981883681927544884) (lf 6644097059) (lf 6644097059)) (node (lf 55531042086981) (lf 134700107169812) (lf 55531042086981) (lf 55531042086981)) (node (lf 135255904018598) (lf 828737103596027912) (lf 135255904018598) (lf 135255904018598))) (node (node (lf 614411) (lf 136351924568075) (lf 828759095439196208) (lf 614411)) (node (lf 32438747504683) (lf 1117004870256787514) (lf 32438747504683) (lf 32438747504683)) (node (lf 99739700883462732043010058) (lf 1103489671851704356) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007221) (lf 6125057699778824273932) (lf 2007221) (lf 2007221))) (node (node (lf 5570207763) (lf 6641602571436743295004) (lf 5570207763) (lf 5570207763)) (node (lf 1369121227842879504) (lf 1026932872340865100) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1531272257522516036) (lf 1130534360702631992) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3227927) (lf 81369229426708) (lf 3227927) (lf 3227927))) (node (node (lf 118759605043336) (lf 1116992774689177644) (lf 118759605043336) (lf 118759605043336)) (node (lf 9076653869361651925142) (lf 1130485978969063432) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1126021967331868826) (lf 675614713043927048) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3211591) (lf 828746997589868570) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1138823) (lf 136349911056391) (lf 6789167522324991524902) (lf 1138823)) (node (lf 55528894341157) (lf 7527109351664846848054) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377182341) (lf 1130511268676403222) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676941) (lf 1071931485487415304) (lf 15906676941) (lf 15906676941))) (node (node (lf 95118293049477) (lf 136353132675083) (lf 1071957873766481976) (lf 95118293049477)) (node (lf 837764100167843978) (lf 136354475753530) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1495239061920104516) (lf 1130504672680280102) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 136905708437688) (lf 8191102043237306908684) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10182836931262867980292) (lf 8043618171436002656284) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12148170899) (lf 136353669791828) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 1130534361507938372) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227943) (lf 828743702276407316) (lf 3227943) (lf 3227943))) (node (node (lf 120409073901723) (lf 8043744281021662281772) (lf 120409073901723) (lf 120409073901723)) (node (lf 2039993) (lf 134699301781512) (lf 2039993) (lf 2039993)) (node (lf 1008928926708973726) (lf 7231817306008113594376) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3178833) (lf 6789167515727921758234) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409392645) (lf 94565113888779) (lf 882796791798988838) (lf 1409392645)) (node (lf 3691372583) (lf 1117004869988352054) (lf 3691372583) (lf 3691372583)) (node (lf 48933166964805) (lf 1130511268944838682) (lf 48933166964805) (lf 48933166964805)) (node (lf 131957436039342) (lf 6789068428839538032652) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1302673) (lf 1035947770123173978) (lf 107759119417412) (lf 1302673)) (node (lf 130303739125901) (lf 8486466154184659615816) (lf 130303739125901) (lf 130303739125901)) (node (lf 5302214727) (lf 1103489672254357546) (lf 5302214727) (lf 5302214727)) (node (lf 3187075) (lf 882782499758440460) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670533) (lf 8043744272225569259548) (lf 117108525670533) (lf 117108525670533)) (node (lf 101716973625493) (lf 123159932911706) (lf 101716973625493) (lf 101716973625493)) (node (lf 189121973354568) (lf 138003608223824) (lf 189121973354568) (lf 189121973354568)) (node (lf 3260721) (lf 8781343815899115896854) (lf 3260721) (lf 3260721))) (node (node (lf 86321998758028) (lf 1117019162968637484) (lf 86321998758028) (lf 86321998758028)) (node (lf 1564735) (lf 1130493675819008012) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 738665110377365512) (lf 15504007363) (lf 15504007363)) (node (lf 3342681) (lf 91266444738592) (lf 3342681) (lf 3342681)))) (node (node (node (lf 188423) (lf 1035927979182309430) (lf 7453313361573549899818) (lf 188423)) (node (lf 7046832167) (lf 136354475720758) (lf 7046832167) (lf 7046832167)) (node (lf 48933703852041) (lf 16844898336) (lf 48933703852041) (lf 48933703852041)) (node (lf 2007251) (lf 6789095450437302304780) (lf 2007251) (lf 2007251))) (node (node (lf 3288473613) (lf 1035953267949748324) (lf 999910174259544138) (lf 3288473613)) (node (lf 4228243499) (lf 131954817974344) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 1130514568956166192) (lf 6107603027) (lf 6107603027)) (node (lf 3244301) (lf 675621314945531924) (lf 3244301) (lf 3244301))) (node (node (lf 7896026205551422750854) (lf 136355549249564) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 93696104703966975552176150) (lf 136354878718054) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 16711885013) (lf 6789032397843495747592) (lf 16711885013) (lf 16711885013)) (node (lf 3391803) (lf 8191210135125922136086) (lf 3391803) (lf 3391803))) (node (node (lf 10671579287) (lf 900818888634728500) (lf 10671579287) (lf 10671579287)) (node (lf 1507504) (lf 1130534357749841932) (lf 1507504) (lf 1507504)) (node (lf 1892455) (lf 6494019600652427411464) (lf 1892455) (lf 1892455)) (node (lf 3408231) (lf 118754235842592) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 155659) (lf 3187075) (lf 882795691616272420) (lf 155659)) (node (lf 15235063971) (lf 123157382774836) (lf 15235063971) (lf 15235063971)) (node (lf 112713432342723) (lf 134700107366420) (lf 112713432342723) (lf 112713432342723)) (node (lf 7047274569) (lf 7453340364479616499720) (lf 7047274569) (lf 7047274569))) (node (node (lf 1663115) (lf 123158725222472) (lf 96764003139632) (lf 1663115)) (node (lf 58827831861283) (lf 1008923976758116410) (lf 58827831861283) (lf 58827831861283)) (node (lf 120410416455883) (lf 134701180911652) (lf 120410416455883) (lf 120410416455883)) (node (lf 7986798679) (lf 738667309400621068) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094675) (lf 8412490002516081475612) (lf 10403094675) (lf 10403094675)) (node (lf 11879686289) (lf 136355549642828) (lf 11879686289) (lf 11879686289)) (node (lf 119311307415701) (lf 138001460625470) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195163) (lf 6493992585651732906004) (lf 3195163) (lf 3195163))) (node (node (lf 50029725442067) (lf 7527172396562072010796) (lf 50029725442067) (lf 50029725442067)) (node (lf 1515577) (lf 1130493675550572552) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 7010438362724686807048) (lf 1826911) (lf 1826911)) (node (lf 3342663) (lf 84667764310042) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1204363) (lf 810742494416699399) (lf 8191147093527231856678) (lf 1204363)) (node (lf 99517413499013) (lf 1116994974383554614) (lf 99517413499013) (lf 99517413499013)) (node (lf 8412670170696942895236) (lf 1130522263792844822) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1957999) (lf 74773770665992) (lf 1957999) (lf 1957999))) (node (node (lf 6346382602072256233604) (lf 131955623100427) (lf 8781623057767711047736) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 1117019163908161594) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886871693) (lf 137999849930790) (lf 130305886871693) (lf 130305886871693)) (node (lf 2056411) (lf 8191120057635816423436) (lf 2056411) (lf 2056411))) (node (node (lf 12147925139) (lf 1008916278163341340) (lf 12147925139) (lf 12147925139)) (node (lf 12550824099) (lf 1117012568717344854) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631447) (lf 138003205521478) (lf 122609976631447) (lf 122609976631447)) (node (lf 3457321) (lf 81370840350740) (lf 3457321) (lf 3457321))) (node (node (lf 8043618172539944263818) (lf 1008926174841880620) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1414164371814629402) (lf 137997836746760) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101313240) (lf 738665108095631368) (lf 15101313240) (lf 15101313240)) (node (lf 3342673) (lf 8191210137324945391642) (lf 3342673) (lf 3342673)))) (node (node (node (lf 9463472261) (lf 136350985707564) (lf 91266445000742) (lf 9463472261)) (node (lf 127005875364007) (lf 1008923976489680950) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729796874311) (lf 1130522264061280282) (lf 57729796874311) (lf 57729796874311)) (node (lf 16175186156) (lf 7453151215494289850380) (lf 16175186156) (lf 16175186156))) (node (node (lf 1433739) (lf 131956025802763) (lf 1071964470836527172) (lf 1433739)) (node (lf 130303739076749) (lf 1117012567777820744) (lf 130303739076749) (lf 130303739076749)) (node (lf 7449731143) (lf 1130514568553513002) (lf 7449731143) (lf 7449731143)) (node (lf 3252619) (lf 76972793839628) (lf 3252619) (lf 3252619))) (node (node (lf 1237015) (lf 8486484144393913319452) (lf 1237015) (lf 1237015)) (node (lf 1098979476296204436) (lf 1035947768177016922) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14564384981) (lf 134704670769240) (lf 14564384981) (lf 14564384981)) (node (lf 3391797) (lf 1071939182068498454) (lf 3391797) (lf 3391797))) (node (node (lf 10537304204) (lf 1008906384169156660) (lf 10537304204) (lf 10537304204)) (node (lf 11732412989545260630046) (lf 1130500272888872972) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1603338648727339076) (lf 6272640657369000624136) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3490139) (lf 855785088431357984) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1237127) (lf 136351656796214) (lf 7453340383171314171946) (lf 1237127)) (node (lf 3825606693) (lf 1117019163639726134) (lf 3825606693) (lf 3825606693)) (node (lf 119310502109321) (lf 138003608223776) (lf 119310502109321) (lf 119310502109321)) (node (lf 2023635) (lf 7453178237092054122508) (lf 2023635) (lf 2023635))) (node (node (lf 5435957257) (lf 136354743484427) (lf 1071967769371410506) (lf 5435957257)) (node (lf 7449600047) (lf 8486457149184428113996) (lf 7449600047) (lf 7449600047)) (node (lf 14430150867) (lf 1130522265537675312) (lf 14430150867) (lf 14430150867)) (node (lf 3162383) (lf 7010456383720266088468) (lf 3162383) (lf 3162383))) (node (node (lf 12416376969) (lf 7822230229749414133804) (lf 12416376969) (lf 12416376969)) (node (lf 105015777091735) (lf 1080990369707769956) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711885001) (lf 8190984947447971807240) (lf 16711885001) (lf 16711885001)) (node (lf 3522875) (lf 82468741365782) (lf 3522875) (lf 3522875))) (node (node (lf 14966579351) (lf 8412634130898297126964) (lf 14966579351) (lf 14966579351)) (node (lf 5033746499) (lf 1103472078591655956) (lf 5033746499) (lf 5033746499)) (node (lf 61029808365639) (lf 765686708141637640) (lf 61029808365639) (lf 61029808365639)) (node (lf 3391851) (lf 7231871364596804927524) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548883) (lf 3441023) (lf 882795693897973796) (lf 548883)) (node (lf 12013887651) (lf 1026919678201331764) (lf 12013887651) (lf 12013887651)) (node (lf 125908377182403) (lf 137998775877654) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630363545429098570) (lf 7453367386077380771848) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 80999653353768227677749252) (lf 131954817695755) (lf 972874283515314224) (lf 80999653353768227677749252)) (node (lf 90068884532267569981440010) (lf 8412697184591615311930) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 981897982156300426) (lf 1130525563267301412) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16712130775) (lf 8781388846397831544844) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013723795) (lf 7822230220953321111580) (lf 12013723795) (lf 12013723795)) (node (lf 1080961229026328720) (lf 1117012568583127124) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1098995421161226388) (lf 1130534361105285182) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3490077) (lf 6494001592850987663380) (lf 3490077) (lf 3490077))) (node (node (lf 85231410240267290920763402) (lf 8486403088396713525292) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416639157) (lf 1130496974085505032) (lf 12416639157) (lf 12416639157)) (node (lf 123710025195727) (lf 675614716265152520) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244363) (lf 6125057707475405668378) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597587) (lf 819749693805658123) (lf 828753595599355942) (lf 1597587)) (node (lf 810742502000967812) (lf 8412616117599299239990) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 47834058006599) (lf 1130534358420930582) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960495) (lf 1071931485487693832) (lf 7449960495) (lf 7449960495))) (node (node (lf 7527046286980775231620) (lf 981902375571374166) (lf 104460584534078) (lf 7527046286980775231620)) (node (lf 11068262641749675245580) (lf 1008918480139419720) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 129756131049612) (lf 1130525563401519142) (lf 129756131049612) (lf 129756131049612)) (node (lf 16779215084) (lf 7010591487311040937996) (lf 16779215084) (lf 16779215084))) (node (node (lf 117110136283283) (lf 8043699236229295472668) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339638464533) (lf 131956429471830) (lf 31339638464533) (lf 31339638464533)) (node (lf 9076798002144061571222) (lf 138004682096710) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3309867) (lf 1071938082557263892) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236565) (lf 1026943871886327852) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276699) (lf 137997836943368) (lf 105015911276699) (lf 105015911276699)) (node (lf 1843416) (lf 74771488571400) (lf 1843416) (lf 1843416)) (node (lf 3490133) (lf 84669375315994) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000375941) (lf 98963160465419) (lf 91266445082662) (lf 10000375941)) (node (lf 1035927981531652230) (lf 8486484158687564480566) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259986953) (lf 1130534358689366042) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175169712) (lf 666609717644263436) (lf 16175169712) (lf 16175169712))) (node (node (lf 1695879) (lf 125359358771211) (lf 1071967769371164742) (lf 1695879)) (node (lf 1062944631225090188) (lf 131956429357128) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845519) (lf 1130525563669954602) (lf 16040845519) (lf 16040845519)) (node (lf 3383707) (lf 8191264172823892541452) (lf 3383707) (lf 3383707))) (node (node (lf 10256777044239291965446) (lf 123155772162076) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 31339772698647) (lf 136354072445018) (lf 31339772698647) (lf 31339772698647)) (node (lf 136903762043081) (lf 1130534363252768862) (lf 136903762043081) (lf 136903762043081)) (node (lf 3522869) (lf 765694405394120726) (lf 3522869) (lf 3522869))) (node (node (lf 4228128799) (lf 837768493851426868) (lf 4228128799) (lf 4228128799)) (node (lf 12819292335) (lf 137998105100300) (lf 12819292335) (lf 12819292335)) (node (lf 1603338648727093284) (lf 7231871349203642138632) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3514795) (lf 107756837699616) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9731907717) (lf 123157785698362) (lf 93463857643562) (lf 9731907717)) (node (lf 7046897701) (lf 7896107285733515526202) (lf 7046897701) (lf 7046897701)) (node (lf 118760746287240) (lf 1130494776941264932) (lf 118760746287240) (lf 118760746287240)) (node (lf 2056371) (lf 738667307118886924) (lf 2056371) (lf 2056371))) (node (node (lf 9731940489) (lf 136354877718539) (lf 999917871512141912) (lf 9731940489)) (node (lf 16040468655) (lf 1008926176989364300) (lf 16040468655) (lf 16040468655)) (node (lf 14698602707) (lf 1130534360165761072) (lf 14698602707) (lf 14698602707)) (node (lf 3293455) (lf 693635713455046676) (lf 3293455) (lf 3293455))) (node (node (lf 14563844233) (lf 810742498040643628) (lf 14563844233) (lf 14563844233)) (node (lf 105015642841239) (lf 131956831240294) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224275530) (lf 666607513789169672) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3350935) (lf 8191264178321450680342) (lf 3350935) (lf 3350935))) (node (node (lf 1297054836638056464) (lf 1008922876843819060) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 14161633475) (lf 1130496974890811412) (lf 14161633475) (lf 14161633475)) (node (lf 108203214755541699262988326) (lf 8781415865796572561416) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3539307) (lf 8781397866791225835556) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 1138821) (lf 837755301926486044) (lf 8191264186018032074788) (lf 1138821)) (node (lf 6778298403) (lf 131953475797044) (lf 6778298403) (lf 6778298403)) (node (lf 117111478853765) (lf 1130496975025029142) (lf 117111478853765) (lf 117111478853765)) (node (lf 13355938164155175485482) (lf 882780300735184904) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 86321394720901) (lf 1026932871938015243) (lf 882806689014251576) (lf 86321394720901)) (node (lf 102816082649251) (lf 1117012566838296634) (lf 102816082649251) (lf 102816082649251)) (node (lf 44535388921925) (lf 1130496976098770982) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577650871) (lf 7010510422517748121612) (lf 16577650871) (lf 16577650871))) (node (node (lf 7748434236364146507923) (lf 1116991674103791644) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873587) (lf 131956429455444) (lf 3959873587) (lf 3959873587)) (node (lf 52232775720983) (lf 138001863278660) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244321) (lf 765693307493105684) (lf 3244321) (lf 3244321))) (node (node (lf 102815008792731) (lf 8486421102795223040044) (lf 102815008792731) (lf 102815008792731)) (node (lf 16711622839) (lf 1130504670667014152) (lf 16711622839) (lf 16711622839)) (node (lf 122610245099727) (lf 693629111553441800) (lf 122610245099727) (lf 122610245099727)) (node (lf 3440973) (lf 747682205236772890) (lf 3440973) (lf 3440973)))) (node (node (node (lf 872488965) (lf 918828887084204043) (lf 8191183122324250886182) (lf 872488965)) (node (lf 8412526040113556504708) (lf 1008918478931460150) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217821735768226848774) (lf 1130496975293464602) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 132507192058031) (lf 6051198665889813790732) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 647215) (lf 1035945571099918422) (lf 104460584615998) (lf 647215)) (node (lf 97318390292645) (lf 8486457146985404858440) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 1130500274902138922) (lf 5436465227) (lf 5436465227)) (node (lf 778303) (lf 7453340366678639755276) (lf 778303) (lf 778303))) (node (node (lf 12147925125) (lf 918820093004709916) (lf 12147925125) (lf 12147925125)) (node (lf 1387137825643986964) (lf 136353804009558) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1777753) (lf 1130525565817438282) (lf 1777753) (lf 1777753)) (node (lf 3506477) (lf 7010456384819777716246) (lf 3506477) (lf 3506477))) (node (node (lf 1279039888305635348) (lf 136354475638828) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1126004372998078618) (lf 1130485979237498892) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7181492323) (lf 6125057697579801018376) (lf 7181492323) (lf 7181492323)) (node (lf 3424599) (lf 828753594659684384) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221666949) (lf 136351522578484) (lf 999890383721447462) (lf 13221666949)) (node (lf 2617548809) (lf 1026943872557416502) (lf 2617548809) (lf 2617548809)) (node (lf 57730333745221) (lf 138000118136864) (lf 57730333745221) (lf 57730333745221)) (node (lf 1666396739890462770) (lf 675616916899020812) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7600842271574581133446) (lf 16107962379) (lf 999917870841004102) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 1117018065336041544) (lf 3288719399) (lf 3288719399)) (node (lf 1513254010252525584) (lf 1130507971886301232) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 3260681) (lf 76972793921548) (lf 3260681) (lf 3260681))) (node (node (lf 12282224791) (lf 1035913683316555804) (lf 12282224791) (lf 12282224791)) (node (lf 65425170161703) (lf 131956697989220) (lf 65425170161703) (lf 65425170161703)) (node (lf 136904298930389) (lf 5682227753418909384712) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178809) (lf 7231952421693516349462) (lf 3178809) (lf 3178809))) (node (node (lf 6375596059) (lf 7896107282434980642868) (lf 6375596059) (lf 6375596059)) (node (lf 12752191664) (lf 1103503963892465676) (lf 12752191664) (lf 12752191664)) (node (lf 1099008066820260004) (lf 7969741112153366380552) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3457381) (lf 6979895328) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1138699) (lf 102263641948218) (lf 909820590197129258) (lf 1138699)) (node (lf 7046832137) (lf 1117002671233499194) (lf 7046832137) (lf 7046832137)) (node (lf 58829040083011) (lf 1103483074781839396) (lf 58829040083011) (lf 58829040083011)) (node (lf 9224480056518695862450) (lf 882782497342226444) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1204243) (lf 16644137066) (lf 1204243) (lf 1204243)) (node (lf 12819226791) (lf 123158993387596) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 138001057972280) (lf 14698569875) (lf 14698569875)) (node (lf 3277077) (lf 828743699054985236) (lf 3277077) (lf 3277077))) (node (node (lf 118757323341960) (lf 1008906383632285740) (lf 118757323341960) (lf 118757323341960)) (node (lf 135802505322647) (lf 1103458883646619656) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245066907) (lf 666607516339306504) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227973) (lf 999881587628425238) (lf 3227973) (lf 3227973))) (node (node (lf 158331889221648) (lf 1008923976355463220) (lf 158331889221648) (lf 158331889221648)) (node (lf 46734143692867) (lf 1130507970007253012) (lf 46734143692867) (lf 46734143692867)) (node (lf 135255904018658) (lf 792708308187611144) (lf 135255904018658) (lf 135255904018658)) (node (lf 3359091) (lf 6789194542823244169252) (lf 3359091) (lf 3359091)))))))
set_option maxRecDepth 524288 in
private def p41621 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40028047007e05446098bb902d230da412c6b3050e476c16b8cdb17ce475463a80e5233e0bd404091a3005600d410489a7197a315c03482e50372471c5f3828718ea00d44d38c570372476c66d86b305ae082465e82e500d200e4072919f01021abc06d81f103da126c6ab8c371a86463c084857510494776408870ea3b70a1c8ea82f50d620afc1548035134e327414382ab17ce012463a80e5233e020462b81b9012e476637286cb23af1c740fa51d58d661ac416a82d9011a0bec8e851a3850e1acc35880c301920c3c8d182d523a70b648e8c20b0551468e143830f19ee464c07b83e723462ee28e7c4bf1a99444e24e86af095a34dc6938d4d00d613041f584452396355c26985ad0a36444a8e6c80f0f09472e260806b03be472606086ef0d8e470e3d384da904b0664060870f0f932044378400d83321c3c38986cb0da21bc43cc80c1001a121a143c7c9234e336c63a919f104a031c0f881ed03d2355c61b8c57231e465c8cc8286a37f1c4c3fc8798850f04240338085235e030414391bd832e25a68d6870c904b31d44b48825237a0f9a412c969236e46fc1bd8cbd1a0e20941f380fb04d22ee2412d1a719b61f2440f8969236e46fc1bd8cbd05ca01a463a919f2356341c04291c304c6471c17a8cf6903f1ac4044808b03962094145881ea38f037c25e91b0a38b466c38d51c3a37e31d407280eb17ce2ee4044804f233a02bc8e0c169039146fe4b491b706a231d48cf8c3700ce0f9c8bc81510e061b1c38d91bd233207d28dec1b52376315c8cb81b901f22f9a8ddc6b10d5e46e604581aea32f465c0dc808917cd46de35891b587b646ce17a83e6a35719dc335806f00e20e248c3496992d20f7467b4969a34e336c3e482ad193a0abc5f38059011225a41d08c7522ee2ee48d581b5015e468c8c951ab80ca03c48cf82dd010a46ac0f88d57231e46c606091af8dde46b6363871b03ed46ae35883db23470db48d0c265197945de02c808901ee08dc057803502ea07244d3c1e922e925a61d087c9234e336c06480cf01b20bfc17a8cbd19ee0ab41578c9d17ce01640578265177208dc0ba803522ea072241ac7090ff21ca2418c1f5024e20be38e86fb90221bea3e4c6b1134e1f24417839523460f6a417c7c907ba33dc4d391770d6208e464e825b197a468c1b683da8f93269c8d091770f92469c66d80850d62341c8d58239193a089413a826f106225a44bb8835105e2ee467b91a3051a03ec1ed80df18ea0d4425e8d4d01e6030437786c70ebe0e4a8d5cd07134e45dc35886770cd6198c1a4834b00ba08ec10491a3197a0f6c1c4826902d22ee28d1d17705fe0bd465e8cf704c6096c6838c9d074208e24d3d1a30d5e19d433581f103da355c61b8d370a7a148c4d351a9902a1ffa8d3c6b104830234120517981fe04248bc511f811e447a8d2c6d30e55468e33a866b03e207b46ab85910a7a16cc4d447ef90261fba8cec6b10d5e4672120c2fb054908e611c80230481468663a919f83a21ac435781d303aa315c61b917d811646728bbd17d230e45da8cec1150365466e40786eea33303cc6a65197836a06dc0dc8c1317ce465602b80aea31f133469b51878d62034c06a83daa2ef45dc17f82f5197a33dc1338d58a2ef461c8be919322ee2ee48c78d0707ba33dc1328271197a462464e51818aaa14da8bbd18100fa1acc339866322ee17728c9c6b12323031c06483daa31f09d41348c9d197a4636038918b85fe46261048250a30f1acc339866b0cc6177c2ee8d590d4e01841d183dd046e33dc1048267197945f68be866b0cc60e7c353518580e20bfc1048252a30703ec1f351818d6619cc331805300aa178a8bfc4511a9945f6359864f139545de42786af136a272420d841322ed45ee0128039046d45e68ba8c56a2ef268424c84811a8545d635886af22e7022c0d951718d0a1064288515ba2b61d928b7c213042a19fa8b6c6810ac61a928b5c16307111d3e409874ea2d31a1c190834aa2cf03742d551658d32458e340839d0d514586891803aa2bf04ec8af4759902a1d628afc68106460e941a5515d8d0a13bc2a7813d0a25456e40a874ca2b3139c28448039006197a3d9c80d0f651f264db915513851b5e36b87c90aed455e1ee8654a2ab15b42db51538af20ebc3b6c7cf0fae1db28a8c7b1229f20543e4514d8d021a923ddc5250f6220543dd514b8d620efc1e0832f05451d464068750a2930e9c1f05147862a0c3406f51458146072a8a1c6730cca1ada8a0c2f9054544fe3138423096544f63418510a277150489cc4e50a0d44de0108037085544d6106820b078544ce1df83c32263023410582fb054538b68988e2d089e388a898d12f1c5e114c71043c38d620f0a897c465089a3892896c15322571e2c894c7f90e11449e1918348a24b034406b803aa2470834107867ea243023c5d9911f89a6126a88ec6970b45446e327865705ee446626b80de8d571a543555117897e137a356c6810d59445603680fb00f9444e21d84db22231e14887c80f0f4d44360978229007514ee17b86488a6b14ec33785348b4f2eac2ba8bb28b47169c06d85a2a21708d4116803aa21318ac883c675220b199c35b510384220a823edc8130fb5440633e866f03ce07a41c350ff890215f287ec6790cde18142ff830104a143ee27984f50075) (ReplayFast.packedGroup 6 0x1abc358825b136a26344bc819123dd490632584bd0e9127161a3823693670e6c1ed46c7860a1b1c14382430ce619ac35986310c12194c4e2498b98d2075461546c7a2ee1b1c0e886af0d6226cc4c5825b0326490492bc16f17b14906358898b071e0f1c331867722ea00d4010810f23da0d344bb91ef863a491a8f6c3a1046d45de1328267176d2f669208c1503a6305a41bc1d118be074c0ea8c3f241a307a363c265050e469c8f686c7172e2f6492b46c784b647b492c82870d8e0b7c03491a702ea20dc63c8c1b17e2021410281010da31b4431c4837a4b2469c8f78085010220dc5e5839722ed47be8f69259050e1b1c16f8069234e496c60f86cb02a21c243fc86f523de030292dd1ed24b60a1a31cc0690dea1ca406086390495496e1028634a4b30a1c1d082df00d2469c12d8265048a496c31a8b9718f245dc5e5925919a51d0e149873181821f243994635810a0b7c0348749060e18d43a18293101e1cc292dc0e723ea03c45e1917718b549660409178a4af01a414382e3010a1d2292ac2050be2092a929c80b0e4d1b1e35881ed06de0f6c17d86c702de47d2363d20d23ee1b1a928c71f249f202c36e46c782de493c363871b03fa09945c5524f80d20b8c37780c1099e09945d45217850e0b8c006924b24a2485c92781ed241a30f462e81d302de05ac5c98bf500ca06dc8d8524f801a485c9288c1d249e075462e52178d6201fc0418085187a327c0f49216a4a303c462e524f801a3074033828724960b8c06086ef0d8e1c6c0fe8c5ca49b1854658524b898a32ca924c067018248140ac52478672456c1d75245902a1d92921c0db07b52dde35986730cd619443008b7718e549060ea81db18712dde2f58b76a47f32c491ec5f11a5148ee40886e4a47330f42f88c48a46f17448d4c65f23521f6291ac059015d48ce4088732a407480c393523183a606e4917c0c1013248b6377880f0dc548ae02d80b2a453022402780ae92c31ac43578b51155a06444b052278996133c69452258f1e1b5606086d50df11b3e36792238de60302910c0c1087a1bcc90fc80b0f114876034806b195d486e1f78523088148663588083010a310465f9217a2ea0bec90ac0350551484e17d82a8a33b074c0ea8c41233a3082908c4cf19c9483e30a83ef0aea122a906c08b2339482e0339200a3df131466946cb81fe04244d38c3e801b0a1c00686cb07cd478e0028150a2f303d4262874897b313145d74bcf82124802485c06702a11b2e8ea91a705fe01c435886af06da0f6c12880cd01b607440f881e90072080410481cb093645e43658c6118822f3c63e8cbf19e2339c0dc85750562242a365c06723ee478c5ec86cb055a0abc5e34bd985c631a45ec8c4b1a7e03c40dc84d123dd478e0e586af179631e461f8c5f199e335c15981b90aea242a8bcc1ed019a469c8bc8c1e801b0bfc03891e30019482690280c0a4034804060520790161c1a902c7072407202c37952018da21bd28ffc0ef19d51d2606086f7060e1b4e3698748a3fb47ec62881e3182947ee0ed81df186147e630a8c2aa3ef020c0428c3ea3eb03d40768baea3e718c44ba51f1901e1c0a8f7c067236146fe060919ba3361b62006c00d237d47b607880f518d5476e2918158a37f0f9c683c2ff00e20db4128400d8d660bfc044882505a60a1c3578023006a00e44d391db018e036c0e881f1016602bc24d81c9093a06d400681ed1a0d003601a89a704021acc17f882505a6021417491ed00ce00348f78c4119e2339c08484d10aea185424491bf03311c4e3fc8712a3df09c413782ad0d9633f40ba8baa8d970ba404286af099618544d982930e661b2c37880c101e230e42ba8c6e801b31f461d8c5b192e323408480f10019476e17f86b123b60f6a8f6c6b305fe209416986b122f20f6c1b6837b184630841378c1aa2f300d44d380390d5e036c0f881ed0936308460d8c15185630c415686150aea26ca683cc1f18be32fc61f8cd7199e03c417180830212003626885750019209635891ec850f1acc3588287104a02248bc91e505fe341c16991ed84220aa28f3c1b503e9341e8bc83dd1a0e327413b8d58a3cb45e464e8cbd04c235628ccd19918e91b46368870902a145e6412828705860b2466d8cf7010a0b748bc81d103e207b40f48d57186e315c63a918f00ce03c406091e5197a03c413282631772341c8f391aea3d709441a88150a3d305a46095179a2f206d48dd8c57104a0a1c1648cf723ca32f413282631772341c8f3c17518ea06dc60951e5904a0a1c164807105fe478e104825123b70db41f3519f83b605428bccc75104a0a1c1648cf7233e03c48ed82ff197a01a48f1835104c6341c1b78c3722f2477a8f1d1db05fe32f48f18bb900d203744128287059233dc078919f0586336c16e80850d5e46dc0b781f5186e1c6c8bc86c70dde1c0c0608153231e146c2d68d56a3c7209414391db05fe32f416491e184ca33da8edc825050e0b2435883db23470e6c1f34825904a03348d1482597ce0a1c8ea8c7501ca0bd404091db19b620948d180d303e207b40f48d57186e315c0dc810900ce463c8cf91af01820b9465e825106a2477e0a891ada35a1c0a8d1c28723aa31d417a8be705561ac41ed8351234606d40dc91bb18ad468e072919f010207d438d871d0d8e1b2c38186e5012e)) (q (ReplayFast.packedGroup 6 0x4a9c62b528b84164a2a953c3ab19b54a9624d8ce68eff202c3bf52a384160b523c7c7770f1d4a8604486b105820a92916d22d01814a7e02c82c3253b082c11b529b8de20302887c0c109c2443c377529985ee193a94bc0eb18b94a560818101187a483460e529383a246ec5ec5291997e0eac66f528f811a275a946c1b5037229445e8528b8d62023415f82a6a50f49440fa521980ca31745e480eb03ea00fc90c87209a0f0824683528580ba495e1048236a48f19cc3358604a46b0eac0cb4bfb807e01045f88bbd14a22fea90cc0750ff21b7a8efd24f0dcd46760848150a3370eac148518b80e21b1a8c3c0850521460631e91798d66193a677d175021e073a398c08b0d5e1ac4010805d00b21cc266ec2f10551275e35889d697d718d419b807307362dde90686770cd605f45f283868ecf204c3b3473580ca03ac0ea91de8b63481c38f43378b620cdc5f58b770e6a2e225bbc6350b62310413d839b18851cd60ba83e68b630cdc5f5866b0cea1cd40bb8169189e30542d88c51143714e43578a1a8b6319ac33a85b08e6b2e2439a8aa387ba310c1408c5495131e2421e47358c6a19dc335873507360e1a39ac3370e6a2faa531c7af0eee1bb2375c7370faa1baa50dc5b70b45281e0b78b88866f18d41cd83e70242281c6218a1b03920cdc61d8a630ada29444c6895694a302245284a63839223fc4b2898d14a303e4164923494370484331866b0cea144c3548b27024607244b24a07824219dc331834b14421abc50386630cd61aa42ad856d1402168c2c88c508dab1b543d749d784220be415449d1986226163608c369253306c1308c3490ff0bcc128472f8ffa1cba412c0c1233601d240cc021009e1cc60e781b08c6b18d439883c707c20e9c1e58a728ecb05d41f0473582d60f82398c6b10c6a0f1c49483e08d8f0bcc8c446358d6218d4516876510321b1c4c28cf88d8f18d4358876513ae28b440c887f11021b1c41281e907b60bfc17a89d10e621cd466e825b1901274631a89858d6224a61d38ab2904b1ac4331867517d6072449481231512144c2b08aa28d8f1acc5f28c4307ba31044c28c3b0442096c3638c3d05a60bfc412498597ca0f74620918b187a09940ba8b888ecb1ac431a8a2d0cc619dc1d0834906961d943988c448ecb1ac444086af143518d631a8cef071e1d9410e91ef16ed1d963b286b10c6a33bc52881e907b60bec5f283dd071e198c33b86b3069a0b4c4e8898514b30c74110924694a30f748c988691882294417d82ff060630fc67a820504b6495c61d4a518d5e296433586b10cea45dc1ed81f118a21644528918114c533be31a8a730cc619ac354856d14c51d963b283e096ef0e844e847658c6a0e9c53946358eca18d439883e08e6b198c33b8c3d194e2f941a588188e63461c1f391b705ea07a40f68c43182a0d5c8c48c3c8c6b1d9435786b107424a1c8c983dd250a0f6c06780dd05b60bec17f830319ea0a1c1229257241a269c01a8021006e03fc11b849b05562ddc67a8069050e1cd439891f504ca2e5c5c381d50c691cc690c919d197e48445cd829301d61cc239accf500d20a1c357817b22f2308490c919d197e33bc149873510161c1c0a9851b0a3e16b467851798d5e03c48bc81d503b230c42db85a8a2f301a431a8ccf010e45e46695257850e30e46208c3f01e209945c4925700a618d40ba82ab055e07240578bc0a50b4a1c0f481ed03e24a14628528787421d949418c45029e4a2c66f81af03d6344c942c3a7250d06be04586af0d6206cc0d780350042043c9428236a5170c141f145b18a3e163c29b85b116694a1616481ce99eb485c65147658cc619dc3b283a10691286e097813b03611d963b288198cc619ac1c7839114421aa42b68a0e8ecb1a3418f86630ce61acc40c83af0eca1da440a880d0e9a1d7419c8363044a098412d8a1b0bbe2dca50dc6630cd61a9c68a83dd19e92066510868d063e19cc33583af0ed21dbc40687790eba20641b28363029e090c124928514361b0c3178600a50b1abc503866b0cea163c2c88a01250a283a944c6630cee33e46218be506954a1e3578b570cd619d42c78591167e46045b552858aa614da37bc6f701814a0e622920d18494a06611920d188549fe18e833aa4fb0c741d7527b8936343293cc2a9198949de18e8338a4eb34342658d16a4e3022c3589270a4e707a41ed5271854e0a9401a80d922e948360f3920ca4db022c35786b124d949be04586af0d6200fc0208bd317fe49b608781c5036149ae18f83cb075d49a661f86151895169e2d38b88a4cf195c32352658d8e498e18283e6a4c30424924525f85ba0b7c64f51db89ae16a2365c06719ae333436581e323b549762668caea4b7164461851778d6207b41b783da993703dc9144be5821e269a363c3050d8e485c18183a724b207a45f281c9027205d4182921722ee326c1388bb6993732ec181925901a60db41288209193545de139827f17262e3c10489c497cb244c06d80c7019a45dc0ba919517ca496c0dc8b8b04fe31ca92dcb8904fe31525f2cb8104fe2f928cac0c7019a46528bbc6af0d66263405780b5004a016c24d84b2931b26348bb8bbd036e2f028bbc1bd03722faa4c6cbed187206ec5e146c7871e1b1c181917702ea0e841d3925903d207244c68912a4b31ac44d9498d878e) (q (ReplayFast.packedGroup 6 0xbac12f826d14b60a9494a8109233a1cd438381b50372202c3b883e3079e0eac5e58a5118f14a5623f8c5494b749b488b8265029e19dc335838d08fe036c06c867314b63104188864718ae48e43048a6c94b7074417580650d5e04248ce87350e0e202c3b883e306220f3c0c88a5aa4db445c23f81d101b2019461e8ca90212467493687350e0e2f240da81b710162fd43b89195252a327c173929787560f3a88bc47f01d6074406c9117187a32a4041926d17924a5c0da81b717ea46541559295193e0b9c1d583e314a231dc10182910e66204438e81fca52b4a841619294a52f49b45e4847f187a03ac0e880d9019a1ac48de83ab193e0aa4950820b252b328c93cc27118ed49b623f8c3d010603ac0e880d9019a1ac40dc81f5237a1c841d587f9193e1ba415282ab007e025a8dec109010646f288bc47f01d6074406c806506ba3114041810924da06d40e481cb03ea015c1f1871f0e424a8440587f9198a1b7438386f50f5a0b940a980c1222e01d421b8d0aa22f031c0668043008a321468482c9016612742568d0f222e3432936c35d2422053c8eb925d007e010c5e98c8514a20994958525d88fe3114084808301d6036c06680650d5e01d436c880f0d8a006c1f4849b1a1a0fbc685521181b203343588201040a49e28ebcd0f08a2342a8c4c1790b6d22ee2f3864a8e63336c9458c9c8c67074406d80d918fa081417280c1049648442f3864b19ed11fe0e880db01b2033435786b103d611fc31991890e6232dc62e925d193e49c415482ab006a00e40d8849b036a32c404392bf252e07d439a8721252a1fe45fa86e924da025c5e447318c6607ac906928f23ae22ec95c8730917719ac33a8085199a148c29e85b311751cc68eb928f0c6607ac0f4920d03a201943988cc518be03ac96192af01814b0e947866b0d6219d42d9853d199a148c1e68a8ea55f18cc9478c5f01d646249614731a576462431981e903a20194398800524de054417392088e634aec8eb91890c6607a40e880db01b2034c06680650d5e1ac439881b1006a00dc07f849b02a21c243fc86f50f16030417382531a1a179c90d8d0a97db0b9c16e8cde8e63475c319818917d607ac0f4920d03a2019433586b10cea1cc495d8bed01820b9c14685b30a7a342c955c523151d2fb68c4863303a2019437786f3101e202c38d870702a204049578bc324da2fb2398c1b503122fac0f481d100ca024407181cf258e0aac14482b101821bbc407871b25560f84104873113894b1e07191d7231218cc0f481d100ca025c37386e51016204438386f102ae030429192c585ce342a8ebd28f231218cc0f581e903a201946898c6f19ae03ac04282e723ae0304961c6ef0de6203c405871b0e0e4aba8ebc1eb1a6213046a35189a3ae07ac1a8847f196e462464b82791aa94ade30a8d3ea3af11fc0e880db01b2033435786b1256e4a5c62e92bf24ba327c93882a9055600d401c820b0362126c63b81b51962021c8eb88110dca025c5e492a104e2328a92ec47f257e49740f48ca9252e0744032808505ce0304377880f0db232ec03a846919654afe01f8041179249b45fa52b7a56e4ae626184cd1a594ade0f492bf256e09e468a52b7a57e4a3c95b92b8a5830bbc66d52b7a56e1e2440586f303a2019404282e72576030295fd2b70f12202c379835103d207440329189257e321462d808505ce03ac06052bfa51e462463c52b7a56e4a3c1a881e903a2036c06c80d3019a019435786b104a200d401c81b1093606d46348d0d199e03ac04282e723614ae613c8cd8a31303640699188a56f0d4431980d901a6019412882570412179c90d92b5991609e469a52b3889610f24c2c5e704a518ce90681eb18624ad40f48c2508fe30749478c1f05ce305c07581d100ca021406086ef101e1e9c61a8c29185a115c270447f83d607a490681d101b60364032847f0c66305c6128c3101d60bac95a92b3256e0304379880b0e4e097c60d928b183e081412585e70c962612959c1e907c518ce03992b30c6603ac8fa8c608c674acc23f818917d607ac0e880db01b20194132825f18c231f431987f90e121c8495744d189a2463a959c25f04da4aec0f580db01b24acc95c92bf18f2325c93883110c8e1b0464e52bfa516336295ecc5f2516316a95dc0eb01de31aa95cc47f03122fac0f581d101b6036403286330ff21c243908c73255f074406680650d5e1ac495752b388fe06245f581eb03d2074406d80d9019a019435786b118ca3214075928b198a18cc3fc87090e424abe0a881f501fe4aca23fc1e908fe0d748f3c26d1a29471606091c503f911fe0f483e3241a4abc5df803f03d630c495a81e9184a0bac60b80eb03a2019406c92b701821bc440886c90dde203c38d86e303122fac06686af0d62091423f91e7036111fe9068c1701b60334357803701fe043c24d801b17d230ac23f81bd01314abe90681eb18624ad40f48c2505d6305c07581d100ca036495b80c10dde203c38d825f18364abc52852b7810a020460f92a1177d4ad62668c28a56706d40d852b199be0d7461052af836a48340e892ad83ea305a955c1d103ea316a319c2e5040a021437a87290182092c2f386330c96463c6ab51d18d620bd493947c9803603043e486c88e6f1f5439b4c7d8d6231f465f808d23a14aa617b864aa54f) (ReplayFast.packedGroup 6 0x204438783ab032e005c08492f108aa11446a28c2d02da040c6044c01a5c2317a5eac47f0c664a3c8fb92dd03a2019400c92c101821bc440887330e1e031c06c80d3019a06d488b8bd5131a316c1d592f3033a0054081829118020aac02d80ae98b7317c0db8bf697ab445c0da847f0c664a3c8fb92dd03a2019400c92c101821bd43fc87730de22044399870f018e033497b83ab25d6067462d8017002a2f5414882ab015e4bc42288bdaa5ef06d423f8633251e47dc96e81d100ca006496080c10dde203c36c92cd19a6317c22881b91796294463c804300e9445e0da847f0c664a3c8fb92dd03a2019400c92c101821bd43fc87730de2204439992cd060a06449758c5b25ee001c0218bfb18f22f1c88b8290a5ef11fc319928f23ee4b740e8806500324b0406086ef101e1b6497b8c6b08a201d297bc47f0c664a3c8fb92dd03a2019400c92c12389475e10191d6a5eb01940a94c5b8372317c62d820305620a425eac633251e006496092dd08fe47dc0e880d901a6017c02b92f317a94bae319928f2582074406c80d304124bac12852f188fe18cc94791f725ba074403280192582030437a87f90ee61bcc405878901b2034c97852f380ca030437a87f90ee61bcc405878908960fac978c43d25df179c976c25725d70d441e752e98046094a973c633251e11fc972cbeb25c749a462b448b8c2a122a970c1d103e94b7e0dc81f4a5830b9c96049858de6202c3c483e900720194225898508794b7600c8a7b899e13046a64019a59a18cc947847f03a2036c06680730cc61abc33986b30d62006426684c70982351c6698c4d1a9634ec0f881ef08ae125c24d8c6b1a1e30b41f883ab08ea177468f84bb237a29ec0da85cd14a2324200cc0db01b2192c2f3863308fe4a3c8fb81d1019a0194357801925ba33646a582e708a2030496a86f309ba202c24e8789092e10f41f78d40a5bb006406d80d90c96179c23f8633251e033403286af08ae4b7496f843d07d20fbc24d8c68a5bf47dc0e8878910161bcc06082e718bd4b7603280cd01b60744319928f08fe47dc06c864b0bce006422b92d509c24b7400c92cd08fe18cc94781d11a8e334c62681ef075630b413c91bd192206d40dc8a5117b54b7603280cd01b60744319928f08fe47dc06c864b0bce006422b92d5078e4b34069858f03e6138413c8281192233fc1b886c6a5ab1abc3d587af10161ddc3c486f9087a03041f483ef05ce2a8e24d8cce80334b3423f80191546311200cc0db01b2192c2f381d1003234546a581ed03e2114461a92d51aa9006600c8c65259a0f741408c62a4f7204c637401988ae036c06c864b0bce019493d858f03e24b24687801925b710f496cc785101e49763d384e08033002400c925ca4f74b3493d8d1307ba0a04681527b88ae036c06c864b0bce0744032927b03da4b6496ac10925a949ee06d80cd0d5e343c27087ab10161e2421e83e907de49ea96cd2cd08fe07cc1ee828118454b5e92787aaa5ab01942918153225610fa969c2e70756005c00c819d090a0a5a968c52324914b3e319928f198a11fc8fb80db019a019435780430406006c14983e90c2a49ea966c63301b603649638647001a0f8a965d2271a6e131c6a152c99a2607bc61252c78d66195a961c6ef01814afe5f682e119894ae623484e08c674ae431952bd88a2138295cc0db01b2491c32552b38aea31861d58a948c6718cc0f68c61231f463c17682ef1951463e65e82eb1a2d318695d863303da318406c80cd0d624acc65e8c751a2e355c8c78cdb0552082c12f8c9ca31f11fc62b808303a201948c780c10de22044399870f01b6031c06686af0756081414882ab232e066c2ba8d43092e126c69b849d07e2349c22591cb1a994ace95d863303da318423f86bb196e344c62892b919ae0eac95984cf1a614ace95c8cd7040a11fc628808303a2036c06680650d5e030437886f31022202c3998789052e185469f849b1a620fa41f885f12566348295cc0d9019a1ac415492b18416097c64b52afa516097c61d52a584be2f1a94ac5f12565296e22884da8c6718cc52d4c618c6607bc52dcc1d04da30d231cc6730cd61ac43048aaa8c6718cc52d929508fe30e412f826506ba0bac0e880db01b201940418c6125764af410283ab079e1dc43b9880b0ff21c9c31c824b117631d294ac63318ca18cc52d826904ca318c1ee8c60902707c463248019026200432f5217840a0eac8ebc2ab05212f4640587072339296e62e863394b618cc5e883dd194e0a0465d4bd194b618cc06d80d90d66328c1f39267242d18ce0f880eb08fe074406d80cd00ca1abc3198bd123ae1c7c390880b0ff21b3438386f5252a09941238245188233c404181090182006c26483e925494a5607581d100ca000c002815304ca091c67880c10a4649b62618d2ca3af07448d7c0eb03f9445e155919497a318cc1ab81f107ba340c5e8825f19012f4623f8c43010603ac0e8806525164a3466191af05ca4ae4060463388fe09943198c4104d20f74621463383a209940758065010604248ce87350e1206d40dc87f90dea1ca412f863307ba445c1348bd0a22f29441348c8094b703ac23f81d100ca445c936826514b6311466f8109233a1cd438181b50372203c8eb8bd30db201d452880431909296e0e8911724da036406680650d62)))) (q (q (ReplayFast.packedGroup 6 0xb7467883dd2623340c1408d54a45712fc915530f86a234fc25f80ef010601943c4878b10161fe4379870901820b9465b930d86f64674319530b90ee34c422880cb01a212fc0778195010601940ee930919ae0b9c915c0c10dde1bc440788110f4e1ccc26e849d0902127c25082951a422f84155922aa6131ac497fc9d72561338e03284cd0d9e01943c4843d089632b41328ce290ef21dc18082f705b6037406785750d5e4ae424b849d25fe4c1e659930584ca33aa97fd2cf25fb32bc97bc26519c94ae667391cb84ca32c243bc0190d5e1acc97b864710ee023c24b92b90935347e2258d1e90ef4bdc3238195239615d400c86b11a1a4b1c97d85b310ed4bee8a383dd23554bde0ca91cb0aea19ac358867509aa34a497b853d0c66148c2d98a8ea397006435786b32396023c26a84970936191c95cc02d07e24bf406f51cba3960b9c97d51cb8aea1abc8e592b9011e1354016849aa5fb4be425d52fb8aea077c04180651a7603bc26180c10dde203c3d38d2925cf130c07792bca59b001403a52b98aea472c97892cd1999472e3588ccf154702344eb92b8832b06440ca92fd1546472c18192ff1a25472e61880190d624bfc68983db06a21cd46374aa39546020c35792e7011e135424b849d25f60b6c1818d0f2396342a97dc6b325ce023c35784d5092e126c1f884bb005a4bea981c2ad24c94b9e551857525fa06540c880190d6218cc686830307b60d4439a8c68954715d435786b107564b9c0158027005a035406b82a915454bf600c86b125fa4bfc689830322ee0f6c1bd8cb7260309a468152ff8d620eac66b808d13ae0bf4958c2a9256232da97ec06f25ce4bf46858303003245dc2ba92f7011e135406f8647062a0f9a97ec57500de4b9c35792f7011e135424b849d25fa0b6c18192cf1a1d4bf6359857525ee023c35784d5092e126c1f884bb00de4bee00c864701be4be607c8656a5ef00643588d0d060645dc1ed8cfd06f609a465852f381f20f9a975c26919f94b9e2ba86b107564b9c666808d13ae0bf4154820b25d64bc6358808d05fa0aa401c86af09aa126a975d2b719614b9e1d592cca5bb0bf466952cd8aea006435786b30d624b1404784d5092e126c24e803907e212ec96692cf19a60bf415452cf8106472e077845123954b3635882db05c2037c15480f9197d4b163588ccf011a275c17e92b9855232c410592b784be323223fd28f19a507ce6ab8523186d006695d847f003207cc62452b587560672956c00900e949b60da81b91796294413a8c78a46b3314907ccd723af1b0466d4bff9a160eac5ff51958d824ada4c2c6f9018118ce6188575185507ce0f9898503de07c400c847f0c664a3c8fb81d118ce25a48ca51bda58a4a3c66651959852333468581092469309e69b84c51a59308e40586cc98034b049794bff836a319c0db81b918062f5c528919523ae322a4c2c1b500324b3463381b917ae294495a41f3930a4b3423f81f307ba006469a828119f52616319801917aa4a3c4c24bd5a4da34c24c2cccd03da342c173847f23ee074403280c10dde203c3d3898495371b0469b49858032204e69a92b91a59006623f8633251e47dc0e8806500324b744098c57187e300417480c090272f5400c8633251e1abc35892ad10262a6c4c281f1198a345c97886151a19261635792ad0d62204c54d920f003211fc339866b03e60a1c31885ff1531204e956920f17aa07445ff898503e2204c8de8c24930b483c96e801908fe18cc94791f703a201940f98287130a030417492cf0212307a4c2cbff184e04244c24bffa41e4b7400c818f17fe07c49678c22a55b4bac9078bd525ba006423f8633251e47dc0e8806525f24ab406092f70d5e19ac33a853d03e64b9c14352ada41e11fc319928f23ee074437786f1101e204438d870f0332042495652f9a5d6483c5ea92dd003211fc319928f23ee07440328195184e030496792f783e24bce66282e91a2d4b3e319928f08fe074406d80cd00ca1abc0f9828705d2307c66b85230aea4bd4667870909361fe41f483f10f1610ec2258cc8984f1bcc40587070dde203c38d920f17aa07440fa92ce930b483c96e863301b6036406980cd0d5e30c42ba8c2b093626141f88c26a41f2f5496e801908fe18cc94791f703a201940a781ed2592331468b82e901821bc4408879525e2483c68652f188fe18cc94791f725ba07440328bd50032345c66282e90182036c06c80d3019a1abc24d898507e23422975c191031a2ffc0f8801917fe0a1c0f68633251e1abc33586750a7a308c973c2e9183e335c29186371659308e5ff81ed259a18cc1ee81b517aa4b7423f928f23ee074403280c10de6202c38392cf0372308c97a85231a064b865f08a5104ea325a611cc23177e294413a8c1aa59f0744032927b182e445e291815297ff06d45ea92dd00324b3423f8633251e47dc0e88065198a345c63282e9036e06e40608bff17a61bc452891951022321415586c90e664b3a5ead2dd003211fc319928f23ee074403292c101822f5460049d1a3ee445c0ce810913a1445e95383ab0d82335a600d2dd003218cc23f80db01b2034c06686af25ce126c4c283f1188d2f5623f8633251e47dc96e81d100ca006496080c10dde203c38d8bd518022f5423f8633251e47dc96e81d100ca006496080c10de2) (q (ReplayFast.packedGroup 6 0x19435785ad0a3610ec2288cd2a60b4a3c95e8cd2978f478417781dd032a4cc423e92fd05de0774548d2b90106019406086f310161e2400c86af07de2a446518bc701ba16b428d843b08a232ca5e3c08d0d620aa410592789523019406086f310161e242f8930b260911f6046808300ca030435882f12516338c15282a9055608045488d290de2204436486ef101e1b8c041806519162f5c021847c9523020c03280c10de2204436486ef101e1b8c5e3804304be32c45e483ef15212f1e37888110d921bbc40786e3010601946468bc707de00fc548ca91012d4cc6177808303ba019406086f310161e246678c9f199a4b762f8930b19a547860ca92dd19b602344eb8cbd23c24c9666d808d13ae32f412f8730a5bb4c949478ccd265a4b7466c878508ae203c3d384e119a54c9626b931f264a4cbe64f8265197d4cb69948d29265712fc6965329898e130469d532785c20bac65153258d660bf493352dd8d5e006426b85ad0a36019496283ef088210ec2f3845125ba192a98fc4d7193b19cc3358aa385ee181432546cf82120d749244195832a1b3c64e8d3115464c7c4b08d1324564ac66ab82e9099e020c00c80650d620304379880b0e0e4ac465b82ff07b60d441bd9321a33a30c24b0d31f010607741d58961264233c2991c6b30d62194c3188ab0a64309fc6aa4961a642355c69884cf05d2019406086ef101e1b64379880b0f124c8c03886f110221ccc3d382f31a8e258498985e704a60804318829692c3023c3578960a647355c69884cf00ca32dc2f892ad08792a8e3678c9d19ae023c4eb8cb726462a8a990d3211a614c8e04782f126114c862288d46993b1b3c64e931f81de351a987ccb71aae19cc33586b11a624c0630492a18be22aaa671c2f1254132760ca86cf1aae34fc26580830312006403286b1193a344c6718cd705d24c0465b82ff07b60d441bd91fd179e18ca980c6cf25632a8c1ee930099c71ac404689d705f64ac264ec1950d9e1af46ab4aa384ca33c223ed111012e11f4548c18f00351b3e95d86cf032a2a8c6718c9d1a2e0ba426881df0106019406086ef0de6203c40587a70f124c3c0068d0b1522343a987c19509a2020c0ef86cf1546338c64e8d1705d2019406086f310161c1c3c486ef101e1e9c38d80190d620bcc98f8d0f07b60d441bd919d18594a560328d2781823426377880f0f4e4af2671caa3032a4c3c6938ce301da03bc68782f519d5338e0ca8aa3261e349c68b808f0d5e037424d83f107d20b6c26881df0106019406086f310161e2468482f525fa338c2f88ca319ea09ec6534d09832a345c0328d0b19524a546844d27811e1abc06e849b07e20fa416d84d103be020c0328d27018203bc98cc6c11a99349e36086f310161e2426880651a6e349c225859108754c3e95d819509a2020c0ef86cf261e345c174806501821bcc40587270f121bbc40787a70e362a8c98c931f952207f46335319a63234b298ec1f518b94c6e1a883daa6330ba400c80650d6232cc68782050be20f6c1a8824aa61f065455186cf193b077c04186c119394c361f892cf81f212ea64ecc9d222703bc6a64c9d85ce134403280c10dde1bcc407880b0f4e1e2469b84d11a9a2a460328451011e1abc2c8843b12c3136c1f4849d09311b3e0ca84d103be020c00c866b0d6219d464e8d170d9e4a3c6668cc505fe0f6c889835106f6307c29e8c5f0212148c39a9249032218dc54846cf993a1b3c4b082fb05e23486654826519bd25863678195193a345c551808f0d62444c154820b12c2463c17182ed194631dc1ee8275194d2586357808f0d620aa401c8499093a082c15282ab0cd619cc30484d103be020c03286b301821bbc40786e30f4e444469092a1015a194c4b084df196617c46964d17850e345a367cc9d032a13440ef808300ca336c64f8cc505da4b3c88986cf26194b3e0ca8cdb193e0bb46668aa3011e1abc06e8497093a4b3a986c70700321ac41ed83510d9609a460f917719853276551808f0d5e327406e82db092e1274987928f26194c3e64e930f05e24c628ffc0ed23fd4c660ca86c1262f478465e530f9546023c3578c9d01ba125c24e82db261b3334967d2cf19a532760ca9113193a475e94791d6a22703b407180ef19a633ac9508bda993b06541e3918f154613440ef808300ca0304377880f0dc61b0464e5111807e026a690d2a517913276047808300321abc3588cdb054a0aa415580390416126464e849d2226010c04d8be6954706542ba8aa31a42343417f82f525712a8e2ba8d3b01de06546a184d103be020c00c80650d622a8c66782e901821bcc4058707222221dc68683db06a24c32888ccb10d8244446864aa38d622a8a888c26904ca33f41ee8ce69a4315d443bc6c11a8506563578877032a023c26a8497093634c424e83e907e234842258d47261e1304077864b0bce13748889312832b21dc0ca930f85ee0c0497fccf104ca32da0cac8771a8e065497f8cd72456192c2f388771a7e006435893151a260f6c9878d31261712fc03283ef26154c5632585e7097e03bc041806505ce030437886f31022202c38787330f124b4c698931380ca4c2e228843ca5ff21dc358808d25fd065643b8d3f1a8e03440658d312616344c9848cd7032a48ae0e98c6e832b114443b8d3f01de065404180652456) (ReplayFast.packedGroup 6 0x4a2c2918c1b04be307299dc6f310161e24377880f0db21144260931b80ca4c6a962c4d503ba13040ca808300ca1abc35985b32676030417382eb258a327c67184b71792128457b533b89aa035c22884c1032a006403286770cd61bc4379881110161c3c3c4933508764c4c28d933918b6059c1cd8384a6734ce42f68cb70a46307299ccd550a4630d299bc0d70cee19ac62d816702e60e1262dc1dd01ba034404186b1006a03fc08682a9033a06641d58c5aa66b07740ca8083002e0fbc0ce83ab2589065695d8194a4c3333461482e924c14cce00c866b0d6219d41808d0b07b60dec994c5550a714c8e35785a90b5a19dc33586b105ea0f6c2db83dd0a5a0e22902c0c1240a054a98ec6b324cf0c0c933531b80ea002421d4cc98d66332298bc3e907de4ae469d4d2186024b7214ac45100ca4b741818d20832b1abc0ca8019052a16a497e85aca60f062435881d317b23194980c37b07b54bf62aa85b6a5ef15442db52dd8982192c23ec5e708f94ae63578bcf811e126a23ed2d9087d0a5614a819509ae11f46858bcf19ca003467ec265195d2f3e00c80dd0d620a540ca847d1a160f6c1a884d71a2e12f4041806518ce074c67e928f06f633345e78c2899fb11f414a8d0b07ba2ac667d8269195d11f614a819509ae11f46878ab119d6003465dc26519652ac600c80dd0d620a540ca847d1a1e0f6c1a884d71a2e12f4041806518d6074c558928f06f6334c6168bcf85d22f3a558c47d052a343c556c3dd150b33fc1348cb288fb0a540ca84d71a2e134c25e808300ca1acc358845108fa0ba45428653155a003468686151562064c8874aad832a135c3598a850ca60a5468b847d05d2134c25e808300ca1ac495c86151a1203040c98ab0950b0a540ca84d71a2e11f417484d3097a03740418189003201943588a85155a34341ed837b06a22f645e78c2a955b2ab414a819509ae345c23e86b30d6218543278ab0955b12f40418295032a135c68b847d05d201940c98d26950b0a540ca847d09a62a145568cb11a1a09a41ee8cfc955b065426b866b0ce6182414a8d170d62185455585f10bd232ea542c295032a135c68b847d05d2134c25e80dd0106006403286b10326064406086ef0de6203c405871b0f121c9c98e82050be24c2c125931b1a1911f60ca84d7052a11f4542928f001a3312542c19509ae1acc23e8653052a345c26984bd0ce619ac304932f150a064c9918a918d622ab2542ca910e070b8c1768ca28dcb099464f447d897a032c06e80d1052a006403286b108fa4a3c66283db06a20dec62f8837183e042439a8151036a06e462d87031796015c40780b10f4e127452d447d852a065426b8d1709a612f406e80d101060194339866b0c121b945428a8308fa338c64f82ed25ba20dc912447d88fa074c5e14a838d66024425084b715052a163588ccf247e0a941888aac95071ac4542863115051b9614a819509ae345c25e80cb01ba035c0688083003201940c9819125ee1b9423e8ce3193e0bb48e38c5e88fb0a540ca84d71a2e134c25e8bcb08fa2f2297bc295032a135c68b84d3097a333c658847d85da11f2372c03f0942026437288110f52296a14ad2bb05294bbe03882f301bd275e69d8d4d0c2a275a68fcbdb19c6334a613ccdb19c62f9a4ebc6730cd61ac49808cb2852b065400c829509a6275c68f8c27244e34b4967c6b3098a332469b4c27832a134c6578c27193a4bda68fc9d7032a006414a84d30d66133c2608d4d1a3e0c0491392669a3f134c64e930693af1abc0ca8019052a134c2d6851b011e126c1f883e9092e12744eb82e703ba020c03280c10dde1bcc407880b0f4e1e2468f8d1b1a5a4af622e84daa44f023c357849b07e200b424b86b305e64b3c06f4d1f80ca296c68f843a852b0a549948d29052a4ca49954295852a275c173808303ba0194409c0c10dde203c3d388128d9f077404186cea3c309b46a5517f89ae34da656c4511a752a8e9779312852b1af40ca86b3154632b414a8d4309ae33261809266852b275c173808303ba019406086f310161e2437888110e661c3c0ca80190d5e4b4c14a80dd060216b428d917f087532b655192b913ae0b9c04181dd00ca0304379880b0f121bc440887330e1e1bbc40787a7075606549698cad260d2a8e4eb82e70106077403280c10dde203c3d38aa305e60a5495e8d3a852b01c44eb82e70106077403280c10de6202c3c486f110221ccc38786ef101e1e9c1d5819500321abc35892d3178e11449858a5b0876179c24e84810942146c9748881052a16b415580cb09ae02cc5f34aa3832a19cc3358cc91a86135c5514cc993ae0b9c04181dd00ca0304379880b0f121bc440887330e1e1bbc40787a7075606549698cad178e0bdc6a64cad80320194357845114b610ec240851b052e16b410284d719792f1e00c80650d5e29ec2d6851b0882179c3258d4c94f7135c6a649d783ba06540418bc713ae32b49788a7b184d32b666684c119a5275e357801909a616b428d808f09360fc41f48039078e01943588cc913ae4bc4154918f05e20304379880b0f124c5c97e80650876110422585f11959332635784d3011e126c1f883e9092e12746668cc92666112c3c2880f0f4e136c6694bc7a3c2489c8f082ef03ba020c03280c10dde203c3d38bc7251e4c1466653338032))) (q (ReplayFast.packedGroup 6 0x4a3c0ca808300ca47841438aad23ae134c90c82e901821bbc378880f10221c6c3ca848b03fa31a2245c3ef09154866244801905e61ac41ed837b06a20f749478c5f1986307c084926d0e69475e9588cd6955b11440ca808300ca19ac33a858f155a14f417480c10dde1bcc407880b0e361e248eb8523242f07f460b51d78d5e475a8f0caa30912006417986b107b60dec1a883dd09ae47846378d031862042439a81b503724b828f0caa30912006417986b107b60dec26b85b3078e4c1c9478195010601943578aad23c203048f3828d168d479e35786b11529478626a8aa30912006417986b107b60dec1e3930700ca1bcc405870723c230ac0849116a3c31bcc40587890de220443ca84511546122400c82f30d620f6c1bd80cb01a201c40ca808300ca0fbc985843b090e179c291849d0942190c9748bbf196b0c440594aad8cea19ac29e85b30d5e307c2918b2a95472a8c6858489251e2ab455181950d5e1acc3588ccd0756193c54e4aa389120bcc00c8aa317a707749834aa389124a3c5568c01032a020c03280c1196a1bc440887951546344c68b84d31a1a0fbc5e94aa389124a3c5568c010106019406086f50ff21dcc379880b0f121bc4408870f05e601c40ca8d090756067400b8aa29a131bbc40787a7260932d62288aad09120bcc03881950106006403280c10de6202c3c48d091a2e478465a8cf923ce179c129820904ea32128f3c06501821bcc40587890dde203c36c8451255a4c4a8f0c58f0d5e19ac33a853d184a148c8ebcb2d0c6210fa684c08300ca030437888110e1e1bbc40786d908a206549a291d7091132d6179807106e221fc12b80350bce059c28d843e955b135c5fa8aad18c7342c35f8d3097eb07740ef8d12950b16cc5424aad89ae12249478195010601942d98d0901822a1635786b1152a2d1c14683cd19891b76379880b0f121bc4408870f26164c4c99a8d0c8913006424486dd097a2a1464e82871533133c6964a85897a13049918a9a8dbb1b742448019032a1abc99185b3118a4bec5a446dd8dba2ab424446dd95321b740e98c668dbb2a6424486dd050e2a146574a9989120f7454c81d318ba09a46314a998cd61b74339860908a2122414381951532317455884d319620fbc5fa82e9193e338c5e481b924312fd62448c5d05ea00641ee86dd050e032c06891ab032a020c03280c1238e1bc40dc881117921e54671848b193d2ac635785b3168e18c45a24a9989122a161ee808300ca0bb406086ef04d2097c4078c6319021c6c94681f48dbb12241ee8a850912135c4d883dd0dba2ac24d8c1df24551b76228848909ae16cc33586770d620bd400c83dd07b60e240ca80650d5e26c465b8c5d03fa058c38f8b2b1016147436e8cb500ea05b40208bf49363122426a80d105ea0f74041929505ca2a6497583ef13624c2a54cc6b10bce17b43218311054a33624d8c19501061e143c3880f10221c6c3ca8487094223249458ce3254923260fe8c5e918f345c65486af0ce619ac35885f10c12231c4648b4f1532037c1788b51198a0c2c14589b093a30c4415244898912478465946cf8bda352a244c6cf091232a44e880190d5e479c2d68c9d0a36342c22892d914b5479e0ca808309ae134c6858d171a1a17c41f7930b17a634be3c38d2790221e52244c4890d9f12f426084c5193a34da244c9d1091232748c786ce98b7023417880de8d9f1abc00c85ad0a36327404181dd00ca0304379880b0f12296c37888110f2a1ccc38786ef101e1e9c6578d370d9e30a42968d2f08ce136c24e8c5b1a52346e047849698b706540418d270942122c5eb8ce31999296e032845118b512260ee89d1032a020c03284d709a6463c06086ef0de2203c40887a70f2a12246578cb1197a0fbc99d8a5a8913020c0ee806501821bc440887950e661bbc40786e309a6037406881950d62479c228917f1a52346c24484870c2a002490b51e78106077403280c10de220443ca87330e1e135c269819523ce34a468d8d27090d479e04181dd00ca030437888110e1e1bbc40786d9032a4d1404181dd00ca0304379880b0f124c9499885f125164c2c95b49d193a2479c6544a9b898634c24e8d33d13a2327454d534587564b36966819ca68703e406f53418626037a99ec9d1267a342a5e9c48b090e33142508ce317a54cf64e8819500ca4cf454d533f8d8234fa54dca9b1a614cf60ee84bd01ba034404186b109aa34a465782eb01821bbc378880f10221b8c38787330f2a346c243800925a6485e6668ce3054a2f5c155809a9a370bac06580d10106127424f84a11a362f5c671805b199a485c0594d2783ba020c9698ccd04be4a2c64549d181060194260845113a232748c78d271a26077c8874d2793a232748c784c1010601940ee8d26a677122c2509309993e338c5e452c58982138262dc43b087e0fa41f792b9247e350a4e8c4510982020c03289d11a2632a40ef8c5b231e443a62dc4c1032a020c03284d51a1a0fbc60d930b0bda345260dc7870f12204440587950de6121c06084a105ca2fee5e98ce31989274622884c1060a020c03281dd258a463c06086ef0de2203c40886d90e1e4cec28d89d101ae06540c4801900ca19dc3358c5b02ce0e140b580750392010c5fd49d18106077403280c10de2204438780dd01a206540c489d12612) (q (ReplayFast.packedGroup 6 0x2d3e2428b2d88a2148c03a843b1547473436c46e5832a006435786b1188a331404586e4919b327454e82f7032a034426a84d7119a2a6443986cb05d61b3a54ec0e301de347a367c087097a065403280c10de6202c3c486dd189a2324367920d243630b254cc19500321abc3588c490dca3332466c19500321abc3588c3d0dca327a439c19500321abc3588c4b199e1b9690a81b28dbb06545f5848109111b2e0f081e5186248346284489810e114403291c888ff01940439225261511f66548d170d5e19cc33586091a1617c45a74295a3ba1e1a0cad2bb0329066e2b585ae832b066c2448295032a12f46758cc91975066e0ca8295153235320cac48908fa06540cd800d0d95066e0ca847d052a122400c86b106060f6c23f82dd119a0d440418cb306f633246168d2d119204240ed92d0832b0a54687847f033612240ca83ab0d621abc3598653153911fe14a847f0db9066e14a86e50106019423e84890dba4a3c95f80c10de22044399870f08fe343c14a8489032a020c35786b1075621cc0ce819b002a040c0da829105560abc1568c0917b63244664805d019602ba4b0d24d19792336132847c8dcb077468746dd88fa0a5465d447d852a1224675429589120a5425e84c1259e33942608cfc852b122423e8295001a1b74365c27b04ca33d46534295852a1b2c685928f09121acc23e8653052a065435786b1199a0eac54e46dd89120a54672447d852a122400c86b10dba0c0c1ed8ce508fa0db413d8cfa8dbb0a5424486cb1992135c63146cb852a11f667e848919c90a5624481950ce619ac35982950ca611f400691e50c122d4223ec4890d660a5432986cb08a2065400c80650d5e1b740ee8bf51a2e16b45a8851b08f91b7614a86dd251e2a8a36ec4890d660a5432986cb032a020c03286730cd6463c30486dd17a2030236ec66b0ce61824359865300321abc379880b0f12296c28d85ad0dba2d448d046dd99be33dc3608cf0852b1b2c24486b324ce12243658cc900321abc36e81dd17ea16b428d82948dbb1144244808300ca1b745f680c10dde1bc440788110db21c3c37288cd0756099465448cd832a020c03292cc8dcb020c032848917da030437888110e1e1bbc40786d9050a065494892cc8dbb122446686dd264e0b7c65446dd919a1b2c041806501821b9497882fd11761b72466c489119a337a365c489032a1abc3598961251e1b2c0068653165a07745fa8d17198a134c686861516a92cb62448961251e1b2c0068aa398022a8a365c96101ba006435884d70d962fd498091fa8d97135426b8961251e03742288489032a006403286af0cd61ac433a8bc707b60d441bd853d0d962a8c16e8bd3165a0a345464bd399e2148c61046cb99ae333c60f83ef0d96148c385878f08752f1e26a80dd0912020c03286b317a62fb45e34bd389aa258494780dd0912020c03286b3198a32fc1708bc781821b742f386570c85258624481950ce619ac35989610ca618245e38bd183ba345c5a8c6af16aa18c45a84bc7891225845518703a31e1c0c8f249618912135c4b081df25fd25862448961050a2a8c556d25f05ca328a551c0832529258635880dd01a21224041932f0552082c551896105be49e24b0c0dd09122582551c0dd01a21ac499782a50556135403280c10de6202c3c48aa32482179c132930b19612a8e06e89619946097c63e48cd88a212240418065264e443a245d33719a9122600c84890916204c6968841902612f426392271a75204e25e84c1097e489c694448b89120bcc00c8bd30916204c69647958d8234c2245c81309160f7467f82811a95122e409848905e64a3c0ca80830032019442088cd1802030437886f31022202c3ca87891a1e2a8c8f08961244e342465683ef09162f1a551c08309124a3c179881310824c64466c0650c96334c2f38d0f262e352c1738457244121064098489251e020c0328841119230040608d0f0de220443ca8813119212249478195010634244b084d314f6122c69d48c989ae351a420c8130d7e343a409c48905e600645e98aa309120bcc947808300321abc3588813078e0f6c1a8837b119221044668287155a16b428d9260955b020c0328cd717a20ba490448cd80321abc69885ad266616a2464c81309122a8c041806508a2486442088c9050e0ba488748c987ba4674988484190264864244801905e61ac41ed837b06a20f1c551928f032a1abc2c788c90b66345c8f3864725f60c44466828b108129e630a8d289027020c032848914f246f44094a79954612249478195010600640328451155a29e460080c10de220443ca91e1198a345c24592271a194786379880b0f121bc440887950e1e122494781950106006403286af12c216b428d843b1a12005c95a4961832a020c6ab8cd712c2122c69f4a7988a21224179928f233a29e4689519d88a2006403286af0b5a146c6904a79832a01cc35786b119ae4c541d58a791a7d2ab62288489251e0654041806515592276250889c955b163c542910e94f321cc53c84970936103c23a4aa389120bcc00c86b115460f1c1ed930706a20dec55691e097a3019499048c98106019446482e901821bbc379880f10161c6c383919d242d232603288c9183e2f4438f51e180ca30a4633919d23af16c40fe4aad9546122400c82f30d620f6c1bd83c7260e) (ReplayFast.packedGroup 6 0xd7a268ccbd04da35621acc2f10f2a0d621afc6af0d62022c00c81b301fe48340ca8beb00ca021c2658615193e307c1ae81510e121fe437a80c101d6317a1acc1950d961abc358808b003206cc07f920d00ca336c6ab8873010a134438487f90dea444c06041f3879a463c24281950032019435786b103e616b428d86d1011e125c24d849d007200dc1f483f122ea311c62b8c3d2472011422584cf08821e143c3878d101e20443ea877b0d921cac205840919ba06545f585bd00ca47dc61f820524aa006c136825f06be0d6427492368da31214357801903e616b42d483cd0cd619d423f920d2651122630a8cd288ff065461e92af14f507ce1e68485032a006435781f3011e126c01b9175091107ce1e6918f090a06545f58019259611fc368881305e2483c04291950d5e1ac40458019036603fc90681950d9630dc0f98cbd06ba444c924447f879a4b2c0ca86cb231e12145f5801900ca1abc35880ef08fe022c90681b3102603fc178920f151a021406086f310161e243838a5b10e6148c8fc447f81de4b2c0ca8c57187a312c2f8847e90271abc358881294f706549724a79810a492244ecc1f0e6a317a368c1951899121624286d101ba03440ca8beb00321abc3588a7b09a6313469d81b30c2a00d41548cd28da30f342428d4d0d82351a242c0d1079a006435786b1090a29e444e86d10366043c94792c1032a1b2c07784bd00ca483c04280c10dde203c36c879501de01946098d59008211a403a489d832a121453c86cb079a463c44e4a7981ba03440ca8beb22fe134c53c8a98913b03bc25e80dd01a2006403286af0d621b4490681b3006a03fc1548ccd195e30a4042835d240121ce0328c37153a32f2368c1951891121606e80d701a20f340ca8beb00321abc3588485241a06cc01a810f05524b0436882530bce22742698b2d08a203bc25e80dd01a2019423f8873180a02140208824913b0f3444e84848da31ac406e80d10d5e00640d98035055203fc906819517d6227426986d1165b078461b8c2b12c3185460f46d1a58203bc25e819517d6019436886cf010a0304379880b0e0e258403285f1186e2a761ae81508da303bc25e80dd01a2019423f8d43196221cc3688c2a913b1ac406e80d10d5e00640d9803505524b0401b845101de12f40ca80650d96136424c849d113a48d2546c1950d964b040328d5719ae32dc61886d1810a08141ae86d0913b02148e446cf99b617c464f4485832a2fac62b86cf251e1212367c19518ae2fac61e86cf090b49a426984848d9f0654957448998ae12163608c50879b065400c86af0d620bdc95d83cd188a343c04591bb036600a408786dd032a4a0c622926f00ca12f426a84d71a1a344c68583ef16590f3617b819500321abc35883cd16aa0f3424281950d9e227417b84890c8d22761e68c9c8d9f1abc359808b0112023c5e084b7113a312a244c0710032451a1e6c4852576065400c86af0cd61ac433a80d1097a135426b86cb153a122462688c91a7648340d98087185a14f407f8523151a0f343674a9d832a135c36584bd01ae034495d82f70032019435786b11532312404282e7241a06cc0608c2901fe1bcc405870702a22f441ae8cae8913065426b86cb09aa12f4068848525760bdc00c86af0cd61ac433a848910e6312c69f808505ce48340d98c2b0a7a03fc2918a8d0d9f0f2c92444898d9e4a3c0ca84d70d9612f406b80d125760bdc00c80650d5e1ac4244920d036600d407f82530bce4c2c23f878b05ce1fe466b8c1f0e12445a244c6cf251e065426b86cb097a032c06892bb05ee30fc173848908fe127424f84a10bce311c5e0864300b632d2367c19509ae1b2c26a84bd01a24aec17b80190d5e1ac43678cb110e6312c69f82eb010a2a72367c19509ae1b2c25e80d105ee006435786b10d9e48340d9803505522d3c1738bc785d6327a5a7c3ef010e114495d806508fe0304379880b0f124ce421d46cf832a135c36584bd257630f4175847f0bda3152242d2bb05ee065400c86af0d6212146228d0f011646ec0d98029021e1b740ca9283188a49bc5f58065097a135426b8d0d1a262d3c6854485a5760bdc0ca80190d5e1ac424286cf16ab3134409c08b237606cc014810f0dbb2f1c06f46cfa57612140ca80190d5e1ac436786dd1892022c8dd81b325de043c5e346dda576121464e46cfa576121440982e7010a065403286af0982114464e919d0d96030436e86ef101e1e9c97384dd18a234fc24e808b092d12160ca84d70d96135425e80d701a2204c17380850032019435786b101821bcc4058707090a2f445aa8c4d119248340d986cf18592f460ca801900ca1abc3588c49241a06cc614803501fe05441a8887e96ab065400c80650d5e1ac436e8c4b1a7e48340d98c2b0d9f03fc88b448590260214173819509ae1b2c25e806501821bc440886c909aa03442428b5519661b3c69d4485810a06545f5801900ca1abc3588c49195e34a40d98205090a03fc087801b0082300a5aac19509ae1b2c26a84bd01a2006435786b10dba312c69f8cb1153b48340d98c2b01fe23361ae92d090270bdc0ca80190d5e1ac454e88cd251e334c61f8813011646ec0d9810f16aa4bbc5e3c0f9039d2d560ca8c3f241a307c35786b1011600640d9810f17ee01045f5806509aa135c4398cd71532))))) (q (q (q (ReplayFast.packedGroup 6 0x18543048d0b08fa17c40c98aaa83e707cc622931f0d9507ce98f8bf48033122c0f987090cee19ac00c838d001a19cc33a86090c722e846868ca91a16345c61285f10c2a11f4535857506ae344c67c817b143518e633581f30ce6182424587090cee00641c686b1075618e46588c2b1a8648fc1ae8a2a8c73122c0f987090cee19ac00c838d07561b4431c86bd197918e61ae8c29186e0d7c2f886388da319ac33986090d6228b45158615197a34dc24dc5ed1ab1122e0f98cc50d7a336a0f9c1f3188a4c7c35f8c5083e700640f986770cd60e340ca91f70d5e19d490e8c9d263e12f429e848b1a1a32a46858d13184a343c1f785230aea2934124844106b2306a245d31f193a0eac25e921d0b66479c319848b021232c46948d3f08fe2332245c4bd0aea18cc65b8c6f119204241ae80f3240107ce33b866b071a33146678c9f183e0d7460f86af0cd619d498f8ccd0a7a335c2918575149900660f980190e121b4433586730c12122c07d86b1093634346548d0b1a2e231c2f886150dc9126e33586730c1201bc35883ab093632c46948d430be22a4443e914689371abc24d85a90b5a14b42db449b8756126c30a86c1261d126e6ab85750b66126a384d2e3066d1b4600c86d11a1a1bfe35e8d428da319ac00c867323ee07cc2458609032a1ac43688ca91a16345c2f8861508fa1b9655581912382257a368c3ab0da2275c69646d18756487435e84bd019632f463a820501e6030437888110e1e1ccc14882ab232e065c08191e88d9f21dc69f449b8d5e1ac4630448b801a19cc33586b117262e845d58bb90756185430492a11751006664e819509ae00641ac86bf18de03cc464447f9a7603cc63443599a1e03cc6324289801a2e2c0798bae83e707cc8fb8c5f199e336c2658c9f00d2065414480c101e6334a144ccdb0996327c034800d172e1bcc4058789199a0fbc3678cd3087a11340b88cd483e7334c17b800d172e03ec61f8ccf00de06543578c5f01e6006498f80df0b66335c2ba88c4832b065417382e5195106565e38cc48033487426b84bd23ee030400c84d70b6600341f08a07001a065400683ab02de169c8f3419582de2e8200cc6f50ff21f4c37888110e1e12f46628ccf187e333466b85750b26146c28e848a801b1ac400c81f3051211fc17f83db06a20dec0ca800d17b20d642698812801b065423f800d03e506560f9847f00321ac417f83db06da0f9c24d81f308fe006435882ff07b60dec1a8928f102606541ac84d7050d126e0f9847f00321ac417f83db06f62f64144447f83e6006435786b108fe023c37281b3006e126c06e84d307b60d441ac447f83e6006435786b10dca022c0d9803524261b9490681f308fe065414344858ff21bfa0cac289032a2fac41b8615131511fe0f980190da21ac418183db06a20d6426b931c86b31abc358808b003206cc07f91bb036a483414483590e6a078c6374359982e0764618428983e60a2495d8359090a003623f800c890b07cc14492bb06b2006435882ff07b60dec1a8928f011e1abc38491bb0366121440981b501fe135444e82e9050d1c2600c828903e64aec1ac82ff0d620f6c1bd8351251e01c4047819517d6019462491f7187e3054626884108a21c2406082e9051a315c3c291470c8d1c2603286ef0de6203c40586d90e0e478c03a43598512023c00c86af0d621b4437281b3006e126c06e84bd09aa1c0c3844289a57607cc1ac80190d620bfc1ed837b06da4a3c39486b1051200640f983db00e62dda144c6b103e600640ca8beb14f630fc16e828d051231043c2864725f60c4441e4785982a19ac358867509ae314429e85b325563122394c1f306b2006435882ff07b60db439483e7090b1abc358808b003206cc07f8035237606d40f982ff07b60dec1a8928f00e20194409889d019612f404291c70182121460b472986b24a3c0ca8c4b23ee06540328c39189a12fc8e2435983e619dc33583590e5248348ff872ba3a20f741c4472981d6065461c435983e6006435786770cd61ac41ac82db07b60d44394808b241a46ec0d98389036a00d407f83dd05522ab444e4729832a30f416f82e518824abc61f435983e6006435786b10dca022c0d9803524261ca436881f3032a2fac395828706b20994925472b8e5212f40f986d126391ca60ca8beb0da207cc372870905f60c0c1ac8287265e18548e547098d5e1ac40458019036603fc01a91bb036a48340f9806507b60aa41a8889d010a030437786f3101e202c38d870703ea054460b46e58da20654620826518791b460f98195003219dc33586b105ea0f6c1ee8389029e483494082691879134603284850181125e2638d0a890b0194379880b0e0e47aa23fc4d519910f3626591ce86bf258461b435999ce32fc30a8cf683e70f8c0ca8beb0032019435786b1079a07cc62292831a2e022c0d9926f006e0d6404282e90c2a343424d8d0b097a134c95d8d0f1a2611440f1882486b307cc37282f1198907ce1e680190d5e1acc24281f3251e0bcc4098a7b011e125c24d930d25dd07ce242819500321abc35881f306b2023c24d8c49006e06ca1acc1f3079a463c242819517d6006403286af0d6211fc045920d0366204c07f82f106b216b428d84d106be18546588c2b040a0d740aa87090ff21ca491e824a86bf48346678c1f03c2) (q (ReplayFast.packedGroup 6 0x3072394c733039e4a4c394877381821bbc379880f10161e9c38384dd02a20d746594729839e4a4c6168bbf182e2fa4079804703251c9e1d081af0deb036c64e46d1a41a333c64f8c5f106e307c669808700d20d7425f80f301821bcc40587070e4e054403480ff002a45d412580db1175125e0c48635241a022c00686b117262eac5c58b8705d6075c1ae81f3177218545cb82f1055200d48ba81eb0da107ce0438069001a1ac417b8baf051212fc06086f310161c9c0f9824b040208141548b9683e700345db85ed175100660f98c4b00324a3c62484c7188a30fc17391f7189a31542278c3900d6075c079910e83e707cc1f14353841208ea0f9c353001a2e8437a81f286a707cc1a984970deb1abc335867507c205bc0bd85b70a72168a24bc00d0d7a2ee21a9c1f300320bcc26b864b0bce0d4c68684971a1e0d6468587851a290d4e00c928f23ee07741a98ccf1a7611fc6948d4105ce01ac260844f221d1bc6387928f18be1e54669435380321c3c94791f705e607cc26b86470c96179c0ee82910cc619cc35983e106221ca42ef87d307561bd437883530e671ccc63580e917851cce07980e517b50d4e07d83528e1f131c99546f185ce077406086f10de631ac6338c7310160fbc2278a888deb1ac403588791072088c64546f185ce03ec0ee807101821bbc37886f30dea203c408880b0ff21c6c38787330f121dcc969929706a221fc011803100fa4bbc22181f5087a2ffa3e9d28f18be334c996879599b233340798785889e01ac1f792da852300345cb8289175e2ea45db82e7097e01ac1f78203889e48820f9c019251e47dc5fa81f31a1a344c2ba8d13099200345d0928f06b2342c542806b01821bd43fc87d30b26148c28e8c2502e234420f9c019251e07cc66783ab001a2eac69f86af0cd61ac433a85b3152a1644547853302e214f20f9c019251e1e14398829103e6080a3c2c2e719ae15d45424731898e2f520f9c5b3251e1cc46a381f319a51cc694780f318be31bc0f9c3ab03e50a462d986b100d633341d5887484070f843948bf5251e47dc33186af0ce61acc35880c10de2204439985df0522351c6698c910aea080a148c6730cc61acc2ef80c10dea1fe43b986f310161e2437888110e661c3c377880f0f4e16cc947873105220bcc947807119ae35541d592d325da179c698844f08790a4635786b10aea1e14101c3ab04060a441118a968f0b1abc66c84e10c222d0a398c6af0d6231e49598c968e5301c41cd86c686a70d4c91446ff85fa192a372c06d00a601f231cc6151aad126e04686b30d62474c15241cd8dea030200cc3e30d62006406680d903a207346228c4b187a021c03482eb09361c2462b928b19c60a942658c3b17820aac02486390326039461c46398942313224dcc3d18aa126c94582611875126e6258c4d097e036406d864b0bce31540438c3d03a2126c0798c38893730fc10282eb00d200345c480c104d61bcc621880b0e4e05bc125835d182911f62b585b683e715d48f341cd810600640e880db243a3274965918f039a34346548d171a1648441f785f103e63094084847d0c2a33145fd928b190a012400d86c910221bc43c380c12436039493d447d83e6309433b866b071a32a406d8c9d1a2e342c2f8800d174219cc30486b108fa2aac535819106ae257c67c835382ea07220f9cca901b6327468b8d0b0be219ac33986090d5e053c9648c650aea11f430a8cc517f6338c0dc81cb129d0736335801901b63274339860901b2033433b86b1039a32c46a1923f03e60e34615835d14560eac66789d114d907ce0f7933e839b006406d8c9d231e19ac33b81f3071a073467186bd0cd619cc30486b1197a30dc69b92a706ba126c51541cd8cd619cc30492cb243a1acc25b81cb039a0d4c6598bc918ba128454181b9079624821a9c6b3096e20944098784839b1ac465e8c371a9a2f9c0e6835d09420eac51341f38032036c64e81ef0e521b920e6c0831a9a309c3988c75094203a40249230803300640e6863918ae30f46258c4519c619dc339866b0d66182462485f103e60e3460a835d096e1e120f9c66b0c7219cc30481cd18ae30f40068b891896311400c8ce30cee1acc0b78385188612dc1a98794839b006414281f317f64a2c6428049195201a431c92751a1a020c8c786b1011a0bc415482011a160fbc0e68c250212076c00d86c910221bc406080e91a1d073665486391a2e342c2f8866b0ce618240068ba100320a145fd8d0d19c61acc25b8d0f02d212840e6898d1279122e3c2863114e107ce0ee80830c72463c00c86770cd607cc1c686ff0d66338c25b808d25160bc435882a505560aa4041866b0ce61824965921d04020a142458795104a4c246598c77094203a4024923118b920961ae8c2d177e0f2c541479599c60a143c2881326121e5465947858d5e1e1452b48138be234b45eb8795894218c4522478594d61204521448b810630dc6a68c270e6234dc084848a83e718e4965921d0d62006404682f1054a0aac671928b03e61ca60b783e08dcb00345dc86d18d822eca31cc0190cd61ac404682f1054a19cc18886050c85122e1f78049094203a404d801b18461b9a0f9c00d175600345c98baf171e2e041758049094203a40c9d22d01350066339866b0d6200640f9870903ba34346548cc51a2e) (ReplayFast.packedGroup 6 0x191c1438ce3251607c40f683dd032a07cc24583cd187a30541ab8c42836703040d9801905ea1ac41ed81f109120a1c55881f38ce619ac30041b383660cdc00c82f50d6203041ed81ed03e20f7400686630cd6169c3198575196e340c1ab8a2d0322248c0e481770d5229ca0d9c01905ea1ac406083db03e20f740d9835909121c220d9c01901820f7417a86b107b603340e881ed036607cc0f886af0cd619d41fd81c902ee14dc244828706be18e430a8c9f198633541ab851f1499122600c82f50d621bd41ed43fb87ba0bd435883db019a07440f681b301b6464c52892290622191c1438615193e330c12e8c7886b315d465b8d0304d635520f9c01907ba07cc61e8c4304d631520f9c0c10032072c0f982f50d620f6c0f880db07f618548f286470b660c441ac43fb8912317a1acc6af23ce0a2c4d741f380320bd435883db03e207b41ee86b3090218cc2ba8c6f196e340c5f08357037212dc49041b3801a2e1c5cf8b9306ae06ca060c6630cee19ac1ac838903e6030467181cb02d206544c681710d5225941fd847f890225021fdc6af12a10f362ba8cb71a06097464b40c183e619ac33b835907120f3406081cb02d226344b2817122c90f3607d80190cd619dc1c491ab079a470491443cd81f6022402786770ce619d4164816900fa086c0e4815b007602c420783fa8183006433586af0ce61acc0e580c1263e182414387090c2a327c62f8bcb199a06e42f8894f090212dc49e40c1839607cc335867706b20e2435980c1178212dc62685b3094211fc49c40c18032072c0f982f50cd619dc1ac83890d5e03041e686c718dd0f360e586af079a1b1e2ba882308ff05a44c643cd81a2335c31c83cd17c1030600c89b103e603ec335867706b20e240f691ab05ea021c06f84bd08fe31746378c5f178601a417285750e6631ac63380c109420fbc37c84870eee1e6a23fc019136207cc335867706b20e240f691ab08fe0064335867706b20e240f682f5235607cc07d81cb010e1abc35884890e6648740b4898d124e0a348e344898d5e1acc5e581b919a612dc250893688ff0bd407d89b1010e15d465b8cd717c201a417281b901ca471a0f9c359001a2e7c5c981f3251609745c741f3801a2e4c0348b8900322e2c0e982f50cd619dc1ac838903da46ac1a88087172e0b9423f8489011203e40f980df050e12f41448ba90182480c92a4489801a2e2c5c486b303962e040dc8baf096e128449f447f801a2e5c5c48b8b03a606cc30a808901a22ee40e58b81079b191c0dc8311103e20721acc3dd00310a46407870c836700345c98b9705ca18540f98bb8832b1acc25b401980320f8a0a8c10102a100660ca8019036634341f08189250600345d086cb00e203ec03e844300ce4a3c6628d0f06b20e6c31a887f0c2a00d468b917501b607ac6858d130a4634820d9c3e100320654038839b10fe00d48ba81eb0cd6483433a81890c6a06cc01180c702f614dc0ba81d101b61ac404586af03620bcc12b85e700721b1c2d98291185634f469f851f149e0f2c5474291836a4a3c906829118020d7c03386cf079a021c24491b08523021c0e7866b241a19d429b86630a2601c403e8443036a0bcc947808b0ce61acc398829108e2177c03384310de2127405682e708fe31bc6988d4701e64b5426e447f80ce021c2d986b108fe1b44636851f151e0a2c4d446d181e646c223fc0671a5a302423f8523020244b20d9c195251e00640068bab172e06cc30a8bb88d9f317c30a8c748c7318e466b4489a33203cc244447f80ce192c2f3870f1a5a486c6a34291985a305c07986af0b6e19ac33a85390b4630b46178c31185201ac28e92dc836700345c581d7010e0bcc947807101161abc35882910bce192c12980db006a06ca0d7c6b119b9065600c81af1a1a00345d0808b0d5e1ac423f808718ca062494181d5241a1e140ca8d0f06b212fc24bc0c10dde203c241c71b03aa07f20d7c019241a19dc335838d092e022c35786b1035e11fe67182f1090506be00c920d0cee19ac1c6847f231e06bc1f046cb80a2022c35786b1103106be24b81890c6a06bc0ba920d0d9632c464682611a811b2e1af81e10d9e1854609919902021b2a367cc9f18f2098466c41af8742125c0ba80fb0d6606bc06c86cf0592193c18b46cf83d607440c48635241a022c35786b10e66073c0d880ff0d9e1b2e3c2808706be0f3406086f310161c1c0a8835d193e185465e447f85ee006490686770cd60e3424b808b0d5e1ac423f8ce309070aa401a81b10eca073a23fc019241a19dc335838d032a1c9c1f0849702ea48343c284831962262c634847f185630141ae810123ae0542241c4970ce619dc10d80fb05ee1b44042806d241a1e140c486350116198c3598483009e01f422187290166127425985df081e327498f870f224a1b2c07f87890ee61e541ae8c5d01e632ca3cac6730cd6181433a853d0f0a0544383880b0ee20f3c145898312f6260499c860d1a691e264948c1c8e530bdc18892470c85120e24b817b0b6e05d407d82f70da20214036920d0f0a062431a808b0d5e19ac35986b10cea0b5c25b8733039e46ec0d8929303d6008407f853700fa110c394828b23ce120c240877324b62a02394c6af0d621ca44c483cb12f91c9e00c872707c11ca63c2848309021ca23c2c06700d2))) (q (ReplayFast.packedGroup 6 0x1a643534bfb89ee161a47bc10f0355236e5fd88f711b52fee2db88da91ef15b447b4bf789e214425fac22105752fb63eb87f097d70204042822305752fa631086569737171411585de88672e6c2544429885200942194be780b612b45f0c3f108552f6e3ab833897ab19ec2f14bd38b2a16ba5e8c4f10a252f2e19183c2979313c428b4bc784620d325e0c3a1069d2ee60b1869f0a792ede34f8386976710742778514976319e42ef85dd00c20fcc2154baf89de144a5d5c7ed0e712ea621185e2974b456c93f4ba18d3e058c1c34b9f8a7e16ba5cdc7ed0f392e5e0d285869727107489e4b8f8b8a00ea5c5c5c50b8600ea5c4c4f10b090c2e1859340970f15842d74b8582920d325c0c48b0ed52d5609181c096a31d0415d4b4f86220f8a596c17903912ac61888652955b0c741d94aab84160a8a54ec087010a2a6e2de861c8afb139c2be4a9985f60ee49394a97810e132c3c94a95804208da548c05b01612a3668d8bcf07e212ea544ca8d03b62a22546ca8d1e7e078c7d74a8d83c207740f28f429513077c0ee8f66950b48ec3c34a8380ce148c405912b02b12a06023806701ca29ec0a891f10dc529ee0de8096879f0b841e74a718d0e1a0c11e419585c21bdc0ca83ce94db0114225843d14d72a8c03a4a5b809e02c252bc59f09ee1612526c1e7022a06aa522c0cb0192191a1aac3551215290e17a8927062d28b608d8323035528ae27b85950b09289e11c823b064a0d2a50dc1ab237204742c24a07940e130c26690d0940f439c26090d293af0fd421549d18fba27163e585769363122c15a49a986420d224c5c4c30f25262603781ed01bd260e01f845d094a01d44c0d1df013125f63d784e092f70ba49114961875607740cb495f87aa037a4a7d1d9012d24fe02782f501f60b2418b8927016524f60f888c4926f152c277917092530fac21d49278c461ada491c10d02cd23361fa842e91930d5c3e9483989ae20e2093c12706b2025a463c37f06ee19fa462c303223122ee37e86e6913b0c741d6487f894a026243cc4e5104520d60a98835049521de2ed86b690eb448c11d48738d021ada2d8c5b102a521062918158907b141409448398606192241bc35124912096891823e90471b343a6481f87d610f23e0c7c10ffd207694380748963074c8ec43f587ea0fcc33f42cf80b20b3c25880b290330b3c35b481586720d8c1c5c7590e990e0e1c186710715134603884d0832702040c94813827e4432408c0852335203e07792bc901b130c270480b8992486a404c6b1226505460ea8150900f075497a480589824c4a401c0812221169e00685a68ffb01744e247fb88ce44ba3fcc6af224101d60328074832f020c0cb409b8102026a149c085052506660418198833b020c0ce443d80d610f204bc081012d10ee035843a888301ac220443f80d610fa125c06904950566033815882a7019c0a9415580ce05520abc06702ad121e04384868133020404c409d8102027214bc085052d0f3634083cc8fbb203440147bf901a1efa3aec80d0eb91f5e40687dc8037202c00d47c390161f0a3b0c80b0ec11bf640586fc8f27203c96146c5901e1b123bcc80f0f251dbe3bc876e8eaf1de43ab47418ef21d0238cc7790e311f3e3eb87ce8f831f5c3e047b78fae1eda3d1c7d70f451c5e3eb87168fe71ff43f947e98ffa1fa23d0c7fd0f411e463fe87908fbf1ff43ef46cd902a1b323f6c8150fd91f9640a87e48eef1ddc3fd47c78eee1f1a3d7c7770f5d1e0e3bb87828f8b1fe43e247638ff21d8a390c7f90e411b2640886c88efb20443be465f9012197a3ffc8070cbd1f56402865e8d9b1ffc32f401b8d9a006a364c6c900351b16362801a8fa70424033919e8cc7074c331479b80e221fa3cac08d22811aae34086aa8927023c24940b7811202da059c0890165177e34185de869b1a1c1a6425180e2094224ac08f09291266047849884b301c412c425580e20952129c07104a5095e03882568553023415442a1811a0a82151c08d05450a9604682a48f13023488142a7811a0a9a1dfc6b1077d144e34285128b0f1abc2c345898d5e16222c5c6af0b151616357858482cf01bc0b340b1811202c2057c089015d02d604480b48bbb1a0c2ee45e58d0617922f0c6830bc1178e34185e28a331a1428c45158d0a1452288c6850a21145e342851680fb01b403e434b8d0e0d2a1a7c687069d0d2634383488d4f1a0435346a98d021aa21e2c6b107890f0635883c0877b1ac41de41ad811606b20d5c08b035506c604581b08b1b1abc2c640c188f603020d7c08d035d1dd62608a9a8ee71a548a647718d0e449a3b2c05322291cf60068bb88e6300345d9472b801a2ec2394c00d175d1c9e0068baa8e1f00345d4470d801a2e92384c00d173d1c1e0068b9a8df300345cb46f5801a2e4a379c00d171d1bc60068b8a8ddf00345c346d1801a2e12367c00d17011b2e0068b888d8f00345d046a5801a2eda1acc2ab06b1198e0418103036e065a31cc2bb0aaf1d4c245c7fd0e79122631386b687f705bc1f243cd8aae1a5c352435f8c5612ca1acc335046d0cde0dc8fc283e7481c3b841b38b5216ac27b858a832b1f543ba40c1803219dc33580c1241a1caa060c01901820bd435883db01b606cc8d383110c8e07cc1438b5100320bd435880c107b6036c0d991a70622) (q (ReplayFast.packedGroup 6 0x4364233846921c1436686c846b21b5471e03691c71afe3cb4908c4691e5d471e8e3845123fd483e39081fca38f01b48e38d80a4131e2c90f91292446003c0a94e1988923862902c5c10bbd480e33c866d0a7148060bc8e06a3ff115c79a46078c0e19b430151fb8c561ada8fcc457215547b623490a4a3d701bc036812102f93e362c281ac917706f445d4e81a3d63e340dd8e80a3d706f40db8e6ca3d318ac05684ba9a5f34bc2434d7781ae00b48f24d7587de121a656c1db195935866b08d771ab606e46ba4d61a3d235840dd8d9ea3d306f40db8d5ea3cf089c2eb48bb813222ec09451e58c4612528e3c06d1b06113c6bf48d980de01b46ce844f1b25218e46c8863238d3dc63a8833890c30e9c7b88860a3c7127421851e18c4217728e7c31107cd2a165428098a1471a6482dc39d0d4d4136228844f1c693d8631486b690c3473c430807100da38c482d826d21ed2186430838f19eb01bc036818490c301c4037916519ea0e9c826903f0d52428c7b086950a422182536c3eb14d9473e8f080d701a601bc2d591cf0b51478606b80d30d2e16aa8efc77d0811218e431824911b1474e3238606a3a30e9411e48bf8d321aa2430c8bf049221828e7c4f70a71413606b80d319aa16aa7b8cbff10c6034c06b855b0b563dc435386951172413421c88d8a09b15bc4464f7180e201bc8518f7106ae41328e5ca5924fd408682b825f20413ffe132825f1ffd2f565ea8348a38f01c43078439209d470603891bd8b8218128ddc6df0f16114498d43cf83ae0f3a8d5c2a906520efa8d0c3eb088e10ea8cfc2ff2601467606580c90c95466e256919987e2124a408c1030376066238ac57f22e51bae8b78250832f0eac1578715032e001400a86ea8e2b1c5438987370dd220440038096a32f15d40ce46eb85ba1baa8cac1db021205628c7c0c501860fc402f803aa2ff0b94125517180be10b4218850f08f145062478a56a27b03dc03e5133884e01742f1512f8aa216ba896c7f30f99449e3f6874ca24311ec30b511980de01b40bf511780e2094c01880dea22716f42df8b04a2231ac435b510d89de440e34f867ea1a71014868c5bd0b9d40c61cb91689f9f072c0e4805701653f0e2e085dc9f5f1e8c3f04be18bbe17740308be09f5b0c9c09b834c9f2f1fb430b4f678c5602b416a4f438826108401d4f3d80b602da780ccfd12093bfe353890497b716f42e88bdb0fc5064e01f81929ddf1f6434882490fca17d2776c56f0d593ae6044808d0c5208c416b4eb78ace1aa2753d06d1d760abc8434e718eba033c0668e709d0b34344824e7d8446175a738c3db07c139a634a86a69cbb3ae472e83571d4d37fe01882509aaf0c1415e4d558ada1aa26a6c7ff1a8f1edc2834d438c421ada6a0c5590a6d34de77f8eed0372391a2d8c5b103f91d761d3875c99bb33743aa4d0d8c463432698c5d11a431f7c3a94cfd811202341888cfc9a3f0c6c19d4d178d3614e268ac09509023a42689c549175d344677d81b91c7d343e18283c707c52156110822310a934360478089096d342e1118d098b7a174267cc0cf019a023c1ed801899ef16f4667c28b0c3133362408576998b023c0458a2a8ebb22241b4875d19b220b40c888d510de033c066808f0112022c2c584f1199a0f6c1e58cc4999b00bc00f83a1029932ee284833b14b31d5c3dc4a2b89e2162a3aeca2b0eba0e3c1d08a5910bd28ae3ae886f019e00c40458cbb04a228ac11083a110bd32ee155801f006247b23aec86f109e0f2c3ae4a2b9f2e0d7479e475d871e022404683a110be47bc10e822505ae18a44784369819e03346678cd919ee0f6c01780cd02ce053c0458cf9197a20b4437831f197628ac1d787690eba33340b48da50d1a09a41b44d038b1e15e2515c02f019a059c047819111aa28ac4724cbb8112022c65d8fac99f30e9c416816b199933de667802f019a059c67c855b19ed33e666780cd005e33e40b34cff94e20b5a67ec62505a933ee3f9876a99f333d467bc3cb10dd33d61d38cd499e3088c60d4ceb87420f82666c089199a33166628f01037639f2666c089011633347c44ce58eca0f9a66fc6870d6d33763db850899b7023c04584f70b15200e03a91df10053366044808b0395335e044808b038d335634b86a899a706f40db8e70999f333c066802f02ce32f44444ccf874e2222666ceef037a39a2662c1b70372392265fc1bb1d0932f634b855b0d5132ee75b81b91f9d32de17c821104a532d61798cae9967016c0594cb1842e086433f46f7810a0b7437b4caf8412094a656c10918bd32a65fd8bce9947021c2648792993f03e416080b2992f07a41dc81aa9923082c1504c8b991637fc1349030991b3aec0238f26991709f4131827b1bc53216037853498fb13dc5cb4c778b7a1752535ca6b087531d601f8c6f89420262636c451087d31962ba84868dd70abc04b86eb230d20f6026883c98c7023417d80de98c304040848e3a98bf019c9024c5d80c200ea62ac5c7189b1a7433f4c47861e18ac05282d4988b133c2f4843c9887079c08a816698830754904815698770bcc18b4c398d320e643544c37859a309e07c80b2984b0f4419483bc984702b40e74c2185ea0f6a60fc3a5069530762b686ac983716ec2e84c138fca1f62602c5bb246d300e09d834a9803050c1d0834a97ff) (ReplayFast.packedGroup 6 0x188441f858f10f612740418081010a134c24a8d1b007200941fc8581047e39b47328f99016630dc07b8fa504e2368a736c08301021e5415382a301920bec17e80b3077e39d47368e630ce22fd62f8860911b516e62dc883e919f0204042848b17e916e604380851206233c3ce87ed0c36187431785b90b7e236c8e0c6950bfd233e4818087010212a446785b711bd233e46788af080215bc44b48cf8abe237a43dc083010e0204314862511d62a743fa87a30f9e12a42bd83fd080e100c46788af112e13c4288855d11bd211e47d8625108d20ee040808510f620ec5a8c2270575228e2b28510914315742d7489f834a347242bc20904a120fe41f86210c4e228a41fc83f113e188c475483f8102021442b883f0c4623ec4248859953a089c5a887f6907f215c0408085107e089c45082bb17562a7242bc6250c56228a429c329070920ce419885890a3152c288483390ae18844298a9d0fea1e8c04380810c4621442548625106602143fb87412382173415d51c18c4a20cc310885310ae2a743f887d71a1546b62ac853499e31834678518785e6095a095c505025545fe01a8021047944661048254a1b319ec30250cb8cfa0e22863c05324ad43164918186a15308148bf502180ba05327c8d0a9216618548364d19880e31da65fcd19197e3e4280dc4510e6939ce34e85c10bfd38b67398e2c9fb30f0c15f88088ff739cc71787fb1c6539ce90e90d89bf72c942038b0a8e2b047438a48c580da03dc4624355821206e4072835494b703dc52d4def841608ea68ec4f10b0d2e9e2e4803a929f0fb424f8486920f0f0c1ed479584221e5246cc36f15310d560ea91ad06a9190e3218907044a243a321c2210446246a320c64101ba190a400c2f304a51cde17080f5221d081e02d80ae803b01bc00e806d040e23646cb4207840e0074037845108ae3df2364c4e70a0d10de1ee8656803b110c00e8ba7129e158436487371fb210dc400494f974e48a410388b90a46485239bc0d7005a1254221801d005a035c95c91c709561ada37bc58103591b5611b85e2886f03540699259003110d68c387370ded007600e91f8848f06f4122c0e5129d049e04080871d49007610386d51bde00746fd84430896114468e8457001a03148658063859e1ada00ec45108ae37ec76f845708a201c482b81bd010203ac020810100c6007401582450e0a48ec37d8126848b07540758041020205444038247048a10d421b87c89bf7115c2288071204137be22884571fc936e622590ca9a3b471c68e4d19837a06dc7394ba78daa048488c481b83c61ef629181528e6b1cd422e846321b51cd68628469218d081e10387351fba11a47ef47358e6a081c0388ba7040e01c4234908f04ca413a39ac6c907ba081c68c846910361b546dc81010f7a1cd26dcc06f1ee51cd639a835d216d34663de82070daa01c403790a120963dbc08083dd24261cd240dc071209d1ef610386d500e206d40de881b20963b3468c8a510f7934660388ba7a0960994846481b8daa06d41038469037a3b3c103881b018a007405880af0c5601b438784ad1a321ada40dc0c5003a02c4057862b00da1c3c22184b31003471c35b47bd84be406a364d1eb0da90ffe91d8096840f01b40378d930daa081c6db81d50202054c903871f1c4203cc0fb81b5037a35ac03680c5003a02bc15586c907fe37ba364c0f300da01bc6c981d50202054c903871f0e0a48cc0388dd901a600a41728205230e0ea40fb81ab036e36a21ffc0c5003a02bc038806d1bb20ffc1608dc704b637ea1adc1bd06b50ffe062801d058602ba1b0c085040a1b221adc0e50131081e6dc85b70a7e36e42b0856d0daa01b46dc8db7174e1c3c22180c5003a16cc35b858f1fb2385410381b5037a35ac058862b015d081e36a804d00da3884079806f1b26075408080711bb2018c0fb871f0dfa481c094815109ca0ffc1ad83610a4a1ef440082071036006a45dc04701ca22ea711c6790a2d36e60368e0300de364c6dc8e23088600b400e88e10d46159c1cf91f9085e47044314db98a3e48526dacdb51b7211146db51f980da47e470a8e2108b638928fccd811c3e11147174e1980e2379e34d86049aff0b7c6bf4d83888a365a6c0c44f1c3122de2c780d701a601bc036802d005219d433586af0dde4ae48ba853d0a46169c45b4d7f85ca379a642c69b0a792e76159809a8dab2e7464281790daa35fc8ff806d1b011b566bf806d08a2113c6c144df8daa137a6bfd1f91e5a01b49088d7ea3f32e740bc8c84a3db1ee43ab8340973b01b48f68b9d23f2381a5cecb9d23da32142c784510b6601b40378d8d0a4622e4914c55b11c147b6850806d23da380a642cb9d0b1e16d4642806d243a38b4914844d1c5d3466695845d1a31487622a921c990b43642c78c8500de01b47118d930a3e22e2914c06d1c5a38ca90ec45108ae43c290ccd210bad2e765ce85b72429485e31286b6a40301b490e8706a38f00b400e86850d0610ba5ced1c7242a486490b844300da480422281790ac21c245ce8e011fb21ada912d3030df1487606b807100da00b495c921b81821c9a900d1c7243201b49005217a432485c8e35219a38e05e48f691f9214147b622891ec9fb300b400e842f0c4e10aa7ebcfd708a23f6290bc06d02f2380a90ac86111c1484e1ae90b4a1b3)))) (q (q (ReplayFast.packedGroup 6 0x15da8fbc035006e0aa406e8bcea18b036406d90c4a3db1fcc54d51eb804a08f28e3c02d238d47a655884d5179e0fc48f451c781ae2f3a8ddc553233f1a5c299515ba2b622728cbc7b70fc1454626a82fd218944f688482a901ba2f3c1fc83f10bb944361788cbca213086410585dea18b0aa401c8bcea0c713ec01d502d88363f0a800c3871fff079c08a81ac9ff719742844ff189aa191a7d4c5c123812b8e3188ae29f4b15bc2384edb8c622d9275fc03b066238b627d867e8ff738b43fd4e9189ce3a442be4eb3a3da142a748d1510a0d39be2c88b329cdb198435b4dc98622195a14cc4d50ca5064e14c8192987f43140c242999b92123c248808f01aa02b461182990395035601580d505510a660d181a11cde0a641788e6d187d39be15480df04160c3c16c4e6d80ba0b626fecaad22b649da6e4c1a52212161a62bc4390be5187e2df86310c3d312e202913a8327064c620c5870d5e441261fc2a901aa00ea61dc5690b5d30de3ab8d1e980f109411985e2832716cc0c94bf592ce048c5944b8386360c4e3ee87f0853715b42d7419398761abc0c98c3f011e123c6258c3708f60c4c1428189149a325c14d84bb07fa2fd45b58b8316bd2fd662b8c0686271abc439429b93aa282c50785bd0c3a1fdc3b783b306320c7c4e7838d0d32284a0c9c6af0d6e1a0459086650cc20a741dc81a91876123c248808f093a0aac25d8dc9053600ec8c7806100aa0b641898bf51422064c2ff8cb697e7019c62041938326048c4ac419397762fcc03481929b931a044704d8187360e0a67fc18108de05f267cd1ed0a1932f617e8650980f0c446034c9784220be41544c578046008415480d90355312e06480c7055200d40d54c3f8d061ada61ec10f0299301e16c820b04792e0e2de861d0fe21f5c11285d4832730346038bfd17e62e0c26180e903ca0bac0c94c3b891e0b040528c3a85370a6c0d380de9877023c1f18c3785f6325c0f4802901bd2fd617e8646832f0b840cb412b809a04aa5cec6b519fd2a0e07791ba94f7078c54148c5811223124c1c0491739253e1348ffe86c301a41b048fb88ae3602475c1df232d23a6342910c90ff03a443f48cf808e29ea465c6230cad22de0748982901b03cc406480b80d6202a457c4bf129d22b60f586f686b7011c1ad4883874e3ada424c1ed233d211e07d8c3a82a3019c0a847f9801a1fe2422c083010e312c6248085187e4a3c61e92f118ae19cc3358bf4906f1abc35881b1006e46e406d8bcf03d20062069c6b100560354154802901a645d48fb806f00da1bbc36581090e1e00b435780d7179e1c9c263920100e21bd416f88b70e6216b428d81db003247d441b83da907f0c8c1de471583d61c52419c13b20611e26027913c8e7f0e9c65e45b985f21e222bdc6b119f10b1e3128623058a0b1c06580b50166225c0128498858f189431182c51a36125444b8025016d0b162bd88ab0165049e4198083010e020404281270e7e0b1c2dc8ed71d5a39bc42282c51092233c3b5887b11060ee435f8ebe858b020404280871d5a20fc31482c511d63a4454e87f50f4612a42e68ed8908b0b1c2dc88448c07180c15148458102021c31286211066211411c8e90908b188431288448b73049c2dc85b311bd16e62dc82c7010202144198127108e188411c88451d1122ae011802511470a8c421c0dd092916e64198127108e0b1c2dc860385fa0bc432a45b98f2a188441f849d01020a8c01c820b0432125426a88451d1e3a5c74385f10c050b1e41981270b7216cc46f85b30e7e0b1c04080850c42210c42c88d6907706942c442c7907e1ad4359808701020214314862510320b1c4758ffb153a1fd43d184a90b9a41fa2dcc833024e20fc24e8083010a16e40658d1b092a16cc01283f107ee161c455857b016e225c0e28517114620cc41f849d107602da455c62511bd16e641f849d010602144238cb3016a02cc01180250b72126424a80dd0546225c41d88a39092220c467831d0ed60eca44bc1a5112b161c33e83c2907720fc310883b0b66235c20388aa908b089411088449077020c0438081010a12a47d4879d0f4a0694922874110f620ea423c73f107e021c04086290c4a23ac54e87f50f4612a42038403115e225c45088de8e7f20fc0438081010a23ec423862111d2089c15d873f0f4612a42038403115a225445088dc90f7020c0428aac8b73009402b8bc9093115ee06480cb054600e424a4127906620fc0418087010202142c7812711f6211c31088e9044e0aec39c873f229e1e8c2bd84a911960ff42038403115a225427888a2824f20cc2c7883f10f616e43108e6d024e08e4043808501023ab441f849d1ff6372461b907f009e09e46f84dc9810a021c7fd80811d5a20fc2c7887b093a418c6fe80f71b9137f60408085010e3ab4059804f1b9309c46f841279cda20cc41f858f10f6021c04087951bfa0324151820b1b9203e476c812704c23a426e4c08701023acc07b8dc89bfb20cc41f858f10f61e5473685b90c4237f476d82391f493b6e04080870f2a049c32682f11db23b6c15185eb0432180e30188da9f4b02040438eb39d22049c12d8eb29ceb135c17e80de9bfb1e5441f849d0166008c027805905460bc46e4c0871cea37f46e48265200137f612d825f1bf939d67f8902d04e2376a736c8330b72) (q (ReplayFast.packedGroup 6 0x444c1898b049213138c27291bb15e522ae091921318ed190e04986250c460b1431089111232101c4558913121a30ec2148643121122ae4888919080e024c3128623058a225c45591ff1aee1ad42c191f3024618944df89870722347c3aa87b71e15246604986250c460b1444b88ab1342243c4cd49118126189431182c5112e22ac31089c3136e243e2b6877291571884312847b1156243c48c896d12212466203862508f6048c91c87d90fc21fb43db925b0a1a2e7c4dc4915865230941e88699073a1e541c2490f8c4618944cf925b0fe21f5c4d0899b1876491c4c748ab8c461884312899d121e2704091925b0fe21ecc4e189b718762654200913b0a1a142c4d5853f09c6467a44bc0930c4a188c162862108f6225c455891b123a101c4ed86230c42189448f8919187610a448a86438472190c308901693b711ec04986250c42188c16288971156246c926891c92e7008c3cd491d88f622ac31191f313e9246e8f98a189157188431288ab1236493448e896da4b61fc43eb9240923722ac31189f124b61fc43fa87d70f4627b49308c3b248e276a455c6230c4227bc50a891b24b602543fa87a313c5160e34e86b1011e48dc6128583115632c4862803a912f024c31286230c4211ec4b9896d080e225c4bc91f38d2a25d61d386a6912f189431089730b7a47cc4ba86170fe21f5c2e7860b12d625e461d8970858b0b1444b5261a4c2101c2548095123d498631189f493c712a45058401143230ec4f14bed8b7a089c30b8bed24c133762728cdca50309247fa527b9432182c50e4c578b7e18c462b4b8f8bca177c2128b8ea4f30c6c19c52759a420d02939c683222149be94c865686270c4c92d526da552195a933c69d0711498e66e8d1ea4c316f463b83fd0976193c32b80910c5e0c1430b8bab05793fee7fd833e8127024c2d9848f011e48c488886670b0e069c47091471195495e1428c24a48f182c869522b8d3614ca7d7c63114192f7e2548faf0ba9228e20380950f3d22563f88751067d10ce2548faf21a1024e21988970d62024c915809324ae3724930809308663724358847b248e22542de88a3044e21cc5ef5259860a4806317865297fb0e3c3534bdf8d62228c5fe8095184a225c525831b0d6e480430b86bb17be325491fc059016d48063f887f70ea21d0419c82bd071e498a5fec87315e1228e43989a4912b21cc59144e9860a1952049c433112e024c274923112c913a66e492611b9210cc44b8093247e1ac423d84e9112a2ff42de82271a32228c3ec4bfd90e6257244ac87312811e9635d861689d31ac44398912812737249308dc9012613a4358847b0f4a225404a8bfd080e1e7a5fec87316e52256358887313911e969188b0c8c6f139428444e9a4622882049cdc924c2024a0dfd2050c0e1954739918a81274964049847b02461ac40df8095240221cc253c5b316c106fe21986b108f606fc2de8227184a444443986610cca291c18d833f0ea61fcc92d861717fa2c2a0dfc6b110e62c22049cdc90866496423d926702461ac43d285bd080e1e7c0408093184a44444398987112a19a418d868d03120ef41e3839106761d4c3a687550f421fcc3ac86cd0e2e129c30b836509ca13a40df84c50c6e49a60ea8c5e8f4b1ac443989c28f3f048c254879f0f4a1ecc38c850b16aa138c0c48586a4cf48c44d05201844e101c90052599b924964930d22d092a497e26a864ea45b00e4012922ca4b716fc3188616a4b33724358847b10e628644fa8979249b101c04a84a90f3e1f5c1118d18a49702542544bfd8c5e17fa451c7ed2422185a162c2c5034a072a219c43311461ac45fe922b90e62512451c4331b92228c915924b249a495e9188b26a49b0a14358847b249a2a6c3fb874110e626945789255844e025415d524da4622c8a925c433248f27f4918c681222110ce6e488a324560a14358847b08662ff4918887312c948c65fe86b1247e21cc91852418c863462918c94112ba48c4489523f8d6221cc48f4bfd834a4444333858688673724451922b11560a1435881b5029a2ff4219523d8eae0cfa5fec12317f948e61128d18981b28fc4cd822706360cfa5fed1110cce30342c383b90d7e2ff2219c43310e62882219c47b10e625e450c843313e948de19483d1077d48d61138d18886702542038433153548c62de84071536089c5f685d4914700d401b88a2a45722ac9158039245b0fe41f886d4a45712548849124a4530164058521d86c60e2c68f52159a420cfa909c7e10fc61d5c3db833f0cba142a908c62f0c9d480668c8faf09513c2e5cf850c9df33be478581b91cb147fe27f81a90b0d47de1128c1aa3d3101c89c51518ab214ca89ec69b0bfd4316358832918a92a960c990c5032644443418aa4a18b1ac418882d305aa0a6440c8bcf0cd200dc1e183bd03d206b2552c48f0d62023c35b8311188e199c33482d305aa161c1de80ab034e0f4c06f802b0479186e1f885670a21064e0c9861b015a2a9486291f7155b45cc0e54aa58d621adc34091e90b662db230dc61b22a216cc142847b14222da489e8b5f15361fdc3b78aa512b22d240c88aaca2a3186c8a88ab08c371ac430d8dc910e62ca230dc6b1050a372423d91ff10e6288c5be896716b2048c273861b173e14228ffc87316d9186e3da87b10fe6453c30d91f98d76) (ReplayFast.packedGroup 6 0x14961f88494826b149409a88618d061ac435b862116d904d62d189eb084e105c2d184ef0b1e4474430854d0a2604d438c803b224a03342d447198d061ac419785c50cfd149638c86830d621adc3108b690d061ac435b862113b62d245b68b01122a1204532868d133a10741638ad7166e164427590ed21ce15dc22784650a4927c6310887293df088419c49eb89de153428849e381b207c48a5471993b612641fb83f10e312776313902c93b71a0c31391109383448c11b499d8ace26723dfc3f109310b1e27782c68a4b14943df87ca9373015c057499d827a1462049c093170e024c4ce89ab8ace267e1d386ac933b08fc5b5498f8c4a444230dcd21183508fe4c78093047e1f5c24c83f70c35263e04984f1047e263c30d849509aa24ec4ce856712a526762b18bd10d5a26560ba8478858f15348cf423f81262e1c50982c7131e346c26a8919058e263c24c83f107ee024c38c82c7131e12640128193007208fc68d80cb016613545b08b0312b626fc04a82271d261aec74b498f8fae024a4b7c69d0b9219fa4b6c05701f202ba4abc591167125563ca83bc9213246c338860912121e5417f83c092370f0c1df82fb054522862a785328faf1a143d1c62322211c6609e8516858f024c342847b09e2227c88886250c42188c1638a19123e27d44bc85bd012a1c641fe84030a2227a42ae8a128e33088c5ef42c78126227c163895b0d0a4444310862312a90b1e0498685222218941638719114226fa38cc68522221894311862112a615844df42c781261a148888625058e188431184f10b0e1e8c2de818908f6089c3eb88a11606025438c925b0c2e18bc35d8b671d260b1411f82090c0d1f5e11385bd0d0a4444311862108f6254c3eb809517be100c2b08ad88faf1584581479f8ea21f5c19f879f0ba91e8e34291110c4618843d188a116c11e8e4a9856116c11c663fb87f50e321e8c48d4955914215844a9c4f10a222f441f8805f0859250e3108fc292831a6c33f4921a4ea31da48dc095095207043cfc3fd0242145a189d25b16cd0b16278806100ba145a049c31301260b120c9c6212459024e0c9891b0c46024c8e3808f0f3e193c93784d5179e00e41fc89208f3f188c32784d50f3e192a0c9c91b0c46064a48dc91b0626024c23d8d1b093213541fc91c1127624642d98b1b24b61fc43eb85b3163233c44d1493b8c42193a49cc683126b1884888492d8c42346c24c84d5156248b23cfc3d305fa1e7c1de49218546309432b83150f36248433886049243037c151891d87aa0ef248dc3130b662c8248cc6251561245e19483c49223101486987e19a8e1f823eac4e70b07139459743138b66160c31280930c46346c06e849900720094310823f07e20fe426a891123820c4c5078b5d15fe245420389bb16c609641138fef203217c480743138126160c311849907f2346c26a89112382189406e803905460094310823f07e20b1c23d8313122e24547d287d5044e246420390190d76405248ccafd156e18c42029018922f2d0c5ad891509ce16fc344925b1706297a189c3130fb2282c4b889ed1f5e101c68c907505623b22488cb6b0b06189404986231a36037424c8039054618845098c2516c22c0c4df8b4b14ce16f4203822709ce0c6c34688a29213094430448a3a35231da2c1d2310b662dac9188582912f0e4419c43138fda0c4a2c1d2730126064c2d986b10d6e160c509847b112e08e44df8b61044e1aec64a4897937e2fb45b041938622024c14c8d1b154a064c7b347d5935e25fc4db84e706361a342de87d50fba1fcc3e591f90c2d22561e1879f8cd24442321c2491fed160e92f8d1a8627496c50640938626024c162cb2705362c72049c0930c4a188c16283130b06251414d89428b07160c0498625062611ec32185bd0f3e089c44a809517be100c44b891511460a6c55e48a3812a30ec4518a490ea60c6c19c838f1dd9228e24587f3057a185c182862f0ca9225e560819b164122563118af105362bb23cfc62513460a6c4d246438c422c8c14d8b188b07024c3128623058a0c4c31082c708f625bc4f589fb122e27e404a85bd13fa27dc61d842913ba100c2548ec50f3a1aec7cb44a7850a2a6a189c0930c46189423d82c50626129c4b2829b12ad129e31184a70b06190c4518aff05362c32321c6230c422c1c04a879f16e62d742008c3b15b9160e31289c9053626ea253ca210536283a189c0930c4a188c162847b112e190c18984a7044e101c68c88ab0fb21fb492d8583053647cc4aa4879874e3bb22c1c5b312b5129e04986250c460b1431084a712a60a6c4ae44a78626225c32180930c4a11ec09180950f3e1004253891523e60884310858318762b6c44a8a368b07297c44a8b5a894f188425343138c86225c04986250c460b143108313127616f41138939128230ec48a892d1242101418d868d18ee1f6436684e309ca46ec49a4313912e190c04986250c4618846bb86b508f6048c18985bd044e22ac202890923e647fc5818abb0b06291c2d7831b0d1a154419f887915e9243627286cc9213188c3128909122a243461d8a311572225618d889524b5243657e8c0d224e496a484c62316162c0c92d87f10b5e1d443d9853f1ff50c4e091847b15f62c2448a8a4106361a3448483130ee61a5429f86a70a120e3c61b87b88627))) (q (ReplayFast.packedGroup 6 0xa7c5b54313a38e0ce214fc8830b7a0a7c19183190cfa138c4df8a13044e1e7c3f88b6d0fae2c0c56d8b4b09020c4a56dc4e3053e0c8c509867d110626fc18c85bd044e1e7c3f881a50b1611ec189c617062618bc32f4ab1844e485463b49bba28e0f9a32fc67b0ce217fa14fc29f09c62daa14fc88322ba26ec27189bf044e220c14f8b4b0b7a2ce42758ab114ce1a4c32f4ab189c6220c14f8b4b167213ac6129237050a06245b689570fae15e458187cd090247b232fc31b0cbd297e34d867f13db171c5d3491587360f8214fc29f122926ee2718c031425268e01c823a853f28c40d2880912360f0c3ca829e922b13c4876490d8a962eba484c47b0aed220e271813516c2138c48a893516d626fc50985bd044e220c33e86690cf60cbc1948a6716da1e8c4dd8b0315b634640d2858b0fb211ec3f683130c2e18bc484488389c626fc49a8a13044e2dac2de891516da243456d89bb14ce48dc0c489a307a2220a4ddc31b0d1a197e44b865e921b138c4df822716d616f447281a5137648dc1e1880912362c0c5338795053e346418d868d167224343ec429f834a0f0c10c8039077e0f5463e84f70b3e162c14f9145092926f668c87e3112f1d5c44b48838cc2220a4ddc1a50786246c10c8795077e0f544048a31228a1e8c14f8667228243b24d1c7a316062e7c4d18d18935f188c25d497f89f2171c4a0495589f2315248ac4e31641228e53184da886b0b7421a488387362552271c73f1106138c48a81350d622d7452f8b3116be2c64272911d15f6457c5058ab1168612042c885770f9644f42df91f316b5138e441873f09c5208e52c850a902f3e5c3a647b390460cfa271c13509c6457c8cf85a30f662bfc4dd8b1d166a283c5a38407044e164443c8429047240523d9c91509c6457c8cf88170f6628fc4bf89cf149e29242408407044e164427586d718ed1ece48a84e322be467c40b85bd0b461ecc04981350d1a21e411c89af063608944de84e72382228a4decaed162212048fc49af885225c44f689f70446404240bc5bd135e2cac58a8a55140a2bdc34984e522591ece5088b69163e2d242de84e716022cdc532848113891b0e8d48d1889c72454358911d16d22c7c2de84e31692139c8af8a11074e0f841f383c7060a26f459b8a65044e1a4c2c8913d0e761f2c40b82b50aee185436144e38d62447458f8b69034a43448a284e30cde19e433e8a31077e20241e1891b07aa0a143ca829f091e20ec26b86091db6444c3f887b3074e1aa486281c8a3ff465c68c501189ce101c2408c770fb2453c2bb858f0126101c2408239202147e62c8901ea38f348463b49c58b2227128e0c407080a2ada8ddd19718ed1b5e36b87d88fc31f8468c519f8d0204d4888862d0e7e2ac257bca05246a2bda4aac32912aa214a4e2d13d1389452e36687d91a1102a605481cea01f10146a64ab1834a43b433e83bf07aa1ac4558911d201e20ea89ec31b0d261f72892c1890391220e441866f224944ee34a905aa25b0c6c8d45125827a159c289511d8c4621ca889c5bd0c3143b60d28b970b16278c55250e7844e479c15d90d38e821f8a868c1a50b162e5c24789e30b553dc625781ca9d2309242fa4c0d82d607222d2c4d30b492d968968616960f142c8cb90d0945706945154add844e49e2253c481080e1b2474887b503121fcc25383c29347453c3ec4861a32e175a09ac13510c124d61918c02826b276c09a891510f22b740d28b65126a2c7c58e8aed14922c544fb8c0d09020c6c58d925b13461fc41c88f70926b2b740d28189122a276c34183a70e7e0f9c1f08c4305ea24d41d38b6916922c1c27387cb0f660c5c07d817d030a4316090853f0a112d9656e813516c92b7643c89db026a2b7483ac67112e92c1e5a48b0716012d960d289db0d620c8c1d1834b0d5a1a9c090853f0d2a27c45b48b1f1692139c28487b50fe62d9265dc31b09ce32ea816c3010dd540662ee8061046d403e2d580cb1f9d3fee27c910a9fef135c2d24c038742300a7f7c4d31a353ebe27c867e9f4b1bec3c34f97a29e15e2606c6210d2a250c60692049e170c6c110889695bb2b7448d8809004600e421585e09d933d0c2ee4b6596922c045b2848124b53b1610486049d2f134c24a4e93824207226a3c4012275350e2e0913c992b18f48a346d584161b52626c5c10bc130ee3109204986f18842f24c0d80c22ec438c823697db0e6c5c14b9f96062b6c5a590ff16d52e0e1e883e0960f139c87f4afd804600e42154af38d0617046264add8cf6171448d49a38442268a56dcb4b09ce2c824f1c0cd13c52ac60498aa589a616aa520c9eb07790a7e015821b053e037a0a3c147164128c604580311235051e56c8541167104d60a3915f0269051e0a386830d622904191814910ee0d320a3c9db028e0c8c0a4851719ae0d3427984f51461051e0a38aa50d6227c45084aa5828e24e4552814914452a964ed851719ae19f427984f514820d34518d10b046a03145184a41828e24e45114a3785e203e418b4a318166073a50ac3bf078202344f549f9811602341e049eb865e0cc401d499d839e03dc0bf489f81ba032c18b46d585e20a8a295c6831a85051e19a8135826a13c40d2858b113e134c4ce8517028e33144f185ab0a2214ac38c891b0cf61b544f58b6c8dab188436a499d8846) (q (ReplayFast.packedGroup 6 0x37f254ac03515291b2659786c9167d303603085dc97b30d84310868322221adc33985e31637034c0e581cf0116457c0878be500be00644d3c3f1007524b624c85c307e2178a3fcc24916351e1608081528e070c4416c436186c2188434186b70cee300a21bc4c9140d0d8649c86830c420d8435b86af0ce610dc5d4892d0d06188435b86730bc6016c5d489a70d06188435b87890e4e021c00c86f3240a0f7438391f50e8a0aac16987030da232dc8af91770dea2f643c282df265a1d2221bc6830c421adc3c48437071e4bcc94f86f9010a016435786f1239e0f9c11b80b3007208248af849d0dea486c365806905ca2f3c0e98729051212f426f44378d0618841b086b70f121c2421b83dd17d110de34186210d6e4a7c37c80850d5e1b1c00c82e7125a1c3c394849d015a108c03584c103261c343fc844503ca0a248e443618c420d8434186b70ce6177a1b0c05906c20e3c3c486210d061adc3578437239e0f9c11b8039041216cc88f921a886f01641b0838f086e269e97991cf016510de34186210d6e01641b0838f0f1202b411b80390412457c21b872b028e0f8433b8b5d030a07b48db44378cee15c45ae83e107ce46dc90d80db03e232a21b0c361086d1c8e21585c30bbd1c0e18882d307c61b4e17d82a88b4f3e5c4bc44378c4248143c48089036a1a0c35b867301a61c2437985e317ce00641ee87070de247d421b81c90d9605ac0e986ef021207ec38e872323ba1b4c0cc85a70e8a0aac05082d3060e24f465b87028e8b0904912443797ce00644d3915f226e02b4153922486c31e2431086830e8a1adc21b870923120d82149c61505251d163c48745086f2f9c31086830d6e1c2421b80188e8b1e2431086830e8a071435b87090cd619d40bc8c0d0e5614e40a347458f120d82368c30312310d8694f80590c421a0c35b86af0e1a1c2437c86d1009a45ac11b82ab015a0c44496870700321c9c16e8d0707da1bd40e491f5134e0c1c07f83610e8945ae0e4915f807200d43579173134e036c8a5d2b90031431607c8d769ff71a0c86286831ed63fea896c6790b152bb60638aeca1ff0e140b9838c976f058c5ae8bb721db0bfc12950e38606192a868c5231959431619091028b070a7c2c18b16a09b06842c342998532346a806d10b1bf2403280ac69d2023353433f500d82660d2a58ac04100e9253e58a8dc3129e3fb2803c22124ed3e5e4ec828b14413dc6871904d21e53db622784691c053dae34f8e2c9d27177c33d83489cfb15842db4df9864a0c9c01d4d4d865635326bbd19d0ca532f60f78184974f32f41524b15974e2c526a6c32d007534666ce85231c49340e18082529917421486183ab1f7131f67d6834d064a00ea5dccab30c622aba5d3c27104b6374a5cfce09210e09948204b5f8d3e13ec196867e96bb1a7c8b54b47815a12da59ac13b069d2cc65dc8570962b40ac4a78df89627322c140827d04d6374257fc111022619fa518ca31205609b46fc4adb84922d9a546c4ff0b0d28c6133827f1ba5257e1e9895e891b12dc546848d223d278e09a802b138b14fc2db49bd955620fa48dcf6d1b2211447b54897834a162a441c9c7044e28723ffcff9201a185480346178b7a185a3e6c60b16f51b262408af4805700ac09a85b70ac204d2316c01d1131141e34e8600805704d4358802b0cfa0c64334832306522bfc28387a30d6e1f3431687ff110627245868b5714e6089c20386c9112e1ee2441c5bd1106139c48d92f71362035c6a682270d1a261a4d8c40715b5246e27385bd12362c046a6491b880e101423e8aba910726d457c8a5d044e26f23ffc9f51442274c50484070b7a139c3468d4c8c5b06942c58d770c591f3609a89a511622c9c57889fd1496089c2de862d162e12043e692f71582100c5588bdf0242220a3e6cb13053e2712316ccd9034a2e5c2cc85970fc226ea283c02b15fe19a4358862d06461f345948b7d026a141c97b8a2316b22bac20280d7044e272a3e6c3290cd20c6433e86b10d6e2ca43e68b7d026a16f45808b59053e1b343ff87b10f9e142409081c90312340c2d947cd834a3dc42c5462d8c5a1ada283c59518f900ae0cf802a894f272c1138a22833f4bf409a40d7a3761b22051c469171900ae0158aff0f9a035c0518b3f161a2d5c27284070b22141c3d8914f0af206240cf40a38b7a300c48d84a7080e26d459780a31411246e57c8af513ea0a7c2c8868b16622fb452347e1965a16da06bc1350056069406b47cd80562bfc5898b2715e216f40cf8189034a2c5c14f848121fe1f2c3e687f315360a146128a4b227a300c4fe419f826a035e48d83c30392072c0118c9f23120f9a051c4e5044e1f82015ca31026a2bfc01589b10c4616cc0cf85ad01ae134c25b81350c4616cc0cf80a32235067e0cf89e293632df458a829f168216f434585911652272c6018a23044e2cc453a8c25246e0f44142818907c615e418289b10f992cc689e831b0f961ffc2bc87b703123a4c2844b1580562d62580c68b0d1a294a2b4c6950ad12bfe8aa813495f716f4113831b229515a62b4914c95ef15a42db4aed819616b241dc56d229900ae0d283bf07a60f545188135034a246c8a2802b01be123c2cb883a95b7101455d44e38806184473e429f89ce13ac5894135853e04d42718b60910702440e7429f89c6) (ReplayFast.packedGroup 6 0xd6a9a9d1cd0ef52a1607492af09422a1269cd2af07d20fc421d84c11a714d460f08784a69f03bc94c52a9824624ca64ac6810d0a2c824cec95b02462c8247ac4d70bfd1b76334919f06d114de29b853f0d0216dc59c45378a7e4d3c954860d0c22325409086610d021ad43438667133a49bc327865726a223e450e88f50246258c29b86dd09ae14ca9a8c6b50c9e199470c92950c7a01ec9a8499d8d06199433086810cce240498d92950a7214cc2ff860500f6058c0b084d7060237fa29bc6610cce05844ce8536a6a3199433086670a7217fc302816302c24d4264ac1210d021a1c44c89e911362b94575812312661ad40e7878902fe05843278c950cad4d4631f8dfea69f14fc34186810b6e2d824cec99d0d6a07240f5911aa69b16dc56852a98d061a043428b230cca198434086850d6a199c3068611164a22c445a8ac1165214e42ff853303de135c31f80df0cae03ec23c4b11809a4aa24a4c6850d0e25244ff812316214d2e18e934985160eca748c6911d214d1e96d91870ca14d1634286b6a68308941c8831b17b54cfe17f918d04a2084c1a4533d95fe00ea99dc29d07854ce61ba8250a66f015c05b5335864a0d22999c6290bbd4cc621185109ed73dac01d510383d6440a997c249063e0d8a996c4310aba10b27bfc1db03be3dfa995c06526551d1635982d30e894cae033806b1b254ca627793278d3e058c29c53258d5e1ada92fc04f24bd4c8e8a583f100311b5e27385bd080e173c24086d68f7744e427287baa63f0f2c18f83aca62313ac6664f8789ae4c42733d31f1cce06ec7c353218c4e1792428c4ef10a14c7e0de8e66a1df06f40db8e629f5702140418faaa1af08241bd905585fe0942824c521253d3e2e0eb80f313093c2617e82a887830a140c483ab07822a2a77ec55f22993bd673f905321aa17c48774e7f9cfe41242f490549cff17b42f590d69cd739ac0dd81b71cfd39ae73581bd1f153bae7758e4c9cf739ec7204ef39ca63bd40dc8f089dd73c140dc8ef29cf73bac0dc8efc9ccf39ec0db8e66a63b08841118a189383014c4e0531b96ea18345bd53198c222dd298bc391144537fe6ff80dea62b0d1c1f35313808601d2988c3030c8d1d1e3908746a61f32c4150530d89a616048cc530b89a64662984c57303593cfe0eb8f3ea60f20dc36553058a42150a981c03f00e92ff65fe81fca60318943118999012a2aea97fc31f075d4bee0f581aaa5eb0dec1b883e4a5e702140418e64a5e307548eb890aa5db1e0c37652eb80a608f411b86290bb94ba607981f68423084417c8250a5cf08e41a992e586420e5402e834aa5c7113426d52e187e23a5a96ec62505a54b6e1808256a5ab048c68f52d382c606124cdc99b13414b4625f84dc8a9b15348a6499b874e266a967c24d046d266e356856d13354b366fc803b025e0d2a965c39917fd471e1cb8321238e2eda3e8c4d30925164e2c9819923ba1f42964c3d907c94b0e27d8538a5830e6c1f252bf872a26a2953c5bd0fbe1fcc95385d0a57b1abc66f52bb80c2269a5dbc397176d1db63b68578a56f17c42f590a4a56b03d426e52b381ea0ba425f80830e9148e60208103036e03ac0cc923900e9468626691a0a563130429091a0a55f131c1f7843aa55b040c0e98198a5570454456484183c62102954c3eb088e1414204525183ae2072293c78b2252054a276c10109da149a6c0c07100de360240ec0eb10392ff6928807491c310748f048b980e201bc33d866d0711218e18e86cc8bef304c2fb401d91c2218c00e88791119218e47092a910f21cfc44688b917fa1a544314bfd97fa2382954c38f17fe238260dc52314d51f6e3ed87ef18364a9e889821d050a0b4a952c621083a3f0a8d5c2fd196246aa950d03104792a0e2608a82a51b1a5c94644378b1e10da603c62b180d2ea63138ba8918b07c4462498381ce260a467c0e5119d2e6e3148b9aa2bf1ac48af4d558d320e7c6aa419583ae0652904c06724114a7e0ea8784a5331174022807494d72a0c2289129100e005c0028a6a995b020c656529780a6458294ac55908f14a46187830901bd4a362a9914ca517048c93f528780be10aa941c5610a2549b6936864ea4eb0b6416b8309055143de15f83dd078112e6044808f0971437e045808f0b1505960b285389c6343dc86f84571c613dae6a68f6aa4e7056c1c4526586021942930c66f0ce2047a92fc0f70165496e2e184170bb949364d3858a832f039c0cb47238e461792923c67b0cda0e1a920c555240548e68ee86daa46b17f433f522d89ce142a912c69d0c09485690a82d4a0231a7487d901089eb13c427a9172a213442415452158c7e0aa28fcc957169547b62e291769f5f1a7c7d7500d846a40328e4c237238f08245ae42b585160ad28ddc59517f541b68058ebb056241b28d4c05d046d449e893861890ff1c1c43f86ce89e7105c27985169c5b1a6c716519f811602341e151778c42177a8b5d19d0ca9269e04789a6a20707c41df4cef8d5e353467747458e0e00643a286f2951b068c54642f185e20a92677c4f722052f9635b8cef03952f6614583ac90ff469c93282af0df11ff6025887e86c30d84310868317b2444435b87fd062247541f142a784160a9a3fec1cb039e457c5f287fd07c1406633d820d20313e5e191834a995307a48b94b2f8516)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45c45d74453916a23c41cc8033003e10c44548477080e226c2298e1a86df0344066808f005e022c0b385ad06f644b491242c78366023c046808b058e368c6f88d8b1be615d43cb42c7858e06cc06780cd005e0234045872d06de241c0b3873f0cfa19c4299855511c90dbe047836f06f638141358dda8e5b06cc3cb8399019a00bc39684810f1a059c34e836f0d4e23fa3c6c78d0f2f033c066808f005e02340458797120e059c39f867d0b1a23523cbc08f01161a741b7837b244a19e42c686a711a91cb61cc83ef098e06cc2f380cd005e1e6439684870f2e487c9298441087a146c224816706a20dec8548dd68e5b0fbc26385e7019a00bc045878d02ce202c396878f087a11246d385751c391e361f784c70bce033c066808d0062022c28d869b08821e348d2880b120e19ec449479987320fbc26381b30bce033c066802f011a022c3cc8811088610f43c691a51016241c0b3867d0ce24542408c1b30bce0e6406780cd006600bc00f808d011610b421788110f1a4694405890702ce19f433888a090230fbc26385e701a2033c066802f0882146c0b3837b0c0e3434323480b86a20dec8548da10aea37823ccc3ef098e0334019802f003e121c3cb921f24a6110421e851b0886114c0b3842f06a20dec66290a91bbe159c46a42c78bce0e6404780890066007c0458d851aba366c6ca8575099a077c1f782c7090e1e5c3cc921f0e26110421e88110a3a110c2248d731b323644287842e858f023c6ca80891aba12846cb41b38bce0e64047808900fe023404592510d2a39a47068d6903662a241638d5d1b16366c6ca82e7099a0fbc6cb820380d603a41014569a43e10f20d9c6951cd238346b480d10066452c066808f0116149c662880b1abe06cc046808f1be202246b28033003e15a4217888b1bd9357e2938cc5011e0224019801f01160eac6af8dab117a15a42178da7111712d447d888a917b022c04780d1019a06ca438c78f1f15202e29380d10066452c066808f011606cc662808f0066007c046808b0ad210bc2c5867d11f60f14438452781a203342d4928d0b590b1e34a8e691c1a35a40f085e700d6023c044807f011a0b1c7148d6f1be6131c1738527243e488c0728dba8a4f023c71483ef098e00cc00f8441087a148422184491c6238742b3842e858f1a542f3808f0066007c26685230a4e202c220843f07d6110c70b842f1dfa0b1c45e480b8116023c6d581090f1644a440d45278bce0224045880b0f0e47746b585271abe0eac08488ea9ad7202c3c591290a4602340458da3021246541e58d6a8a4f179c405921f099a0784035807f01160b9c293922301d236b26b4c5e7011e022c7078da51ad2363c2938e109c1b05cc8a64d69811e383c0448d690d2a00cc00f932d0ad23bf421788fb1c1a12d4445c4a311154cb604780d10066452c066808b0365149e0ed81090a46149c40552fb93f239c2928c8f10c22389e4828db7913647444724da9803e4afc67e8352979702340458bca9ad702340458da31b1637cc14ac80b052a23aa449c2510c09219606780cd011a022c1b6890687330e64432808b1b5202246b58cd9105a06e46db48658d2a1a9c1cf8695019e0234018808b04a2181433d83c30eb90e6644992510c1a389c067801f0062094c6ec82610492371c43283990479494630688f0a3a300cc00f8d0d08f24cb423a4e278d4e034406780310d32192c12c88e79c4e17ac6ec489391f2224c35680cf003e00c41298dd904c247446e3489391ce18442b78892971f189c5c751e38c4e17728a0c62510e5388e2118e231751035616b82d901aa316a869c58b25f6161269cc03b03522852682c2d701f202c2655c5c504562ea2638c6830d0e31c264ac38f07cd23665da88d91a91314e15e90d30ba91b7636e89fc929319a48cf8e7091b3114469946dd880e27d229bc10102a905fe505822312e101e629f85b700f10496343812480f31a1c03c81258d02284a03cc9490a0a14fc090807902fe061c29b8123024a325468281cf039216dc36e8d391846029c341868711b2321c5d182c9047a338410482651955236634186850d6a1a1c21884290072110c11e8c5307ba23641694d398d061a1c11c8c988dbb14fc0bf81c91886079c08a81cf0dba061c03786831a720f8c4db86610cd2199c94882c1077a45cc2cf8532936f089411089b69a730f7410e81e70d021ad446c82d3026a0f6c181865316d934164a481230a7e1a042db895a992b048429f807919070e6c0c34c71859208e2629cb8d18b249446414949938a3252382c0eb00e901e629f80790b6e325203cc53f024214149ae853718e201e422186830d0a1c146918d4901e634cc26081ff0e3e1c9490f87af1a72478c26d4705836a06f40db853f0b6e01ec03c81210e0a0e3c0c0806d0a6e2f8c6298089015e296c7ff81e71292450494883e68e0b14dc29f870518e234140b78c330b6e352494f81d5240e1c7c97481b526b14d763c481cf0b6e4d6634086870f8f284c091895a8e0b27149ac853718e24d7463f816f1832040494f87050e161bec3e3935f0f122f1402381bd02514d7e2218542a6bb14dc9ad84431a0a05bc619929f0e161f1c2a1535b8d0e1a0c029823d041608e435a87890eca0b529acc6830d0a1a1c58c822513ed2a8e55192aea6af1a045b65355a476) (q (ReplayFast.packedGroup 6 0x21be07a84450f5621ba6aed20f0f5934de06480cb0c9134be2278e569a2310f466dc5ed1cad32fe13b8e46983309cc7224be181f639141398e56974b13548714b9f81ea13824b9c97300f928c65188e5096cb13047284b1381ea3942544c4c51ca128c639b8e568e9732dc7214737898201ac227827d04ce09cc7238e411c7e341c71e8e4903ae1d2c62280130e6d1d2e3a582731c7e09f47238e3d04ce39046838e4903ae03d4171830705561304035921f244602143ca8e428e97113c07a84c112fa1d2a4bac3dd1c91245e72b826b02de391a479cba524f9239e3e38b209187399c69b48bd9e263c6c1568f2088a713ac22948a191423cc42518e509143129424f8e4e9103324c60c8c8911022fba44dc6830d0e082411e489383aa14840ab488b89821134270436f810a0dba440c52100f121f602f814c90df127c9684869811214bc16b486781de119c27092d700e9049609286830d0208945b048658a3e01e242acc5f2412005c21d426184c2402c820825f1c11098642a826d04c2370a42acfed04f2374a40ac8151fea0a046df481584ea09dc6f14811962628c45cf480ba03208e2401c11b03551fae22884451c3d0d567db90bf21563df47f283551dbd1f2607d879980aa01f23cbc56d0ab6168a3c6cbe108511d7627789408e6b052466b472d81160e6c87b875c8c870344067864a8c27048c77c43c5811e023404583c50cfa162a25cc6270971182e0478089011a022c04a8ead1cca12040c888808aef32fc77945578aba16da25cc423097114be00f80310479149e11b8c3a88a712045b285768733188c327436f85ce482a0c6c4570e69009e0c68026851b0224046828d05a90cde6888ee8851f39dc7c181bb1df50a36044801f011a00c4314823d05a106368518e71019a033c851808d011627e483a8906804f3364013828104f209b40c688891796217c045923713f221bc1e3831b0d1a20520c6c8ff004e0a0413c827f04da033c018818d04a609441468e730c5e0a3c427828b056a1cec39c8751248a1fb493b861910be196c1ca83ad078e0f82147c0d1019e33f4323428d819e00c412888ff004e0a0413c827f120a33f46d4884f10be06ce80385570569063641681b3051a0634044808d01163e6c74c81b91f790a36047808901163a9419b8fa0836702240458ea31f3e06e47e0418d804e06cc044808b08ae063474d8e6307560f7474f418d87de131c147828b051a019403f80e3007e0634401808b09423e8a0c6c18b031a1f220d9c065011e022403f808d011640e474e8f9d206e409c071803f0316063426383ef051a0a3c3e44027804e06cc1b442c7837639e20d9c2c703661884068926c86d3428c48242c7804e06cc73982c70366009c73985c1244a0da4341808d0116188467e90a3246e23fc427888905161be435b4369873223fc061801f00fa110c2f383510b960224046803101160b1c61d86130fd61d8c48a836d246e33f44448237109e0cd4419828b072620b47d38eab03723f22163c0d1019e191a013c027058e0dbc046808b1ce227e41e183dd06d219c435388f886df0dbc061801f00fa33f443c890486df030c00f807d25f6114c73842c783664bec01382c706dd11de7408eea858f39c416380c3003e01f4229c0311796007c11b80cf04b2034443c90e310de23fc42f884f11f208843188642858f022404682c686df009c97d80cf019a0234045890706d219c42294369819e0344325803104b2239c2f68368858f18a416a41b383660b1c23b88f10c1a23e4013c0d1019e033401380c3011a022c6ff836f0ce2436223bc0c3003e21e403e42c783660b1c1ccc6990186007c03e856f22c50b1e478801f011a00c4045890511fe0b1c1e3923719fa0e6c444823b109e4afc111828b10be3fe444e827d0ed6122c15a42c791fe022c04689171112007c044803119fa08ec42792bf10aa217c18e92c1060a0a2c15a8f991d121cec3a8833f024206ec66b882c83670b1c0d98399214623e21ccc2c70732182c8518e268733428c47842c783660e6416383690bda114e4ba88f886d3033c068864b06d10dbe48392fa86d3033c0188259011e376c04684491bca17a447942c78ce2033c0188259019a02340458907078a0b1c43488f3110217b41e58dd4858f0da4067803104b20344046864b058e0dbc22485ed10ce0f2c43e44499b9e18546f2436f9bd6185470942c7819e00c412c808f1c1e36546ed8e7f06ba219a0d9c0cf019a023404581b3058e19c434e8906858f0b1c1b781b3019e00c499c88651dfd0dbe06880cf23a50b1e1b78453058e053c0d98399019e0334046808b089219e433d853d120e416c04788d511fe230c2918e290902343445444498366033c0188605267218140d988650d4e23c43088db686df06cc047808b06de11242c6866f0cf219f430288650d4e2392224c1b306de1abc45e436f811e022c2c5866f0cf219f430288651dfe474435388f10c22226a163c1b30bce0e6406880cd011e0224019801f01160b1c1b78d5d1b2a114c2b98cc519b616ac2c5866f0cf217fc2248d91085e47447c3444987de131c22484a31a5e10f2229c36f073203440668033003e16a42d685270d3611dc2298551085e23ec44d44539d0a114a23bc4ef0a9214e21b7c1b300660dbc297852d21be149c74284530a22) (ReplayFast.packedGroup 6 0x40541284ca3a4c2197c2ff8679023d306601a8db687f70d4412a4297852e0fec72282f31c82245e48b8c6087f7383c14b8a891c820bfc18283fa9513099c72b47118ae62f3a14bc02f052e1c4460c8e40852f0a5c72487111c8201a408a8e3b052a12f453d8e4d1512396426b84d51ca2395472781df1a5e328c92e4a899462391448b8d5b04d2362a360c3dd1c890a5e08a8e3b022e03fc01a83c7052e2a243898df109ae13543608e549be31c44720802f1833395c475c7bd04ce09b47228d851ab51b0672788eb07561b02544ca7b022a38ec0ee87111c8201a404182951b2e073214bc29714f7336c72846c194f6390a14bce59022a38ec0ee83c70e2239040348083022e0a5407f8037006a29ec72182050756306414b86151c9e2a240e68713033a15cc88f86c11ca93066041829524662a2494d4a7b877e0aa2388c15b006a094214ac71105b600d41288711052a39641748e43192e0bbc1e88e4882b337c40ac42958e220b6c07f8035052a135c26a8e511c9a39547278a7b04b20d446978c191c72148c4208df1a2564aba60cc0350e220b6c53d8259177a2eec08a811907020dec72491ab1be129ee14a8e4d09aa393c1f784d71caa394438880bf01fe00dc0108029005e2ef45dd85e71cae113c21e878723ba29ec1d489eb11d6344408e8e3a94f70a542f384d51c9e135c72a8e4d0e220b6c07f80350f7a0aa472182e71c920f6c424835114f638e214ac71105b600a401780350f7a037c14a82a91c860b741738e451c9236146ad8c191cae38fc6d5918a852b00bc16d80290e2200dc0108035177a2eec4f5829504a634462fd9234852b00dc1d482db01fe1ef408c84ff023a13ec71c8bcf1c76393c32585e71c9a0a542d68e548e230b6c014802f006a1ef472082ed05be0b9472c8e451c861c44151830b0c8d1c4672082e51c860b6c01a82a905da396426a8e4f1c9a0fbc26b8e551ca20b9472182eb1c9202fc07f83a9077238ec4758711243e34bc688497d92fa1b82707cd5b04fe395a6c7c1d91b1d36561ab835d1b2937c61738e428e9707840338cdb1c1e37c436c924f239a47c448580171c9a13044028d690bce1d2a6f8ccdb1be201d2707c1e100120014021890b1c7e1c2c65a878f0bce20147264e0d898a0bbc9114e059c9a38142f48e569c0b39341f584c1088610f490f87ab1019316e7258e4d07d61304035808f0886336c3de84d31c0a396471e847500da03ec6c292ef18b60bd47208e431c9217c40eb85691ad1381626987bd05ee361423a48a19c9e2284968429385d20a4a6ffd209087537ce3de82db05c636147224df188d2395a6efc7af10191ef63de8e4c9abf1ebc26d4cdb81e638f241ac20b057e0a8a3dec8351c821ef4630cd5f1ab51ef63de8e3918c205c466d4dc3888a24a266dce510f7a38e40f78e551ca616d4226851d02c22b0a630ce510f7a38e40f38e3b0106074441a8e4100d238f407981ed1c920bac0f78e550886363a3dece51098220d472081d11c7a03cc3de85231caa07c40f58e491c763184175835d1b851ef67288e3d01e613046ef8e4903d238ec6568cdb1ca238f426080f3106a390416f8e450f7a110c96c843e9bdb1eac27047bd9ca238f426080f314d6356c3de8e53106a39043b2817b1c7e09747234cdb906a336c7204ddf9ca238f426080f3106a39041758cdb00211ef671e8e5103a203cc8eb87bc9bab1c7c0fe47bd906a390444987bd1ba932c665882a89bab0d7472447bd83a207b40f481f11c7231843de8e549b770e6c0c0483581b2375471c8dbb1bbe215c71f816f1069377e6ea815f1c7137566ef8dd51b7537ae385878f087d377e06c82510046031c6dd807d088638f41088e43010a082471f82570bce07447268e5704ee391c0bd8e530a42394407984c1087e21543c582e7225239240a981e918c137566ea824d06a2053c71e8e5711ea391413e8e4702f6394c7268da31ca1375606c8caf04ae38fc72b82770736391a6ddce571ab6036413c82811c7e391c42b83711c7236ec71e4dc38106482a220c0131c8611042f38cb69b77356c07580d91b8609e471f8857196a0d442f38e4d08ae36ec72a81eb1c761f4c38591290f1e1b7c03a8009100a39426e1cd5b04fe39126ddc0eb0a4613345358e509b6f0d441284835906a391a6d6c1ed02cd36ae1b682811c8d36a60ea8e3c9b4f134c72a4da583c235a247ace391c7a366c07d82f31cae009c1a8807104a6179c34e8da100fa110c1cd8cff1c96394472683eb098210f43c591290fa6055c4858e3b0a4603fc72a803b03d6171c47a8d849b4703cc449888b0f5e1c2a6d0ce570736014c31d450180e20de433f83f5023243ec2804cbf9b3607f241ac2771cad1dde1f7843c8c7732fc71f424b8bce394417c8e43010a0bcc72283011cb2019c16d80dd01b203d4262898525361ddc8ee863b0c2a1b047278e550b5a15cc2c08e3b18c20eac0ce401183c2019c1ae800f2446492492980150495003e00780111069366e0ea81d71c720dec7244c199cae032c06380c9018636646ad8d851831366613c8e569b2f39442608e4c9b2b25d47234d9180f603f26c7c4c3221d362e1ee8e469b0b01b407d80de9ae7073c9554c8380e6320a6b7c2811cad35ae0eb82e10f2535a604282e7244535967208d5f84da395a62ec3f518b9))) (q (ReplayFast.packedGroup 6 0x2eec2338029253238fc725918b04120de462e4371833a31820b9c19d1ab60dc40b98d6f1c8d0db61b68e4486e306746ad800f0f7a320c0b34295852a0db60ce8e0e852b391472b836d0bce0a521b6c19d1ab60db4038826d1c810db6013819d1ab6003c3de8bbd177609b413c82811c8238fc72392ef231608241b984bd06d629ec62e8e4b14da393214bd16f04a50a560ce8d5b04da09e47208cb51c7d067614b85e706da06741b88e44833b39441b682970bce393414a8e591cae009c03687bd0982113c1e7830101be13540ce8e4f0f560fee1f7856886db0a5c2f38e4d052a396472b802700da003c5de8bbb019203ec7228e510982113c1b68e410bfa09cc13e8e3f1c8e014c42b820906d600ec6888c5d07d20fdc725843d1c9e487c437436d9cae032c064802711d50a5e72b802706da390414b80c9019623aa14bce4d1cae0db472085ed052a39640138e3d00da1ef41e782971c890f3e5448e4086e3393414a8e591cae009c71e806d0f7a0a5e17b82971ca2037c7278cdb0982113c26b83ef1caa10f40ec920f0f150db614a8e591cae009c71e806d0f7a0c0496d8d03195e366c0118e3f17c2037c03e84431c7a394466d84bd1aba138214ace57052a17a47264295852a39421aec2e324450a567268e570e6e391414a8e5306ba05ec3b2863a86bb0a547298e4d1cae1cdc722844f19b638f42378e4b03e6381490f8e550f56316c450429586ba236c7268e57089e336c267806b004e222c3d587af243e10f421f83ef0a3a14847278e551c720a542698df313090d767268e570e6e391407d844f19b6133c31780270f7a181c977835d06da392c2378e5311161eac90f843d087e0fbc28e8da71c9d0db6726862f0c0e0d7472b80270f7a1cdc72280fb25de113c66d8e3d03e6381490f8e550f56134c450435d9cae1cdc72280fb00fa36844b9424b8982075422685210496004c42a424b889a092a14bc4d505ee361214ace3d03b2074c72a8d731c75092e0ea85211bfd07ce2608445103d06762608d2f173d010e8c38cb51c7e394402182751c8d010e1a8837106da38e43a58e488053010c3828e3c802336ac72b400f9c9a2d9471e8011001e39641fd8a7b00520a5c71c829501fe49a2007c00f1caa004453d80291c9a0a5c71c829501fe00bc3de83cf1c8a394471e81d514d6356c6c284d31c9e021c62f4011805207cc7208e4d052e38e414a8a7b033a39642f880111c920bd46ca419d805207cc72082971c720a5407f830305fa392472181e106ba29e2014ca7b052e38e46d482971c7207cc720802906ae391c0ce8e491c9a148472986c104ca3062014c51b0051067614b8e390a3607cc720835d0053092c14b8e39052a03fc905800f1caa067471d8029005e1ef40438e4f09a6160457680de8497003c72a819d1c761ef406e824b010e393c12cc5810b59092e14b8ca31c7107ce71e81f305f2390c042829505e6391458982971c72019c17f8e4903c21e4c38d81e103f907ce7288a7b033a38ec08e811b052e38e414a80ff006a2ef45dd81f31ab638f40ea824b1cb234441fd8e1304b1092e7268297006a094472b88f50e6e39120f9c2971c72394453d829501fe00d40f98da909a107ce7268451001e39540ce8e3b006e021c0018e4f00ea134c2c084930dc212746af400f806a003c72081f305fe36dc0078e4103e60a5c71c81e31c9a148c0ce8e3b052a03fc53d9249010a390c1dc8c9683e7392472680ff052e38e40f988410e161e3c903800f1c82078c2918067052a29ec9248d69088107ce0078e4106a20a5c71c81e30b1e067471d811d006a09541288c850495003e14b8e39001e0d740f98e48801f39344ba8e590be20a5c71c81e30a460a5407f8a7b001e49220f9c1f31c8a0a5c71c83571b1525d60f98e45052e38e40f18e4d0a460a5407f82f714f6317c1fdc19d1c7600dc01a8085010e390c1fd8e4e83e70a5c71c81e31c9a148c14a80ff162638f41e78e5918be00d40428e4303e63c221e7ca311c9907ce0ce8e3b1c9a0a5c71c80ff07520ee4724835d108207cc1e743fb89aa0aa40d48bce833b393414b8e39052a020c4ba8e451626067472a84cd21a106767268b6507f6392401789751c8a384401487bd1626387406f82971c72076c041818900ce0a5407f803700424a6c8ee8df106a20f6c1d489eb033a047c2b98e169be325d47228b131be130660bd8d5a87f725d472283fb1c820a5c71c835d1c3525d660c8e5907f6390414b8e3903b6020c726829501fe00bc3de82f714f638746c28d5b1ca209a42608e4712ea482a70ecc191cb20a5c71c81db010639340338295097a135426b89851c9e3954728878f07de148c697843a9c372c4c6cb8df09c232c4c60c8e5907f6390414b8e391c9a0c0c724835d16ca37c260cca7b1c9a30646caca311c89306614b8e3907f639046ca8c1892eb0d744ba4c199c2239321fdc03518320fec58988011c890fee0c48c191c3600d41fd8df09c37393414b8029005e00d43de84bd099e133472c8e550602096406f832d023e13fc70bc4fb15d9384e1a8920a9c23133c6f8c2971c72020c0ed8ca381fe0a549054c199c9a2d9414b818919460c0453d85fb1c72076c0418e4d00ce0a5407f8037004200a401780350f7a2ef45dd81cd2252306442091951caa146c26b85ad09fe) (q (ReplayFast.packedGroup 6 0x6234cd02110fa178a1cfc39f0d323ada74cca1319f22a9a68ccd191c69076e74c81db03aa07847c44e999d32074c0ee8f489d333cfc79d4e859d0a3d3c0e98f469d0b076c0ea8f948b7316e4120838480e301c401d825304a213fc5794e8189aa340c8cc84ff1a2139d626a8494960b023473a4aef83d20edc4014ab995722bbc2028b049cff28d45308439149d39e62c889fe9713024c5c44e77a19e41cc30a90c883c707640f18f4c818b031403e4e6380da014499e4e598b5e2db272bc1ed07c1395633f834b02263172729c08505ba488a728c657096e03e41034e4f83d6134c8ba80372571081e25b82070965393626a91989c974cc433c8ba89c9313bc2a785109c8f00dc012814c99172e6c764476d8322139c3b692fe91d74c6c64542ff91d60bfc6cd4e45a26e21f2721c4ef0a2139068e591589c7f3d8c7a885cd1ebd0a5e33d82969c7b0c744b9474b8cf60cb476442eb880a1d2a173c2eb05ce409a286c50d14b233e271dca59067d38e62ca85b297f714b45268bfa996319c433486770cfa32c2718c1171b5938a60988141007536a60e98da897771a6c5dd4e2783a648e2125c0f30495222e079888a8fd7113c3f5475d8d0a1d723a2c6b10e89387626292b496371ac458d49e38b96278a015c5cb0055065e0ee81969aeb131c6ba441f8aca107a544c39f1511370e2608dc2946f18ac95e42c1858228da70dc05306a521fe8ea887e9c33038c9814e1786224b72709c54f2651384628e91a09c1f06dc9564e0587364b225d9c54b17651c0e31287029be7020497941e783ce45f26f8c66b0ce618143204dcda2ea043c41b80d3011600dc8a581cf05ea4d0a6e4c06d252d0656078819492df0cac4b74db789de45747c645a58b0216926d5c05d22c136a607292de9b4f0954129835105b6482a1c0c16307021402216c05b07e212b42164da18b02447a17ec2fd1555366e33790ca837f188431e81be84af0bfc12b4d99a32e44e22a6c6970a99365e3129344941f1a44997429b8536283a6cac253196a17142ef4d8b862a2fa257bc20b1e1126ce312831113661c0a34ac6951f5246f4902830110ad288624582bc943f06242c5441f8282107c28a4a178242449214dc29b143d2806315911092ef16ec748429b94420a6c4bb8a2093e7108c4a149778ada1dcc4bb89f293f7183c124904e93e7193c4f3c4d724d925de31086230c4a285c4f989771b1628045108af713ce16dc2af89fb18961ed43ef84e29b174a345104d73824614320d5c67d06520cac0d5924c9adf17446908cf89acb2dec3188b7c9abb0e5c966813f22d10aa62e482a89ab70d84697c41b23c11d0e042874297a715245e94cfb952a40824a0c5c1128133e618e833e8c370894306861b06810a5e1c3838905fe0a5a1d1c3a30d530d2433886a897430f441948ba08307058c8bd81831a9a472266dd1c7257d32fe26084dc992f012c20492ed01312ac61fe812115610de61bc860096cb451c1f149b3847208f431292a284c309845b248b989ae07c40e5808b039e22e47c389bb2312135c18181f1039622e47c3808b1376476c0d289b29173072c0f88c971172476a64bc06f03e2135c45c85ad2482386464b48b980e207c418184d7034a0f6c1cd88b9244a438a651c5ad034a0f6a64bc4d721c529ae2608a6a990b07540fb4c8388364c821b6c4d306d931b60d581b103d6161257ec03500722bf45c7842e98cb048c67c4c6187420d2262dc3a11f2d20be974882f1079306e2648c649833072c02b81c897c3186467d83ac8dff1bfc87183bc97b72e2c1188736978f043c0d64bbd80ae02c25ddc5590a71205626a919a84c309841358814972f2bac3e6c7cd16e92d96130881504d209746e64b478b324132589c6610cd647ea2e9c2250ba60d02552c035004208ea544c56f117d29ee3128dc88b9f101c2e74a79a5ca4afa518c321072e2e822e9cd210ba5262e1cb8985030701740298182930b00ec09792a092eb0c841cb8b5c92e708945ed4917864217047fd8c3a86db0fc45e742ad86da3ad474a82ad1d6123d634e83868b4b07ac2d248eb8cde19f41c348a18d063d822fcc4390bf121be18883de850f3e1c143402980e200a2420c31d044e4d2c1458b5103760cfa40fc4ef26611ef62a78bae8e97048c8e5850c82670c9c0998bc68e6f18a42f146c18dfa04a231dc28b263d15a60968c228a532e5c44b84d1a2062a92220c1f10b5508be117814b06990f3e3158b4686f319ec336838486e312b43df435d81e20d721b6c36d20ca0ac4801436d85660abc7fe429581e6262a0cec2f32316082465a831725ce250c0309031046d05ce02d89a681fb03ac60d4011895a32ca007c19d1ab6003c1b88e41002206746ad918d01f9010e191834c801f06746ad8d6500863914007819d1ab6462c07ecd991c7d010e007819d1ab609c413280431c7e082472040c581920942021c295019206746ad826504a23902007ce4906e23904728819d052a003c07e402984123172007c19d1ab6003c71c83510e95003e48b8e41001e47341b68e5102e6146c0ce8d5b0086179c7268d9718d9003e1b68173033a356c5de8bbb06e23904021869b001e394c294916f0f360a5471e83711c821c6c0708cbe801f05cc14a819d1ab60db41b88e4100861a6c36c8e5101c20314061800f177a) (ReplayFast.packedGroup 6 0x46610481951a06179c1b784ab088601fc008815509820464045808903a23b9c7bc8f5d1eb23d1472f877701ea011c15781bb07fe1e1a0e8c30125ea215a08cc5db0826065418088570412340c2fd836f0956110c03f801102aa014c44d806d0e963d0c0e890d70232006480a41d19e86104c68185fb0bce0c04260806b088630d47bc8f5d1eb22d7c038824b010e1ddc07a82dd1e8a487c91181d11efe12c626b85ac832b0dbc255801100fe014c104806d0caa12c40ca8cb704a6033c9508a891e86056c7bc8f811eb218545be44b186de12ac221807f002205548c683e52232179c104825105b64634260806b02de3d347bc8f69010e21c43bb44ab80fe082402983f107f612c4108825101ba125c1a98495095a12ac16a449787e2125a258c3f100fe0824029819504a603749508497883612521fdc3f100a601b410489a7011e226c18084d510ae33246a68e8108363a7a1aac35509aa4ae21b7c07f23160e6c67f90d707c1055686d8f2f1ee6435c7ef90b701e6075c0fe871d0e4a48ec3d7815501f6067416482ab119e3b3a0aacfdf01e64bd410482510602439426284e0802301fc2378443041200440aa8211231609448c6911906023f7c2f3806706de13041fd8fe70a4210fc90f84b11e3e3c9424b8f2a89634d447ea43fb89821c2c903878f0962148421f436f9e6a43c485f90f50a424d442678dea82ab01fc237844300a6226c104806d06a2055479a90f121b6352c290853725421c2c20985db08361e3c95790e9011e269c3a58e811ce6210c129415586a201fc23784430412014c03683fb100232dc12990ed1a06033c06e92a10826106c7a1849501fe0554872908f20f242dc26280f503c20dba0aac81302aa242c29081e12185204e26080670e16481c3c784b10a424abc83f9091092e42ea258c067212e4214861849781ea36921fdc01108de110c2f383fb0982125c385878f087e14847f34497832a17ec1a8807f08de014c44d820900da1f4c95084970a6e14846a8824b1f71125e608824b1ded0fee0088fde86ab023c26a84930e9601c2125c41301163d0c08e9014817f14846f54011888611bc05f8011029e01fc6dd419580fe3a8a008c0f303aa019c1048211231609448c6911901920b6c18085e7127e06548709085218643e426080851c1a1d2490f82ab055e27e40088ee0832b03cc0ea8067049641e48728085098a125a05fc1d500fe11bc1048f3521e2436c0808521017e08448c582512106425416d8301010a03c462f84cf21e902fe22190db08de43c4290807f1e6a4124385878f255e43a46a5814f00a601b405dc209134e0cb444d92a10302176420d83730cfe13fc3df407f8412014c76483fb029e01fc196810f0176352c0ba812f025a3ba411e90ed0836296c1aa40bb80fe043c07f8037005e31cc1fd81d51d920d4423784430412014c036890b240e1c7c05d8fb325d236a40da8ecf193603dc5de8813083608f205dc0ff03aa0d44485870b0f1e03cc087832d00a6082426080bb0bce10fc2908d511dd102ee65b8fab1b4d01fe1fd8ec906a231cc2378443041201b495d807f0d621abc6a58d35003232a426090ed0bce224a03fc06d04124aec1fd8ec906a231cc237844300a6226c0ca8ea50116033c65785e700fe436c87484c7112501fe05d808900fe022c1fd8ec906a231cc23780f3104223ac15584b08177033c65785e70112022c1fd8ec906a231cc2378443017602fc44990db11ea0aac410489393f21e2c89488930fa63ee24fcc43f0eee148487548f5817612c676790d51f6612840dc84b1013920860678caf01160fec764835118e611bc70d90c713ba04ec4108da311ea3eca410c08901163b848758fb9094206e441048f582124bc2475c1d50982092c90581091f7106567648053151205d40368209257631cc1fd81d5029e019c1a8846f0ce21a741be88f5196e094c68180cf01b20b6c32a8f4300760d4c11e840f055627e409d8a5b11ee0d546f9893f1a223ad4260824b11d60652688d0e520f243549598fb2927f3adc84743fb9d9231cc2218d1102d224fc0eb83c700a6226c104806d186a3df47b98f5d098203cc65a81750bce1a749238aff257607f47bc83fb0e3d24fe029889b041201b40b48c351efa3dcc7b48f5d098243b41be8375127e179c72f8ee9257631747bc808b0eee3d143c587211b513ba6089812f15e608f2688cec918e6110c029889b041201b40788ee902d230d47be8f731ed2130403590ed06fa0dd42f38eeb021e044c7a28af31a22020c0e983531f020aac17187489dd701ac61a80f1257631747bc808b011a1ddc7a28f59243e074c7294ee982d23dcc0ba8f7d18e60b840eb80f11d92014c44d820900da01ac2608ee91dd61a746574eeb83ae0f1c0788c35248e2bfc75281fd00fe35ac38d4ee985f205a47ac808523893b268c5918d02ea0f9275bd0950496425a75ad0bf0496430a639c17518e63ac68c5918d07c931ce2378fe71fbe05a47a6852102ea3f942608053113608240368c73100243b41f24c7386a231cc22185e70d3a10fc3c59129232a05547c980ff01163a9662e8f43068a08f2751ce731d3f082402992a082b314840ac48f5996a05a447a49f98412014c03689f9107e29041de823d006e170c19486291916031274dcfe91fbe17c47e34287850e)))) (q (q (ReplayFast.packedGroup 6 0x14c03e80cb02a233240648caf0bf60824062889b017e08f443b807e817f14fc34e80c300da0c841cb80bb02aa19fc35580be82a308240298011018a01f40648caf018601b40a8412d8c46194a05fd0fb028e2bb42da401390aa004c6ff4011802211c40bb8209017e0044104812d074201fa04dc4bf0942136c531809a832f021404080871d5906562ae851882b343ec28b41559f5e3daa096c011041201fc1a5832103a2094208fc08500d6133c91041138602094207fce290a2902fe876911910024b0205dc6af0cfe13fc05d40bd977613e483140bb89fa00ea03fc053047a17049754071808e06f45424011841201b4008802700e244645448d031002195498d8f4300a6176444d90ed04a6037424b80d900fe11bc05d932316be2a2432a80bf022602f45b640bf873633fa05dc10f05f101c603f8011004e11bc104805300da047c0ca841b1e8601c452d812d01760aa417c40bb825a0722038c20900da004401381951e8603fc029811f02a2093c2ed841308360d542fd83510bce01fc2378443113605640aa81751a0e065c03881db017602fc799415582b208240368011004e0654029811f02a2093c2ed841308360d546a685fb15121a7403f807b08de226c1c3893d235a05547318180817f3cb479884c7017d0566029820900da0044013811f02a206542fd889b02b2065e1258b1b106d056603680530412047c008802702a2093c0ca85db0826106c1aa8d4d1e861a741a885e700fe01ec2378443032e0e1c0c0893d1dd247f43ba8733033a078425084dd0f56487c903877702b230a20f0cc69185634f46d18d28833b2efc5e18bdd1b462f5a0cbc39b023d02fe05f890a80e301fc0388ee4832b01b40298011004e047c0a885fb15121a741a885e700fe01ec23784431136082411e92a1068a0e5c419898b1caa0e1c1f4840f07e20fcc3578837252624f45de8d1702aa1dd40ca8159182a30bc6188c1718522efc319851d0372251a0cac70b240e1e3c38f843d18ce2f5c62481b925d105663e98157189e147c62841558d5e34b46a28c2d1a76148436441518d3a082473985ff047a171c6ae411f823e462c8c6820900a608f41d083e4823f0824128830123163ea432a846f023316dc5b6407f8022009c104805300da435c0b4816f00fe462c1f240bd8336162c2d6407fa542056c7a14071841200440908071017a0464013805300da047c7a08f5b1eca076c7a5807f020606dc078925f058607d47ab871d23ba258208cd0d7055102f60908011004e110c104805300da03ec65a918b05e6067416581950bce4a8473982ab0826106c7a1835502b63dd47b78e5b098e1ddc3c3923b119e3d2a05dc0bd00da014c1048011004e01c408f807b08de110c08080bb23160bcc0ce82cb06a24a84739841306aa076c7f18fdd02b23f8205dc07108de014c0368f8f18d63f8c7ee8fd31d063f340dd852101ce0b840cb8cad1f96131c10880bb1fc102f60368053041200440138071023e01ec2f3846f0886076c08c815519a607840a88359017a07d21acc101088608248c582f3033a0b2c1a892a10556104c7398a8106aa3b340ac8ed283c301c4029807e82ab01ec0ca83e2823f106c207823d130a00ec6fc90fd023d05460ed871f02a2481c1b78784817b02f4078908d0a4237ac824415182021c7c38e920723ba054482483511f6208444b090768233076c85e8f7b1f6a04040db81191dba065484980f103ea1c7c38e920723ba05444b083510422420208cc209023101fe1048f411cb63d2c0e9811880e3110c008807f00e23b94796846f1e6614840aa8c0900a6226c104806d06b208448c58251231a3c7479182db06023ca40428f3703c2133c42a80f11e0d0d6695085d904950556104911921da340c1a88f291e6e07842f484cf1bd6055a03fc20900da0044013805302aa08f47a1811b023a176403f807108de226c1ac436f9eca148485a435998d6060433f8d0706e6462c1f1415580fe0554038846f0412014c03682312542462c128911921fa0c045dd86550cbe307c7a58fe31fba14845a04155a18e01c4237815480ff01c4237807f218e05561d0818080ff01c4008802708de014c036815500fe0f1c17cc89b04124a840c085d90bb6106c3a58f4306e6047433f86af0f7e006203fc15506a201c403f82a905563d948448a8105923b0203fc15506a201c42378443060a01fc1fd82a91eca42d485e90b9020207540ac407f80fe4304154cd0719fd01fe1828011004e11bc104806d05c63a7c7398f43196e43b407f807e82ab462c8c683e280ff3d9484490b5218241c485e81d501e2133c042852118bd01c600880270412014c036816f05510046104805300da01fc00880711efa05bc0aa8fb701160aa608a8f43047a45a41a5825122320746180865e82ab014c7f290d7217e075c79a889b041206dc08c8edf011203dc0aa82910e3607d40789095032b0b240ce4155836e040c0eb8d4b12c2066433190830ae60ea417c8cb704220aa41c04119836e040c072804710620d64122407180fe014c10481950602215c95081950602215c1048d030bf6179c2fe836f0956110c03f801102aa1304029889b00da104c2ed841b02320234947874b1e862d7c038824b0a023b9c7bc8f5d1e8a1ddc07a87872476074472f82c324bd074602381bb18dd) (q (ReplayFast.packedGroup 6 0x2f6e2cc85b28c7f1e3c2d940ff883a159407f415f87360f640af8382849f1a7431f824f0c012f5e0578a5122d5059634f816497ab3a5c0494bc3a4520b52151d10d054503fe92d80270bba19e42e280fe971f19ec5c74bbf8cf62efa44cc683004e21dc44c91e0971f19b45c74bbfa032177a5c9c12f0ee92e3e1c48387051e43b240fc54f103d2d761478b5c970b0e643118b851ca1197e358865e97171ac405c4b858c5e44825b2c039004a08ea5afc021016506860d08fce965b0c841ca92bf25ce0e12582c4f115fb434c087858a95330c5432b4a898d0a1abc278867e9503486c43f4a638d6a195a52fc5ab03d6162a520c63d0c0d261631e8988858b13c416241b1821e06c2458c32907a2400491b487390e20f8a40bc81724fd0de634e82f505ee0de2412c32d24e51f862cb85b2858b1a1435782c510491f7615a8b8111391b460ad803a8a030f6406f44f989ca048c71d850889d313e44584359908621ca15ccaeb147a1b4456c8a7f15be39f4499831f07962b0415c89e90a0213a44cc8359067e1d34922889d05162ba2274c4e90bf70e3c8e744e98fba2b3c35786250d6e199c15c89e9063e0f2c96a874d248a49ac44e8189050a162c70b847b043a17ec57442b98fba2b3c357831f0796337c1cb930113322ba414585bd263e2f843b5862f091613a415c47dd863e1a340c884e724d61da43ee85bd15d11b4656c8aeb15be1b4473e8a408da329fc50a83a113d20e3c51e83cb0da226140c487e08da31abc5a792170cce2d1c36883da94832b0453f8a15074227a41c78acf148227147204a4195d62b7c53f8a15074227a41c78a3d079604840e48189130a2d3c6548a9922fe385a515c4e7104649fa50fc5491c85286e31192bc942b0f9c1f08c2103e216ca502c0ad039527e602c823c8bf70ce43a987f30bf624624f6c3150ca527ae23d8a1e9377365c09a48178322205a4dbc7d90fda444a4d8c4ef1161269e1458a9a930b29fc1ac91ee92a7254c5154359930a27a21a1c34306b1262e33c8608930b089c4cc4961835a2f1c552804282b303e405a401d803a05624afc01d160902ee00e80ba81ff007407f40bd803a02f217cc01d05f1251e00e8daa927f0074714493d803a285248bc01d1915060e00e8182835700740d54901803a245a47ac01d17b523b600e898491d7007457e48c1803a27b2458c01d14bd229600e8b6482e700740b94899803a3172449c01d2575223600e9014910b007469c4877803a2e2a439c01d148121c600e929090d70074966485b803a269a42ac01d19dd212e00e900c908700744af4831803a37e2414c01d18f9208600e8d4c902700744dd4801803a27aa3f7c01d171d1fae00e8f428fcf0074631430b803a0c2a3c7c01d12791e1600e91468eef007488d4775803a442a06fc01d01bd00ee00e803a8e97007487d4733803a43f2385c7e71d211b263f787e68d5716f4629465fa42e00aa319c62b19bd18b650089e28c2f0ba43c945fd943616222fdc62f0c2d171e31588728aef036406383171c09031668480c50fc515761e383ae8a6f109c89985168a3302dc79e80570a2d141e56089b115bd14069548ac089ff148c56144e18c4e12ea207c24d0a0d0ffe2259046869b0fac204425f846218a474941ff83122cb20fcc4e10699034e0a484e1170902e63118cde80df3c5c6be825f1e1d01b60ff80b903f10076207801c805b112c7ee401d803a0ffc1c7850112020ffc1c78cf50a7e13fc28088b100da01bc0be81210aaa230427285090f6a122c3ef851901a600b48e7884b0a6e21ac1c8885b0d0e04ec49383e710522294943830509c6025447682bd043a18845ea453787fe0e3c28091cf109633d429f84ff116201b4037817d0242155446084e50a121ee43ab8d8107a2221429b885b044233e229bc3ff071e14048e7884b19ea14fc27f88b100da01bc0be81210aaa230427285090f6a122c0698687027626a449383e71052087445283050a3f025415e4519911a0ffc1c788990a0315b467a44ff8ac233d2207c40f00390ffe1ff83a700de01b400e856d03090ffe1ff862d0ad600721ffc3ff0c5913f6260843a89c319f428b44ab8c524d1224bc0ad0c560b62207c56b07ff01b423c43fb83b207da1f9c2631b810e5e3128cde87171f643f192450e821d5c42043818cfe0eec987437386e62dc43088ae486e7183c3068ade866f0cdc7178db921b50d7e1d0814317820d7c2b28ceb22d230042a78e3107ce1d940be436fa05209a46fa43678cf619c433b867d0c0a40b432f435f8286300433e851286b3018451342fb85f632c21aaca7b00fd0cde80d87eb1c490c06337856317250be634186b10e323afa154c38b06cd0a3e2e282090bbd03f685890a5099a42947e890ab1ec603f4704424b80a201f20f0c5550b6905fe4db817e83a3074419b41db94b60d7c64d41d1851e06f40db8e60833b39e4502415587b20f820a8c1630301047675d81bd1fa103163a082b480ff4c64575401180a600441048765018a01fc98a903080ff00440298209018a428c03f40bf9ae6048c71d407f80221d941f3806d00a6082444d8011018a01f406180c9195e05442fd87650196332411e807f02aa1a742ed8237017e1e240ba8d0706d605ec62e867f13ae047461183bf0aee48544b34155882e404205fc0110eca) (ReplayFast.packedGroup 6 0x1d40228ea08ec703948e2437985ca0bb46fb40bb874202ec69d837901751b5659f8b270a822ba21ffc3ff1a590c961928e32817702ec36a83a1187230b205dc0bb16f91d7e2b68ad48e6f268c21746d581762df405d856d16d10e261d0903106424b9c0b683888c8b12ec68d43a39a760de61d08ce4866f0e841f34325a15a0dec36a42cb866e3e4205dc737071e02ec1a7813f1a721cdc05d838f04bf26a41a4832507ce1e6c13040bb87461cdc1c782cb04be08b411a884907ce33ac67282f51a0244c418b8345025e030c06380cb01c221dc1bc8cb50c8a02ec0b685b681770e3c68086871aca1d7c48386a101751d7e1c7833506a22e0c41a839318c61d7c3b08e8523e21c7c0fe828111910de639b838f0596097c1f38ceb05ea0c5c1bc918b0ec521261d18b6c86f3097c1bc8317148a39ca165c3a300fe1cdc1c78ce505960f9c65a8d650c8241841348e36906b0e3c19a835117060e4c6b2864118ce1d847428fe91c6e1c7c8d746d584d241722dac2bf0da90b2e39b838f07ce0e8c03f87370b6a462c67582f505960c5c3b1ca450c0d0b2e3528687059516d603f86a5071e1a1c19a835114f20c841bc869d072620d44668763184a1b7c6a28ceb1a9606142da88490c0d352e35283210d0e29e434e903102da0e241a982cb85961ada6a2c1470ae24334719934f21e134ee1a780511a73460c03e4c2d830a395c61f43379a760cda1d1c737071e0e8c353867106920d2c02e90a31cd2446432086ad025e30b41f382f51a7235140c68d43106a0cda6a1cd4311250cde655826b066d35163208ae31c6e09ac6f24d399a7a34e26a1c3f1045a10ba69ec28104d2413c22890569a770a04134836f20c218548294d398c822b8c140826920c10e8e67283a284f709ec13a82691fd534d66e38dcb088a3712696cd2d1bb902ee05d8bc69a5b375c2228dd88fa71f4c3774d018696164c0be444984d20ffe1ff845d08a241121ffc3ff20950cde2248dda831b063419b4caf88ba112c7b743a3874605dc1a74cab9c5637d430a8e369193361c6d888c91b3d1cce33c866f0e65312687290d50c2a41e2231c7290e1a1114387445b88c63124234845b1c013126704845d213d302659d85911699230e6248e0921561144852473799561aa46048aeb19d60e841f385b50d52259c5a08b29118613942a0868b0242340439b85090f6a1ec43ef848b248a32bc6968b748b6b3e1c2da4c09995614fc3548ceb07420f9c575896716822ca446184e5024205dc28487090f6a1ec43ef848b248a1a2c6048caf16ea34b47c385b29a5b0e841f383051142272c69692bf1706087415a8ab49a5b272c1d08a750c762ad43b8884b0c0d32be2028caf18ee0c6410e8c6098132d045758d650c822dec21c90a68d530e841f38d550ada1aa43b28c08995732ac5b64caf8b7a403a655ccab07421ab2655d0a3074239a46554b37966e16445a44cab8c823b6c1d086a7216619c4630834b02ee0f9c705918b04da410a06ec0dd24853156044808f0969312e85390430bda42ca39bcd650e6d30261d08caf19d5230e7cb834f18ce29444614861880a21846254463a156381c231909c91d30f9c1f08c2105ea3022279c6af1141108e43b882111d1007671184b90846189c27984bb00b2007465580af01962f3c89f488d98aa23044464ba98972388c5d48131028221da694c6590a15318e5168c629a2316fc3188e9090d318940468868905311f41b041f989e607e4213882888e7189c2b5841b0976326c2394cff827a467c67f893e9a07108c5e44cff865e0a7467ac3c3123a2f1a615c8ed0eea1722117c231083a08ba5dbc22524f11d762e0875c94d7447c049484ba31a084441f47378c8242ba117cfad10961cdc33d822e93db188c4f6437985e60de2475c03111d51fbe0798bb68e6b03ac53545c991da1fba069c73501a5103e2e4840e91db170c61542fb876a0bea2c9c3771c610cb6476823c8407020410141ab865a06aa1e0c3c70781077e0ef859299df0bcc6ca48eb804623aa442c0f11ad50a560ec8294878b0f144424bb789824b8a47ac321176d212e75c88f4828b212c0a2498b8cde262a669c0ab00be12ea658c05f08612c160e7810f039515462a88cb08343031c0d04113989e044c6a14149863e4d22069c14901a6145c11a8b04999b1d447854cc983e23082613c2c9184d32be0c28caf1b5932c627b8595245532be0c3810d030926ee35889ba995b107461b4c8b834e322c2c4867d2205322e0d3858a978718945e18e1686cf19a41b34c7d862a3642163ce7b21de0b1c7c24c739cde2d12193c67b064a0c9c637c7eb23c131ae2738ccc97af01645eb4c6795de07a4631c8f7069520c672b83e103e214f20a2c349069e05144184c5f83e207b429a4c5d8192031c06583db11491cce762873298a319642ea4c4f8d3646f25e8cbc305a52c16116874a93632c145e848fb8d0a26c20c6c18d11f6385422d8e2098933db4703845721411ef649f87bc951321fc1f145a189de16142c58a890b42200a61ac1890122072a4dec0d907aa26f2618c31d09f102fe18e80be985f0e841ea8812985b05e41f04c2b882a478a600ccb7180130a602c805d039d13ee27d8164983f0f5c1c14c1786f605f248bc629122d305606c8c09818e0c5a600c25305e60b4a5eec55108f1))) (q (ReplayFast.packedGroup 6 0x2db2424ce7d16d920d61fe8c369047048c41192d4906328843a947db844234523aec32318c11cde57880951349094e59d8b4d16e64c445844215842a21dc06782528e172a1c2408a9e8d9f2c245a6848116e51aae4db8d088c8b04ec1d08bc107ce073c02c8c268bef1a44124860d0bee33c22f9c60d0be517d612a9119266917ce2de87db0e1516a62d48a530d1e29ba2d4c6910d262cf200ecd030039167e097857b845a21dc637453d9642101c581450795fa125474b80db11ee161a114c2290a0d06360c68b0e86870d0c5b94533934a2bc404a894489b3175463b85bb16f10e8e2dd85f4805b36d47eb845d00590e265748abb09022b3a1accb4701bd0d3e2a08944868b32f461f434395520a2c4e1432d89ce2c9a172c5bb0be6304c2e842cb9a0a0b4a114c229164610042028b088453100c2028af08407213c1458888831b101c59440bb874202ea0a2c051222902ee1d180bb1066063205dc18d0742051405d8231166902ee05d873f031a24d40a2818d06be04ec61182e4828b0e841f3864d031a0e841018145004a00dc615813b166a309c0e74203831a300c1018345068619c419183a10d4e0b2a101c18d032f0e8459a418d831a4bf405d418d81761cfc1d0818d032e473c358867706920a9c37c84ff0d9e4c1c37881b912ca244c145892a832f065c1d0818d0cee0d2435786750176258411884ff06be28c40b1887f07b2061444f85a91661078e35786b300324c8c32241978742063433b8349069602ec11484ff0af619ac33a819703c6134c1018a88845302ec39f83a1031a19dc1a482290d6223a2114c23112c1065e00c872710fe462c060418d81761cfc0c692bf069e08c4114819701761a7c1908a790d0e0d7c4668c55238e0c84343895506590d3e05d818d257e471c0c680bb14f24afc5b682e911ca2402174c35312e906361d083e70c9a2db41d080bb031a3e5c1a5867d0ce2080c06e83e0840720c43c2418d86be2db40cb864d025e0e8431192bd06220c54101805d14a230ac3118b651bde1cdc327818d096a0ae426a8358840702ec3b8834f069219f433881e307c220c406e85a8832f02ec39f819683c7078c29e4197832e2db20f1c16d0a65065e05d873f074202ec34383370622065c95f903114f20c8434f81e313ae080c34f92bf25a6336c4808388840700c411d894311e9078e34f83210d0e13bc09b9123109208ec06886210eba49b20cbc3a107c20e8419b80bb1346036c6108f97061a20d4191859f07420cdc18889a301b630847cb830d106a1aac99f815909b218f4555819702da1fec56c4197832e0ba410181e3157624cc51e899915ca02541248d6285d3065c17488c28d570e8419b83111346036c6108f97061a20d402e821d06be0c140978d430a560634497899315aa2af45688ab7012a470435549a3866e0c54326835f07420f84421852b05cb0b9415c459f81b6167c5e38fd88ddf074c0ea86cb241a1bba4b0c07f0d49246e17986ea920f16742cd8784919320244de896091331e3c329447788ee35842258e6b001e22640dc8ef089d338b4274803a91333c0c2258f0484b735e412d8d7a823f00dc21740bb81760e8408f8ce5069d02ee09d80ba906b4afc3b883da823f02ec09d811e81770d7c05d47638c22270a395c7bf003247548c992288d530c946e94449923632bc224464d979639c22f4d185196a0f7a17ac2f5062d13fe52883e68893360c6c94437889234d21becae315cd0de61bc85eb0bda429a1bcd0370bd2410a1b7d0b11c6a09a482f4325a06e114481d42e588520632165c18d0571097e02f842e81770e841d183a104be02ec08fc3a11a020f8205dc345025e01741d080bb262a0f8408f8185185a0b2c17286ad0b6e051a172c37f0d5a1cac1928373045a2262165c30d062a16dc1bd86070c7a26243fd888e823f02ec98a83a107c2473c09782e506de047c3268ba52436337a08fc0bb262a047c09783a1239e0f84172836f0d5244c402e83990c9e16cc310873704760dcc0c680391d2e0b2c574436f817604bc1d091cf262a0f8417286070c7a19341b74203840610dc50384bf21e50dbe64e8cde85d30ba469e89a285d33dc421b820285cb0c541a2805d0d0e462c65a835306fa0f6431089431a8639444eb9287230200cc977411f82da02ec1d083e1262a294418a91cf226201742b88e69196a23244478ad5023e1e3c87184d5265612f40cb820303c60ba41358db31b1a37a46b381d505ca1d8a174cdd91b1213fc6f041e384da0a0481b8fbf1ea640fc0f1903a840703f4483826920ae413c82f8fc71eaa078e2918734823f193c49d8737047600e40f1836f040609ac1bc8e071c0636cc7058d8d1bd2380407985ed07d6075408f42039b6237646eb8de51ac636246e78ddd07d613142f482e903aa080a1b7c26d050240dc7df9043206a40ec07584c50bd229b20f1c62305963a5c8f280fd097a0dbc042890704d2417c7e381e31069232605d9315074239a465a830d14a20c541f091cf226204bc02e88c9011607a406f84bd1186063439b8d431276065c3c78d3d120e268e1358dd9089e3772483cde31bea36f46b88d9d1a320b94072835717e5232605d83a11cd2428c1f091cf068a017440480dd21c6063449d873690930174891867f128e170c11d483581d646bc38f924f1c32) (q (ReplayFast.packedGroup 6 0x12da14bc69d030e05f4368837b0d6e3274304415f82ca4bf414b81650716188422983f3096a057c23944b58c4233ba239c5b30c421dda1f9c3f32581114e1c582970c420ffe18a8d76852f059423e838f02ca39f416383ff052e103e0ac83e687ff0e3c0b2838b1cfa2e0c163862708e60ffc229840f19f617240ad88cc88a702bc01080590b91103e0b2838b058e0e3c5c1847307fe1384212879902fa056c2e4929d2346227c29d81bf9aca06fa1ffc627019234dc6b29109037d0fce44c85b2871702f41c782c71432270c1108b8315522dcc1a183e707c20c141e387dc858f35540b2429795d6272c5a08a2312ce2dec5fa8b0f165210e404a8401001e3914761424d95ca2cf45928d47161506fe57589cb16822dec55a8b7d08720b1a0b2cab9049a1a7c0b2838f02c615640c183f30d0606fc14b91768707088427c424f99360e2a126cab902ca428c1f986830c420e0c0df893b0c5e2c0c5b38b6b167216fc2299325169506fe6c581bf1876250c2e08a95049e1fac06f824d02bd0e0e341841b190634bc33c86730cda270423a416582ca428c56c4165a14602f45b08b6d137e284c221838f06c2256c25a83ff16ce0e0c0b282211642103c5d08123154e3a643a987550fe61edc2848b6b0cb218c466743ffa14602f45b08621071e250c61d806110160ffa1c1d0a3169602f45b0836112b626fc509838f070608847098b21081e048c8ac8a591d3112d68518b6d017a2d842368b670c1e2ce434586830c4226fc8888aa716d618c414585bf18ae1b2430c416589ee1a7c31086830d5e059488885a117f6064c14b853710a911b634e8943187646f403092ce881f188429f8163240613ec34c818087ff2d7411b43f3a14602f45b041658d5e05945fb426984d211b2163c28b20f507460e8825d058d0ebe20082210a190d4e3138be484eb0fcc12e82751b61098e12e83fe841f10542128820828b216c25b40bd828a172c05e8031003e428c95f8f01047502f60a28a6d017904be1319098817b05141c780bd0b96051495f8ab906a629e4851812f14f608ec107922516690d4e53d92e6825f2ae40a29031017629e495f83210b960e3c419812f075e1a7453d88c1165a08ec1a984ff049e103c9338c7d13090ebe55c838f239e051441990a3257e172c53c8ab9071e40c427f8b650bd20d7c090821d12b626fc59083af143610c45818095080e175c75087e304c6275a1d7cb2123f2160c5a583af16061b5c5b543af96d6342c58387d907fa453c48484b4817b02ec53c80bd19b5051685185cb028a022c00f802f0112217c29782251662336441681d11cfa05321c5d337030d0516598847d0716428c0a2838f239e288a1c5d0a3028a25e4598822313d2184473e89fd25fa218450141459662428c2e5838f0716473c73e83e71652089423e807f15d605144308b4087172cc4851838f075e0e2c488847d25fa08945f685cb1cfa1b542de894b170a08a42ea88410fc5252e3fb88418c222102488d0a30b9611f403f43af97da0f9c1f08155060a0f1c1d785b3062a204c3c78597073205421c5d2fd08fa08945f68e7d07161b5636a8b3e871734243f1884112220e2c50b8a8a871716f46b7838b122524464a5891112892cfe5598965167e30c45934b5f845210a480b4b31a1462cc45094b478902407a598cbed166121063b787570e8224cc4cc8ae9108229fa598d0a310fe428c5988225137e2dac553827d063a0a2c15a8739248a1fb41d686bd22252cd63068b669663428c5098ab921460e3c8d191cf17da089418289bf154e03145b54b0592ca048c59348b1964a048c4b144f5a20213d21c1c3d107061a744584ab9a1462db2489c9a50246244a4b5c225044625aa13dc56f017509be137827a87e73eec1348dae84f709ec1f98dbe84df09bc12e82751ba10ebe51189cb156a089c18e8a9319f204840e781c90122062415e8b81075d2a4e3a9874d0916491415e8c3524f917f62cb848f0bf9289e8ff8a208717089c1c5491189ca15044884a1790c22a4a503c5cb1572101c50340bd82c62eec05e824d1b350d664618be50cce0d62368c69d104243fc1c3824d0da1214e412803a8ecf036406d864a8e9f0f4442946458e9e1d9c50b413b82761912319c0ad0c5618cc58d84ba827704ec1d08b350152308c5134ae3a36a0f824a3cae3128d2bf63358e6c815304e40544ae7815a072c3158581096d2b8e01c91ea942f49fc50b927c957f07ac2d941519f9e05448b94ab7860a232a556c47d16d927ae4f58a9a95131de48e148c991923182536c47d0175232619188c887170e2c6844a3194f6288a229c59108a52886203850a940f100c55f49d78e820af22fbc5bb0bed25de3068976937b0e445db4301860245b21c0d271070126de0798d8e93470c445e14993979630ba3f0cc710d6d0d6666c87e106b1255631792a6925f440c2d545499e7a4cdc05a8bc90a91240669091e691ef3c4499b8e8a89bf0b8c26f48f58cda209443b4423a4be071a04dc0e901350e16336867b0d060e1414b815b04290a5e33c8673052d0e0e6129237196e0e0a0c2c39b10dd05962778165084e105c211415196be230a0a2c16302a215540a2818487073ffc1c145498b6616dc2a48aec8b431a7c2778bfb052e1682466cb8f0bbd230e5828aac82a315540a8487f94f6) (ReplayFast.packedGroup 6 0xc140ad89c701660b245b88227075720c41a042c993b609d455786cb19c60eac37c415b87c60f840e48175039602b416482cd02b6228427980191fde16ca0adcb712636056c1128c990d6d11de07591b088e71a0c2f186b30cfd114e22180ba8337066c05d4449a49e386221bc9250246292a212c51d084910be1c88a02884b111c708878b0f8a1512211c5810fa107360dd80470206020c03584cf05c6073494d87132476066404c8573093a124a20ac08512f5103e46288b887e71e3c04488b8875f15cc2d1430382d2108a176c91312f1081611c8c99035f00cc98e822512f100ce98e89c2801b009401b803300721ac4357800d03c606bc10284150dea01a420780190e4e486c8c980dd0da632a40438707017635fc3a2917b05560bb4181878f13121cc48fe91f509921d22176c6b30ca108161f98df107e606bc01281e3006e00e410283af2435081601281e307e61bd439e82ed00d206bc35880390e0e103c00c87270da6132c05d86f90e8a1bc48fa82050c2a45ec37782ab0e85103e012803700720eba1f9c1af004a078c01b803920aa00641d7c85b08c506be1c9802503c619ac0d787090d4e02ec11941af804a078c3588039082a1bd40d7840f075d06be01281e300720fcc20a86f50ce619ac96383dd035e1b1c37c870f075618142f683110c6a0a2c4cb44158d661e6c9328250881f19cc33582430c090fce01281e30d490ebe512824914f9078e358878900fa032c8c881e2873f00b41c88a34873b456c93f439386d22baa1c5c4eb0b2227421bac39d17050da61d386ad0ada2b5a154c31b04920aa4785435986b202ec4ef4359871626441ac8369158e08841ba8a7724ee1d343ac83931466428c56643938796283a1bacacb06ea24e4562438b94f62b2a1c3c3cb17c10e16145912724fd0dd6112835906ea29dc1b48ac70b7649dc1bdc7530fbe18342e8437586d22b1c2dd8ac90c62089430685d10d561f6414287e51a2230945194369959a243c5614359805a0e445194353844206ca119c02d147a0e444f4422b846608ac01d42ff80d6021c263922284df09bc4a742c78416180a0ffc28b056a2eac88940d781ae188c53a40d7a28607fc06b8d5b14e907fe0ff862b015a12342d941ff83fe2b9c2d941ff8d5e09d406bca69130e0b1c52580d70d0e274c53385b7044629cc4f18a2f142a0a2c1c781ff1bf90b1e73e8a6681af088c3168a6714ea29cc51789270b6e16cc311828b0d5e14fc52e848d01ae02441fe82bb09661ce423d87ed15350ab62728c0481a710740694297805a299a144c4bf093e203a131c445197d083e0228075269e03ac7e2411f8042047a101c60f0c222dba0dfc74b0a29057e26b8608819f40dc266903e805b057c536802c817b080c47f402d805a02f40678369003e00c467e852682bf428c472802c819f00b404592370112007c0468031071e033c67e8bff046e336468688a91112217c47f882d109e025414582211d11033e0168ab91aaa336473e8186817b00b406880cf019a030c019801f017a14bc4789165073e15bc217889100fa44ec88b815e830f00bc00f814d01a2033c32580890116217c45a8d650c2620b20add31b0d49055e1b982ac815729b45b0402d837e056c0168187015608d42cf8157155a06fe05d802c830f4afc016415b805a0e3c8b44157a59600b2055c02d017611f401680bd25962d82016c26308fa00b414b862904c61a0c992838f07c20f641f3830f06122fb41a880ab036a0d6435b820f0f120b24378892d16ee01b490d86cb0e3e0dec90387d2815700b414b862904c61a0c992838f07c20f645f683e71cfa46e40ad869d0b8202ac90285dd0eca46f47228c16815718a4341932502ae12f41f3830f17da473c05588a100fa16cc42286f10512134c143848d0dde07f438782c10e3601ac30b86f882b718a434183e7061e0f8473e8cef030e06fc5cd88f500fa4ccc164815b176239143c6817d1502231a0adcb1302b50a5e131838f005a473c6aa80bd16e906fe5cd8629037e17942ee90ed04660e1213ac68309110596476856902c9083e31580ad17c906fe31485dd0b8606fa0adc415041e10940ad4263805a0e3c8e78ab8837f18a42ee85e50cda08cc4294187973618a411985e50bbe300402d866d0e9e49d20b2cb9b007608cc2e4415f84c610da055c629004608cc055927482b700ec0ad882521da0e1a0abc3e107ce0f6443841398d5e171a085cae50a822c9205fca9510ed00b61c5868302ca0e3c1a882c7005a06d42db83e707c205545c1853f07ae16cc05f882908fa158444f831707e616b407c86af039e072c1a988b9024204e42bf8241037e2bcc4b78375046e09d4036871f0ec20e4c4e58b2915d62ad41d78b0e817f16542cd88c301f2037a016c16525fa11f40b2838b058e057c1c7846d1cfa0a5c8d180bf113e15dc5c183510b6e16cc29f85ad07e6061c723816d0a0e2bac17f802d08920c5c0ea80e103fa4bc438f810b240e1d840ab839313962ca41c1896687e7211c6c28171183d061e236840f170605f45268aeb08ee259a05fc46d071e2e0c72287c9030e14fc1fe8a2313962ca455a8967044202fa14bc38f02ca0e2c0af8e7d0c4e468c14b85e514a2138214bc46d113e189c2bb85c10d06105421283f3222a0a5a1f9c69d10fa25b44128aff244e))))) (q (q (q (ReplayFast.packedGroup 6 0x3efc07081d523ae3efc0ea851b05920384403800517f9000e7df90330006374c07d83e48007075c0018e9d0592038401f8bfc80070b2407080f701f2374c8158fbf03ae2ff4001810e8333122481b410f80ca075c076c88501d9002600484b4821309bc74e4039821e3c62004d03701ee3a747df81cd207a00e481d80e1049a40d4004849d094240e41f8930b084615cc7ce81b903a625a470781991e3204242274009a07613047df80f71d3a073481e803905921fbc3d587a9243e349c91d835b1e320bc4004843b097b1484227c1691ea50bc607b8e9d1f7e0d6c78c80e1018e026417881b5037215cc224cbc71f3909367df80f71d3a40ec25287ef0f56487c3bf92b116223d4c0b48f18839b40dc2278e9d096a073481a903b094a09320e6c4b51f7e03ec815844f1d3a40ec81b803901c2032c02a846f097a1274250903907e2108c2158f9d0a1e074c78c81cd0892410a25ec4b5089e3a7481b824d9f7e40ec26082c901c2136c3d4923b049912d601c9037089e3efc259ce9d1ba640ec26082c901c20bf438f87ab092e40d426d8da9093a128424dcf9d261a40e2178c0e1018e0d6c04c8d7505e1125e26084a509b5113e07b80f91ba6113c81544898a3614b439a8f5288cb0f1c1f243d99d3a03dc137c0f91021079e26284dc813b4b4481c4039a07e40dc01c8e9d1f7e0204035903b059226dc137903b09860b242328dd301f640ac17082dd2066409c1ec87ab0f52487c693923b013a40e41f784a1255e306c24385231f3a15cc7a983b903cd027681d80e1019211244c18fed04162aac78482ab0772122404e4449893a129473a83f1206909be821826f205603ec2328dd285fb0b24224426f810201ac81d82c905c626dc7df4039a06e40fc01c903f2072021c7df80f9205601ac81d82c904de409c16e89b684df03e407b80c904de0b0c555403981f240ac81d84c3059200e45cf429580121c1201ccfbf01ee374c81d82c901c21eac90f829501f240ac07b8dd32076032c17182dd2086409c17e849500720fa478488050bce1bfa17ec0f920560b7481382e3208603dc05282fd04dd119681d84c3059203844be8464891306e47ce446585923862227c27f20810a5603287ab0f4e493c14a800300e90f661648b9f20750f3e81e838388ca4102178cf19021e40e2164d03b206e113c82042c582e23d4a126c35b02ee3c62087c1b503723e7408786f681db1c6c07681fc830b304460786b682cb125c57b8f6682af19cc603810b0c5223b499985dd0836055c528878917d21ca43528393089e1c3a0abc15700fa1f24064849b05a9055e35786730cd61a940ab8bcf0e1e1ca426a844f0c9e17fc1be873c82af0064540918d1a0e00b4384410b82ca023c1e740d78a7e197a00ecb7b14f62d9c06b896314da28740858b7111062de400e8b251156101423e8ae4803b2de4536810b16e2220c4e3801d14de287418d80d702ae155c5728195167a06145a9824d155e1f5c5cb8d650c821a841629024832b344c5588a1e830b16f434984eb227a2bec3f88b850f99055e0858b7116f216f45368883003a29bc50e831b138e035c4b18b0b012a055c5a9848117be0ff4201848915ca2cf42d4819509d604843d94157938e035c4b18b0b012a042c5b88b790b7a29b4441801d14de287418d8bd309e214643cf873b0d42495415e82c5050a0c142ab815682b717540a4c7b71a51042e5bc810b16a600745378a6d143a035c4b189c707b22abc0c88149199a1da2085ce7d138e38e459e801d14de29b450e831b01ae258c592847d02160e0a06bc0d7030a287206bcb67138e0bc406b874d248a2d9c4e38b790592056c55740d7803a29bc18d80d685e32d9c2db82f1096a2cf42598b2516e22c2c00e8a6f138e14fc8f487b90eae3c2a25ac33505e22dc444189c716ce122425a87530fbe136225ac01d1e1629ba259ce7d16cd12261fe8a1f1bf50bc64e382f116ce2de44e3876902b62abc1ecc6b10a562dea178c01d199a29ba126c9c70516287418d84f10b7a220c3cf87690fe227ac0a4401d97da2abc00e8833143a0e6c01683e7060a2dec18889c706a62de200ecb7b17da2abc4b1801d1616061450e831d07b212243a692450eaa1c5c178819116a606243db8b67237611f473e824c87b32fb44b18185143a00741ec802d024222c41cd8b670a924a0c27a8e6689130f644e38bed155e061450e831d005a27ba1eccb7b06730c448d142f18aba0ce20c2ca6d16cd00760c289c7003a0bc450e8b7907362fb4557802d07be0c141a94185803a06145bd42f1872a0f8400ecb7b003a2de45f68aaf005a188c17889c705160f644f6865307ba33046618a4287b3467487184d5040d0bc61ec88f907ae0f1c4b18bed155e00b46238e171232037c10e878f09aa0bc48f78a1d0d0e0e54944892685e306240c8858916a500765bc8bed155e00b414283ad143a2dec17883c7048222743b4876b12321d443f9862f24fe444c09088b1003a2dc2178cb7b0736188c5f6886f05e22e9a1d6c395257e082c2da86d307c90ce60e08095169e271a06bc22106723c2c01680d682b70c74145934b075a06241e3815a87571c0c61489b28593276c4f18b7082b70f8c1f081c90242072c048838f060a056c18889c704420eaa0adc3e307c207240ba8121039603e40488c19071e) (q (ReplayFast.packedGroup 6 0x1284813902b193e3a72084c17708ea001a04dc001093a12945de8e9c800f001c7df4073894a40ea003c09b000e042400081771ba601cc81a8ca72076044408d89b90b8e2ef208dd03520764d3c37087af01d63a7424b9036800f026c0bb8dd300e640d40da903b000e22dc74e4007822206d40e28f9d03a605dc003410995b2026c0399035022240ea04dc073206a40f408d8dd308c22b6403990350002026c66a903b0496168c2b98dd3269e1b643bc88af2072134c65e85aa813740fc81e8073206a109481b40738002017c81b807302ce40f4084903f0a3a026a084c167021201cc81e8147206e40ec2268359097a22fc1a241678332127408480731f7e05b47a981771ba603ac2b8903720761aa426087350a4640fc0b3825f07e21e5c81c8573151235d20b3c1670ae106660bb8dd3021201cc7df816d1ea615c481b842920761aa439a8523207e059e1b4813d8c4224ec26b8e6924d901ce81b851b00e605dc6e9816d1f7e04f47a940738a3640dc81e81671ba601cc24e903b1f7e130422a87ef0f56487c9278295087501ce81b84550212000494383f1207201cc9578e9d0f162a440e287211f7e06d47ce81d325d240ea0b3c05f000201f209ec7352075026e1ac84550135046e000824a822f05a46e94109a06e04f408d84ef021240f481d844d022e14e434b8ad8827b046c28d8109207a40ec22685030a8605a43e28a831ba5046e084903d2076113408b8ca5194e0d6428e8521207e3d4c0a08131027a07bc491888f0b462fdc27881ab111a2b4c2d584d7208618c456a4117827a110c084903d2076140c000903708e211e42608419152205a474e8f5301d24c143e18dec8213045c24e8108822f40ec28790350222140c0bb8dd3008a4d3c36d877d069a40da088c45d02ee374a087c72103ed042681b850f206a40ec2818001088a0fac09e8177177a374c74e8045269e12948ef86da813701f46e9407388aa2a8c70c4039a06e4abc21f9039102a0de2009c52f128d002607480388007129464b400187b2000481f8fbf03b240ec26182c901c2002426d87ad0e4207dc0098f191f7e000c06381b503721122004d03b094a002481a4013a076000481f8fbf09860b240708047037a004c81a80090073228c04c4009800640ec065849d0942466481c40038002002433e80030b0d001639091ae8007002400281b515de40cc000903f03ca03847df800303f900160028fbe8027129445187fc800b000481f81d901c207dc001c001207e40ec1648ddf0e49000600482c900063efc0768001206a00146e98045103a0f640009035059200146e9820f0db21de40098fbf001240ec06381b900723e7481c811b035a15cc4574005802600047df8009018e03dc74e8005037206f47ce8f19023628b40d68051029a05dc5fb4013800240d4164903b036a004c07d80f720563a7425287fd0dda1ebc70e9043081e0f92009c1b5000240d400480031f7e03b416480079ba6011440e4005800240d400480031f7e03b481d80e101ee3a748ec87fc800300240018fbf01da40ec07080051ba603ec07b805520563a740408001207a40dc03584c1000e01cc0bb8f19038e011c00980970dc611943c9903305c622e482140739f7e00146e9805501ee3a74000903d000e11bc004867b0ce20b248208605126246741bc40078012031c0da81b9037a3e7478c8a2d0a1e30f2000c0051ba603dc74e80fb205600240018fbf01da0b2481d80e1018e01cc0da81b900723e7481c8013100612fc04d83a9077600040038435204d01ce0028dd301ee3a7400480031f7e03b481d92e90e4a1ebc084807307e240dc81c84a10fdd042681d8fbf0012000c07692e90e3a48ec0028dd301ee3a7407d902b01c2091404c810909420fc481c40ed83ae075481985931ea501ce07b8e9d001219c433e80c3194a329c02480471fda3c640888dc8807306f401c40059f7e043c7a981d500e60194004903b01c240dc26084b301f240ac002924f1ca6409c10b80ed010e020c81c8f9d023605ca076c00900e63efc81b84b301f240ac032810f1ea6075481d84c101c200149278e53204e03b417d9032800b01cc00240ed80e63efc81b84b301f240ac81d84c1021e3d4c0ea806501d9043e03980651f7e000c00482c9207603840638593022e059c819832b021e3c640208075206e1b6426084b301f205cc8159039010e2212087c0090006031c08b816706420cac194859320663efc81d816d231e40e404384bf021e06d443e89b115d9043e0eb903b25d2043c38f902b05fa03e474e41098012032406182ab05660abc7f69027041a018440082a08027002433d86710cfa032465282ab055e004a001d03b0a36000c81a81091ba64d3c36c91cd1b8640da084d037000640d407b8e9d009640ec252851b1b861e1c693923b05e1000e81d8003098240da009c381204d00166e982c91c320422001c51b2076000c002903d0a5a3d4c0098dd303323efa009d03700120b2407080cb019203ec8158fbf03aa004c17182dd2086409c10b83b5054229ec32340058006001429f80090ce219f429c8fbf01ee3a7402a851b00120b2481d80c306ee40dc0b48f19037a011c542903907e220048c840058006146c004903b1ba63efc0028f5306ee40dc5418721039a074c7ce83b72321073607081fc800b) (ReplayFast.packedGroup 6 0x1b1408281070f8213b202fc089000a40e4263806b010e00043c982db02ce037c81584d720861054813805f09b9012e00b803900021e6200bd035000a40e481b84c7000e3c6481d80f3093e012c26d8dd30f521eb491d872106b63a740ed81b502e2005a023d037000a40e400380631e3100e681b80052072001c78c8443008e15ac01c80638a3614b495780cf1ea5011e2218005207240dc1f784c700d6001c78c800108de40ec6e9904101e6010403a8027028e1b6438f91cd087a0de43c7903303ae35a4813806312bd00e681a8005207240ec24f80f3206e410401c8f9d03d6098c3d587a9243e349c0f988af06f215cc7fb4039a07603cc0038f19007206dc0e980f3021e1eb201cc0052072127c131400994be168a002c0071e323efc00280091d39001600284af194a329c35b40059f7e011c81a903b01e600e42699037207e027422281d903ee06d452d8dd3000a203201cd03b1f7e011c81a8039000e3c6405780b10a3614b481b8f530982111449480cfa2564a7a058d037015e001c0588dd314b6045c0e440b1a076011c81a934f0dbe1c84260806b015e3efc079808f000e3c64000806301be0b6c05882591f3902c604181d3036e11da057cfbf207603cc81f81d903fa027681b8047206a1c7c927934f1ba6487c81f809b1b85017e24e8c9e808f001c78c804701de3a72023c3f1007212b402d804700be1594218405f800212b46598b9b02e6017c02d8001095a02c42698a8d0f7d017e2568524808f016c00084ad19660fc4653842b095610b201cc1091d3a011c027805f207e40f40038f19000240dc28e803901621274256903b206a370c9a98b108073017c81f903d206e147406780071e3204447ce810302123a740da809d206a00e425681df0ae6410472683790c0e16bc599404780be011c81f405f82da042474e80071e3240f425690350a0a013481d8459093a04447ce810300be3fb4057883d0e021e0c82085cd081902be0038f19036e3efa02fc1091d3a017c0038f1902123a740b684ad206a40ec24e81111f3a040c000812b02a602ba095c0071e3240f4282804d08b2013c02c8dd31fda4d3c36d877d0df61034112812a82db001c78c92e1206a134c0888f9d02123a7481e816d004a013c2498dd30ae611847138fbe82db4b8481a81091d3a00040588153836a3efc0038f19207a04447ce810303a620bc81d411182123a74088903f1f7e1604269919b206a40ec81e8153093a368422c80071e32141402683e9081240dc3bf87ab0fdd054e088903f022f16047f74111a07640f40888fbf03b203cc0fb87250f5e0e0c406411182123a7481d8047207a130c0038f19036a296c24e84ad206a141422c811109b61eac3e18546822340ec0798fbe8213001c78c80ef80123efa074c0071e3200260de8008808f40f40038f191ba6010481d84c310cd005e6428f5280071ff437386fd01d2141441e80170005002681d80e9000e3c6402380ef207a002481a84590a0a1ff400186e7002e1b02004c0ef207a40ec0038f19008e40dc22684c10012128481c83f11f7e13040038f19008e113400484a120721274074888b0f5a1c840fb8da903b23e74211903e81df40dc81d80071e32011c26080ef206a1294222800881df03bc000846f0f3103be81d80e91ba61aa470c86e10f5e4b1481b40398072001c5d7800100b612b41f88431011e2a4465980ef06e218a4546822b10ee177a077c001095a0fc454880070846072201cc0390a9e2f9a01cd03700b612b40008a9119660fc428d80071e32110c237854b1ba640ec8208431008203bc2608b9b00ea05cc36c91cd021200e47a9852d1519042639a8fbe81c703c40fa409d9c223e9441e409b8a3a148c162903c80e72fa43b2917680c7001c78c81ef03d63d4c7df8f9d036e3212025d34f25ae0a22022c0450e09001e02585b7000d017e6528ca71031012e0bb8dd3206e018c81d86a9098203bc02f90350a1e012c24e84db028e1eaa025c05f206a03bc025800115224a1c74e83f11c3240e437084a11abd018e2b5800680bf012c04d934f25ae203a025c1b500963a740e28fbf1f3a074c02f9035207603cc0fb871f249e4d3c0398dd280bf001c031805f1ba5018e0258e9d1f7e07147ce81d3036a40ec07981f70e3e493c0008ca5194e0c9498980631fd9026624e84ad0139012e0da804b206a01cc6e98fbf20761aa40718e1902221b7c81f872107f501ce003805f82ee16da025c04b01ca3efa025c04b207a05dc0da8dd3116e40ea025c0991ea606d481b844700e6012c02f81168133012c0da807301321ba43908c851f7d017e70c80e31301001e02f903d2076001c2218fbf01e604240b490371ea61484260811b83aa120c8e691f10876005c0a9411181e600fc70c86db0dbe48ec390809918ea36a424e849a8213017c23c8006800b076400287ac80bf40dc7df816d1ea607540bb8dd300ca40ec07980070ab2110c26087350a4640fc084805f2082009c0888f9d0106051c38f922302ce40ac08d8da91d39059e000835d05c2410c3c79032823705dc0848001194e046a0a3cdd30002329c9278e191d3a204408dc261059e1f82088d0411ba6019400384430b4a07ac81c8111249e386474e881104c207145284111804e130400087ab05fe0b6c06f84d72086079c20a82e3093a))) (q (ReplayFast.packedGroup 6 0x15bc05d89d51cd22a848518a2904ae041e1c88249000104161d38e692146040c2b780bb13aa28a41c883a715420924000918707c9040e1d39165229a1dcc514867115420d2c12489d507220004079d18704ae0f92077c137029615ec65640ed80e229aa071c02d01c60a6a075c6210d064c92003c6830c424c9400340d192ca11fc4a84007800e16ca066cc0d0bbd00a62588652800f24ec97e80291fde001c576878f003214aa003c0291fde0334946800706c2030c04689a301a1001e0038bdc81a3022400f8031017608dc46a88a911fe217c41687db109d033606880cd0b59038e1c88a72813b18c414d40298b6e16cc68686210d06027449d813d24de0e9426b86a30c9646f49028fc30d2a341c1b580cf152a4c8c014409d905216cc310868301c630ec99286b715fa19d4339867702ae11cc1b6809c81d310dc4e940e38b66343431080e3096e12342698bdb0131038e3108a510cad033e0ab88a081631c2c55940598e8e0c1a02bc3d507c5010e02b80590085024e341894080eb082c15140718c4601d403886af19be024c2488da1112902be0d78c7e814b210c1de409b835e402a038c623096e01c403a809b25f2081a04ec623096e4314103409b834a2252047c669078501d63118075011e1abc2c086b70d0e024a047c62300ea123c0468c41011e166404cc7851195023e03880750c46124462082a30432008c3ca848f24da379c220893c80eb188c8888623096e199c44b858b00e20ee4311820701f20f8a038c62300ea01c46458311011e0b6416980a512be194a047c0710c461abc35b852b146e01d404782c3096d023e188866910d2188c16a83bd014a2262038c0750c461abc2c0848f011e1adc334831122060efc1e187e7014a01c2047c0750922123c2c0808f0c4600d40108331078a440c1e187e70616029416c86af0a5628dc8bf407580ea1abc31191050b0901d651b809280e3188c16a82d9135e0a744494067805a274c0168a6d14cd001616a81cb053a0012032c1f11945018e33c85d90a2d017e9a38ff480b71904859404b963e2c8402590a31491012e0258b1910f22af4308804f13ee4d0458e404b9642012c4fb804f90f202ea025cb2100822c848518a49072218843fc9347008b0e9c0004041a146188434a403985160c7c1c3402fa52a001e1e680070ab2046200bc3e705ea0f82003c007186e45dc210846f2406005c0ae8876802f001c61b842108de45dc90186211876320c1e6808b011a00bc044802705ae08540b4884f060605bc83681d11059001e0088c4f0072190c01c80170c42001c0088c4f00a61a0c43b89170af647842378041008a1d9c1f091b70d6d011e509839114cd0116310816f13ce14d2020c39b030500e649d80178022313c02983cd0ab2010420e8017008a08c4146872d00724c9c0b18d9a807339c48cf867d0ce214e40b48cd7030d005e02085db0826107420d80070022313c1e6868304561dd402384430ab201ec65980530022005c0a68b1b0d6d005e6b2801d0a36005c77a92e11cb1005e01c8b0f002e128476885ed1d51011e0088c4f0c8101160188237179625d473840418ab211c2003c683000e176c02040399d3600e48728f3900e23b8a00ac01500010106237815d258619ac35b4039a0ae43d42f890da802f41642f690dc802b4adc625400782ba00d42ac800700a6002c90192ea801700dc017803510d5001e2ac803502ba480c1d092ea800300047df400587721b4a000c0171ea6000481d9037000a1aa4226800a800b001481c83ef249e487c81d80f3000e3c6427e8015162a374a000c001207603cc0ec8dd4802f000481d80f303b2475c0038f190202000440d9036802b026c000400b82e240f2000c0052072000425f903a8003002c82180392066005c81f800700020114023801505ce01044af404780d640da020c1ef0301005601c903303ae001481c80872389002e00580e91d39002e00b800b079e40ea005c00b206a00e481982ef206e01ac81d81d7000a40e4043800101e63e2c8d887af036a0264548400b807240cc17781d7002e40f40029039010e001c78c85050082374c00a806700163d4c0258e9d008e013c24f903a809f001481c83ed000e3c6402684090ef61e043bc8485090e04a42b981b5036e3ffc7ce404b894622ea00ac0052072021c00b903d007240cc0eb82ef0082374c0038f19002a011c74e80e509464d5494d404788861e2200ac017207a00e48198015008b03cc81d4015800a40e404381d705de01046e983ed000e3c64282804d24464a6c54b86fd0efe48cc38d8409093a128c74e804f14b6497c0da82ab01c620f48158015193e0a4c813404180ca118407591bf008900e600b903d2076000481f80e91d3a02243c79043079e40dc002903907de4104622921f0f56222a00bd03f0072005c07486a90f123a7200bc0071e3240fc0258dd3008203ac03a86e10f5e1b6414891f1249e005c0029039206e131c0358087207603a474e805b008e3d4c08081d512161e4c02f81eb03e23e7481983c90cc5011e81f801701d23a7402d8089207600e40238359206e001481c84c707de001c78c804b1ba6010407580750db2473421e868f0dc21ebc927806b0a7e021c0008ca5194e07bc02f81d301da075c7ce9033022a310c3c7837f20860fd42f7803b0402) (q (ReplayFast.packedGroup 6 0x16dc01ec0e1007a29ec02d8233035e03f450c8611020215842aa80fb13f903f6070803d14f6016c0d78233005a0e44534861101fa016c080c02d008d016e028802d071e1cfc02d403d871e043c39f856d1cd21e5c59b802d071e03cc01e40fd8ac2155452580fb90c2034a070c02d01c2156c2aa804681c303ec070802d052e001c53a40fb81c200b402380e1000e4c5a070c051005a0e3c02dc56d1cd21e5c02d803d18e606740838591149d00f6070826b04ba00f481140e1a0be09dc140827d1fe637843b2902e80b70e3c734802d01e50146028839100b6064c03bc99f0ada0452005c0210015016e02d85b700ed016e05d887900b501de05d8879169501ae0b08ae280b715ac5a54051805a2974016838f183a295201ec38f06de417c3b2812e80370fe43044003a14a000c85584c11fa203ec07080c90f1201dc01e90ad089a006c0b48f630a42046a00dcfd11d763c9c00d811d119e1ba4390806c807b000c03b8fd101f603243c4817102ee3d8c0ea81b10037421c75d82ab05663a9c805820b046e3e5c6484003a14a1e2403e8051000604747934003a15600143cc909f07d601ac03e80511e4e1b94805803d0f123aec25287fd088a1b9c001877f215a102c0b88e3f043e040400d401594f61a9c734866d002a0f9c187805b10f21b9499982030725016e1f38e692146461c00a8a7b183a000413686411c1617ac0b640158d4e19c434b90a3133e39a400a8c4302e20f9c1f0918703da2b8c7ec8260802b21e405d89ab183a1a9c338866f0d2e428c4cf8e6914f60aac7b183e71fa20f840ea81b102fa03f400a81d900b604e4294837d1c8a116a0d8c78902ee3aec64682471e4d00561f38e692146461c53d801481fb332407e40158c8200520c9c02d14ba0e445044167805a27d41c88a46821f043c51140d3885e059a05ec22f01a6064c6628bcb0972213c41688d5115202f43054193828610740fc822d046a15940df416583962afc4614133858e321a093c60d23ed03b61e88b2c810f0c443d181651231010e02180b6810b27d448f809512f1020e33586731be218046b2873c8103064c0764041844218e2002c04122aa01040ef808111fa2a743fb87f50ede020c4268005010e221c45986b12689020e54e87f70e822faa040c04103be23f454e87f70e822fac4268625120500160028083010202141d4887b07620ecc42e83c7063e1a1c4369325072a26a481881b107be294415f8e64810f00144158083010e020438b87cf16aa15f442e92bd11a5001647e813310ba076c093804103ba23bc54e87f70ede21ec44389030c4a0c4400280a10b660fcc32941dd83ba0102099c1db024e010404380810d0e0d7c31988b3114e23f40f2879d0952101c2d988ef03e2228409991751089076e02088fd109a076c536885c83cb020c043914f0fda15f454e88d3120623bc310932483b701040ef8081010a2162093c04107c60c14093884d11fa076c0efc8ef03bb001c48141db810202141118a9d17560ada093cb4f120501064718041009e049c9184041933e237c13d8087010a045408188dd10f61dac3f9861f153a236c02088d683b3168c63990b083af4afc53c82e883a30f5c2804147a5460b6206ac8511c26035497d814703c216742cd8872828f03542a5899f169e2db206fc03b10024cea06ad15d0a9624dc7098c5f01be035406e814681ab152c06f890d0286107406a8869133e241206ac1310a96104420e84ef083e035449b8e13127e200414e88fb03a205a48b841d1a406095c10d40df921a152c0e88c5f0822107427780d5126e1a140988143002619c429781d700f605a429a8e972366384c1ed80df14ae33fa0ebc54b08f10746486854b1329051e8c88c2115221f9c16840d58a9624dc70984ef0d621acc357851310a21efc00c80dd232645740a38bbd18be03520a3c6af0f7e0064358814718be30820e6cd390e11071e2a68b6c838b188c5b641bb841227e20dcc843077d06b64808adc8357173c32c8a2083331a44154415b844a101c19e87530eaa1f7c0ad4057982a015a0c3c5410c6d060e3a6914f04a506063c783e282e7001c5be406f80de096c13882651e19054e124815282db3b6c5b14167805a294a0b1c31b24390576018801f046d055e2dd89bd044a0dea0a9c5f50001052611283410ba605243aa40ed81da2f52052d19f0149053619a823280170e84005414b87362e820a3c6af0e5504f60ba8ce4826f08d42bd40c381863172095c393000e0e7a094c00715b1046656f8ad10ada4d3208bcadb14cd04565088a7b008b2844022802d139e0e3c50989711cd2283439f887913fe278421c85f7141618849a389fa808b0114506811514160104509411594260114506877312e2088c2b7873f0ace27844ff804b0c222182073c4030c223a5479e9016808b179c50980e71416188485189cf268e092402240e79426039c85189ce81cf0a6c4b8860d19e2304c688404d844e16f418e828b24ee37f418987530e9a013424587f3248a2d4415a86190c3a227407381bb09460bbc26581dd245d044618e822724ee1d4c3a687f3248a33dc35e8bd8821f00b41c88a7482072a9c081899e8213100c3088225243226f2082c62f0731040e39f8a8f0ace012c272856f0176275429f90a31452040c1c8812124c5040e1d38103020a) (ReplayFast.packedGroup 6 0x298a023c055008e019c13f8060808f007c02a8ca1008e33ca033cb91008e2ed2030c2651971015602a8bb500ce015446c804508ea01841388c9880cf015400f8cf280ab007c34186b50d0e019c674808f00c206ec67084bb00aa2f32047c01f00ce2e6413c8c7a80c3018444d406784fe2eb434186b50d0e09cc5c6889b0376018425d8b7f1746015625280ae808f007c13682671731007e02a8047003e0114341868100fe0c443b1405580ce007c6998bb50f121d9402a4067803e01140338d2b08d234ca033c01f008a114422b8d48808f1a0c34382ab0472011c155801f008a019c5f1878911b1019e00f80450d061a0434381af178a323c3c480a2808f0aac0238067003e1a0c33286610d020dcc3ca860480ab011434186850d6a35245da84451a4610a408f88eb00aa0512023c01f008e023c02287c901ba114466882b1191d03765ca82b11719011e02380910d6a12ec00f86830d021a14114408f99120ac46654047990e0ac4663401f808e19a48cf8e710736007c046803101122e74334919f1ce200b404740d78c1a0072023c0d708fa011c06e86870d061a0418881af04721a1435a811500962d845b5812311562fbc1fe853d12da12ea06ec68112b5011e34386830d020c440d7847d060a04d408c8135011e0f840238813005a0372023c08f0d021a1c0aa804682331a04343838f0235035e23e9356815f1a04587408f8d061a043438239015d019e34186810d0e0812022c06722aa019c8f98ad300ce01140128392808b02ec033899f011e035c2b6804481af0464047803d12d6049c0ab87e30eae49dc033899f0ada040c1ba8a34811f0e4c04783110266480406b413380ce1d7c4cf40d782320c4404780670c1a17cc01e899f01ae045451a8e3d06ea040a047c6b300ce023c0a640d78ada019a047c13301ae023c0338a3b02ae47cc570413381ae02ec14d4129807a401c3a692450c75035e09486b300ce04cc0ad816d01ae45041c9416d8c460e4a06bc997011e28e405d89e504420c6c01e8067133e1acc06b806702320c4c503855f15a5056e35980670c1a053606b8118826747cc03341298176019c1c9802502321acc8a0896b04720e9c075c03d2015035e4f88392811f428c033c39300ce2fb40ad81290232089451e831b01ae189434680670d62023c56793451582139c57485bd0d9a1f641aa8d0881af04a408c8999147a1a340478acf017627a418d822715d216f406b8abb07120e2c1ac80eb1582065456c40eb8b7a139c36140d7825204644cc8ae90b7a02ec4f48227147a0c6c3468067011e2b3c3eb89e3158224cc27381230f65019e06b806706722662033ca7f017627a4033812902e2046206bc1290571023e0ad8a7b133205340758119044e05b456c81a500e2035c114842902fa04cc047417d938a197a06bc0710d0a035c4a9416d94f626640758119066a019c0be414d825224cc0a6802d14f6266408c816d02fb29fc0b8c11115d105b65f6814d94f6266408c8227147a0ae418d868d00e22aec0a692790ea61d3424587590a3e0c141f183c706c6099c4b98ae882b702ec4f4409b8472026a09cc11524ee040a012c9ab14f621e405d83a70d4e19b431085dd0cd60334012911d08550096012917b24b623b4391412f8492274a095cba90ae1047659991550039046e08a8b6b137e06cc081404d8b8a46a2002c005009903f600284de81c32c344d0828b150d034e2d9878f0259034627485c1047503062038225017300f40ad865b0cba17548cb8a20816308845974067805a27a409582b8807b034c01e838f10f23074070403d807a014401e810e80a32ab405d403d807a02ec43c805080b72f3c50d849480a300b405c8e7100ce00f4536813b071e3254188830d062a03f41f08cc901ba319c4c480c10c4601448f28d1b07ee161a028c03d00ce04ec64a831506220e3c536802d061a03f405c83e11992037473889890182188c05a8c67078e2b8c1af80bb0b1201448fc855918bd0146028805b071e3974299811b01621db4068411b9eee0d5c82840c181761a1c35b8afd0cea19dc35780c11a820d248fc8b65179e34fa07ec85704a2084c63040b9807a1ac4033838f0ee2316c1cb80b906be2d9465880bb01fa11c207dc0fb07bd03f60bb847481cf155c509403d80b6034c033838f01fa39a450c8a7b047206bc4bc811b046600f414d86111a121f64922863b13b201c40b38b5f1cfa26ec04280e6823711f41c780fd1cd2040207ec05b01a6019c016838f01fa3bb450c801d14f618341248239035e03cc7fa40fd805a0e3c079805b01a6019c1c78a7b047203f411981af003a49ec94040fd983a0452033c0670176034c003811480cf001c069887914260e3c310802d0016193409b8e9280b7034c03388790176016a07dc7710b6a20fa02dc05b01a600b44e6887913a5016e07d915508a600b402d89d281f7034c22180e181760452069c05b066a034c43c803c81a7267c1c8802d0e7e21e44d5856d009629941c8802d146a293c357899f0a7e0e3c7348a611cfe034c88e8a3e81a7183c34584011a8e1eec3da86bb0f221fa413485f880b70cd40878391005a016c2fd898680b700b419a8047072200b453a8221066a001c534805b149611f4119861110c24bf4069405b86be00b473e8046807b00f44cf802d008e)))) (q (q (ReplayFast.packedGroup 6 0xb41cd81cc805304941d587890e19002e01e8b6102de2d84038800b1552021c53483cb007600a40618039063a139c0559153031207241a180a081572d8403880c30b1e078460440718076002c554895d028e2c8c091807100720644273803d02b61afc40b407196c201c471c8b3a80e300f44ae803b028e2c8c0918b6100162aa494580598eaa1edc23e8187008900ee0558a1880670d4401e81530039002e01980590d6223c40a58a6900e20c8c49a800b18b60e846308cf5027e00f4425820b000200ec124813280e301644788a1916c205f40f08b7502e2241c1f1405982fa01c44ae8059026901c60a38071143200cc60486b11646048c5ba8bed007a047c53481831a3d051e73e8b6080e300cc0be8323126a2322019cb611cfa05f45ba803d00e22c8c061895d1c7211f459d8045017608a4019854118ca2862061cb61028e1abc02c8aa901862dd20a3c02916c10286090839c80b324d450c8029010e270c5348f0b0eaa1edc0b68b74805305f4554808714d200a450c831b007a011c15581b516ea04943128b4f0622051c1e382990d9e1a343228ce718d21d6c078836506c6075416f805903f5021e043802d1386028403080af15fa2aa45b9834302a20e5450c803304720d4c63c8305234e0f8a0a8c677005a16e466140c3823e030a050c6b316ea047c0618bed1551021e19c8b74805300a40a38b74805300a405d858f225e3022023c633008d00a65ba81250c4a2d3c18891d5010e029c05086cf053234fc39381f100524bdc03e40c381862dcc4e1828b0752036406380db03420a947e786cf1a3607a40f5906f0d7e41f2061c3a902a20c548d180c282a30ea447881510b66165c3c288a507e61952099c133003905f608c8b7482e30f4453489c316c23c2c3aa87b702d905be73e8b2282db1ac408f8b091cfa11f459180451a8e4bf459d40fb874203ea0adc12311e5051e312814682ab18ac057414d94e60f2c55940d1844e0d02008c01101a1004e0088012828f004499241458022246a099c01112fd04b60088874824f004432f41258022485a08fc011124d0466008898e8223004437540f780222062057c0110d6d02b6008867e80cf019c2b1899e80cf155c0e284190aca144433a934480c300448884053a3160a3c1088251046e03245e84047802218ac02a8c2323f602b45028cd322be08f493a4039807a00e4029804714a900e601c83a700a600e40238e6901e600041248b4480a7455401c4047a14600e605781930072011c5a680af044a282201cc0af141200e457c8047169a01842018b5900a62a7c18e831316ad014e00886b1242e014a030c0611695014e5a589b500a62a7c0578a09008e2d3403380af0325014e5ac801100a6011c0be8b4c81bb100c04740af815e24d402940af815e065c02940af80a620cc0238b4d00722be40578b17080e087454f8a5d0d1a0c7c5a580dd0fb202ec5ab85bd0d9a4bdc3ea40dd808e2d3463b8b56815f39f45a54047808e2d6201ccb59015e037454f80f714ba2d640298b570b7a021c4da81050071021e008808681ef00445ac862300a61adc07b89b5015a0c448ea92c081ef00445ac8b570c461adc01680dd153e2344145800514120eb41ca8cc2800b16f41138005036649641c240dd8022014c31689db169901e6202804480a7014c03c405580222802029c05301ba045406e89ab10f2011402a899f0a7e0dd4016894d00962d24081802505d62d0a06ecd5500a901e603c8b5906720152057c047169901e65ac89b500a6282402a802d17da2a7c5a58007169a019e0888b5680c311f4022405580aa2d64033806100aa01e45a68b4b00aa254458b812314ba0c6c05780dd136a089c19f87530fbe34245ab40dd80aa25440918a5d00a61894188819325aa1d4c3aa87df0f6e06ac57c812d12aa2d5a057c47d01471844022407b880e3144510407980ce018402a8b4d14f6015452e8053136a089c03c819324f21d4c3ef807b011f155c022407b8c22342c5ab407980aa2d2a033c05516b20154023406180a6282402ac99f0ada26ac39f8879008a014c08a894d14aa012c595831b0246061c3dc8757007a0cea029c0bb10f22d2c0298305066d014e0298a7b16b1014e4a88053169a02ec4da822316b22d5c2de805515f2188c5c58a9f242207fa02ac09518a6101c2ab8b1680a7014c0278b5880a70094023c0071695007e3108c8313ba106c5eb84ba8023004429f85b700a6007c35a865326ad0046029801f0d6a194c03086811a9e1a0c98d8053003e33b46a780470cca1984300801104e6324a029c06700a6011c02a86b502ea05ec0b781851a9e30cc4328d5280cf011c35a807b0d06007c00886650cc21a0432b86052635014e02380550d6a01ec34186870472014c538801f028e05bc07b852f002201e433086690f1e0e34033407b80aa011c0bd807b0242015402385b7024a05bc440407b80aa011c00f86b502ea2fbc5fc8273030901e6023801f0d6a01ec03c878905b101ee9ad804680f3011c3c4804700aa05d40b7817b008a1a0434281cf00f6023c0518c59178a324c0de834f00f1028e34186810d0e06ba047c01f17de2fe4159800e80f7011433086810d0a1a1c33389a505da302c2a085391359019e023807b003e25240c0406180aa05ec0234055803e0f9a023c047003e) (q (ReplayFast.packedGroup 6 0x14c479e801d007605bc04480d5011a247c089892481ab27d40898a46811b120404a8ed51ada064c76540898a9a2e1c4df40279c92105c2a684ef0f7a216c04688a9105a059c2408027109e18a41654027804e022404a8ed8817b1534424406b82d6384c0354035806a0cbc89a820b123a4c22026c0d502e205ec05e8bb311c20134656417b8a962ebc0bd84ef0a96345c0b484788313088c4df417b86be00f42a6801d1c26035400581af01ce05ec0abc15714cd05ee2a68a1f000a0ff4490802a82e3071c2a585b6829b00f41a04137a13a381c0cb90a0825b101c00540e189020382093c00d026903e65e5885e801b003443f40e9826602ba059c47d003a061405486291aca19046ac80ae815302cc98d80a902aa35943208d5881672c3c00580a9003a02cc1af803d000a186c51840b380164c6c054803d000a02cc5188d650c820e8485940b381822ca2054cd65007a02a498d800b003a02cc2dd89cb14ea3bbc67840b399d60e548598839033502a6002800b003a16ec98d803d139602a451140b1811e259a056ca7b14e902a61138d3101a1027e5298af5135a038c0d6408f93960254587400588fa001200bcc6b0055001673e9155002e023c09180051651023e05d9155000a288a00bc01722aa00144b34065827e0782002d155000e002c05185b70aaa14fc05d800722aa29ec11c80171cfa0bb40d7800b000a00f408f842904524014032839b01d101960d685d713fa36645014005800a019400b88370cd6048441d898d12cd001623e80bb000e019400b88370cd639f4090883b14f6002c4c6800505d901963358065000e11f405d8789107629ec11c81af0de5001601586b30d6224ac413891f007a0012032c47d0f12005c41b86cb0cd61bc40db883b12cd005e2d98121039e005c07c83e3019603242db81c90aaa468c03240178242027c2db81c9039e39f404791550ad6062400687890152005c1ee85552346003466c80bb0b1e02b40a9829f1446272c53a8579199a1f2a056c02b0176210c51189cb01622ad2054d2711c9e0a1c37c87270c2a00aa047c5b707c205ec8aa8e7d013e04840e481cf0b6e00341f1831703d6227c6e682f705e60f8423e855507422454059871502e2023c0a680a90c0e1a82054c00d062e0bdc17980a9015a1824199801d1aca083447585e1030a06bc81240a9801a0c5c17b8cd9033a049c0548275025a23040d78d652049049e0ce800d062e0bdc1608cb30056312465581971ced02ce0f58171026d027e09081cf0b6605b41f383e319b216dc059809f0f1e455a059c121039e00340e485b302da0f8c0d0811f0166032c0d1853f03d6001c09381370016154c0b841a38242073c00681c90b6605b41f383e30342047c059839b232106860f580070d6645d49388e4f154a1d14462865282db07240f58cd90f0a135c8bc81c90b6e14fc0f58cd90f0a054c18a8007001a073c08f80b3004205b4093856d0015005e1f380af01f20b3400b419d830a01fc2e0801c8333002c1128a31035d03764fa80070016037436e4045888a01120cbc44b00890656228804483271154022419188ba01120c3c4610089061630780448307117c022418188ce01120bec46b008905ce21c804482e315cc2d6416f8ae612620b6c57322e500e62c3803882cf162c01c41658b1a00e20adc1a70071054e2cb803882a3166401c414d8b0200e20a3c57f007104fe2ca8038827306a401c4137834a00e2099c6af007103ee016813881eb03d407d4125807a38f2058c03d0161020653d8080822700f40cc410b807a0a0a084c03d13dd03f601e9006817b0c0405e40fb898a03f2009d17f002503de05d846c81df27d40b38d1e81cb02ec1918c6118fa03ec4258a411085038e201804481a71fec02240c39966073a048c227124203441fe8753135e122c0488ab7057902fe909922d0baa1ee432d923c815718f432a40a78c7a193a050c01d177238f404e40998b1e2e248fc408f834600e2015c02b14f62df2015cb6b1cfa00ac55989c9014e0a6c050800b044e023c5b580bf007202ac93b87550f6e1d4c3ef88ff164e2c145be807b161a2f6c2fe8098817f029c14d89c90142002c113802b156602ac93b874d229e023c5b58965032247bc35f85791cfa0cb2055c0a701c5023e5b580ab16fa029c14d89c90142002c113802b156623fc01e927723de1d4c54981890fbe0c140e48121017e023c58640bf87c6451406940ab96fa029c14d89c90142002c113802b15660f1c0a6802d24ee1d4c3ef848b04722dac1f18305057a02440e78121011e0f840ba8b0d0de6047a047c0c109c6023c593402b8056029e05d847d16d502860b98b6a80572dac0b98b7d00562594005829b13922dac358811f161a025405080450aae2c9c58280c081430424201861114e6495c873402b80162dac4e2802a812f278c4ed800a810f13c401c4037806e04dc5b24071883a478402e80ef017d01b60898209189d01262a88038807f161401c403b9a3a00e2014c401008900368aa8e7d08fa00340238229001a11f473e8047085202ec8aa82ab036a00a403f8fdb1a4a01b4057871d247600ec0e78ec701ca025c024803f202e04f470f403b9a4a1e2407b82cd1c3e405c138908a801b11f40228e7d0c52228408584f300c2059405387890076003421584628077) (ReplayFast.packedGroup 6 0x2c06080910b7a2bd4020831d06362a1c5c18a46802f00040068007033200f40028a7b001627f44d280d10ea6122c015809112422bc480484a51aae0f9a000c00d0742000405d8a7b257e19341a4832700160c6400b8b0106ce0074019860d1496294c4c382230559000600683a114da02ec53d80190c9a00dc000822d046a21aa000c00d074229b41f08a7b137e0064758803d0002045c00b80191d6202ec520844114f6193401b813b1326319c153802b00b600841458102804300f47d3906b20ce15d439981648033087405d8a7b005a40c453c88e5006e26fc4198b9309fe256c00592e707c237bc63e800107a2319c0e88069154e2904015801d051618348348eab1f4e1aac0628095031603d200bc0bb005e02ec2ac801718be0f8200bca7b03ae0044571400d96da0034594800514da288c00b80cf0c4e272c0308ab504ea16cc8a1910700562bf433b81330516043c0108a2b073a2d041fe83c70b3611cc00c917b0e210086002805924fd005e0068a6d14462ca400580170042259c0148ab500aa129c01588ab08fa01e2014cb410016288c08784e5000a49fc3aa87b708fa01e428540218016288c0028047012e00f44e584a7156a00ac14581b31a1e0e7200bc00b14da288c0028b2900422ad42d9803d027e28ac97b8078801b2db4536800d16da00145948a23002e02cc314810f01d2139c9028fc3043a0ff47594017802e196c32c89cb14462db40028b29161e04243aa87b70a1611f401440179396288c1108a23002e0c7418d8ab517da29d200bcb0f1652288c5b68005067e1d348a78041168200440328ab509ce218c35c80168083139434586cc801b2db40028b29161e002c0c6800d00a2288c25380b8801b2db4054800b000a2c3c59480c1144602ec0208a210f6a1ec43f9914f001a00ac2de84810f4a31aa006c00b000a02a405d804114421ec4482804916821a2c0158a270b7a087436692bf001a29d418f8ab4808313942738049168100e608281fe806b010407e403198da059a013c137004e38040ca909a804f01140c88e02803729ec0598b6c801b00340ad80c701b606e433e887f02a200e2006c00d06120f4c1f1400d90fe009c8d1887f0eba006c013802b0d6222840aa8a7b07c600c40068167007e0ee47c38e7d08fa01fc11484291ced0036006847b006a0f0c09c88ad0b6500d635888a1192a00ac005800514620a1454d87f1015a1d4468f403190fe006c01383e314f600c4522863e806329ec35888a1015216cc0a383c30422262a013c87102a616ca00dca7b0d622284054867d0ce219ec194801b10e205140a9803f1fe2182200dc3290ce219f453d86b1114202a40aa800d02220f8c577802702ce3fc400d402782ce3a5c01c4021802200ac35888a1001600140aa8119002607842c7813f031a48b43d88021161d00460cf80108043453c63540118042004431180608023008401380070016052c0088335002600140328035148e2bc4077831b09ce1a343a680310d9900d600280070016004c01a80c1134900d6002800b0026089c01a831b1496101c05f40358016089c00280130a3600d419f894514961cdc3a9874d0eaa1a3424587590e2e495428f81c303820c140e980f10782063c64a85b106c900d6203833f24261d543db807a804f009c00986b10022008419a8b210a56002c0d7899d029a1d4c3aa87df0f6e01ec58140278d62047c010401f86360cd44ad804b02021a342738d1f1976208c3a9874d0e5e1b34013801f001600c62de802a804f0ff403c89bf0306061c00582210216250c08b4021829629d45b6868d00262ca403284e700220c6c4b38bf5066a00ac0878d1f10461d341fe86cd0b7e16f400e800b00da3132008c027064603e4018869b002224e401086231196029c54c875d0b6a0292010c0ed00860392008c031004e0c8c07c86b116da019402b875d101200d40088021261100c601386b100622db44b380a9007a001413a808f0086003c6b286410eba0d1c75e4031804e004c49c8a6d001600ac00e8bed0d121ac459089bf12b606243068cf10fb21f8c3f28741023e2c0c04a840708660aec30a81170745009e358801312f2247c4fe8a231426001408f806513ea037491687b50f4200c492540138a9a009c005804d014615340398a7b16da01cc02e8027009a15342778d13017629ec054869b027a25840094073804e01741af823880bb02f42a6835f004e002c73e805d0a9a0d7c0138a7b1cfa153c005804d1c2603ac1c7806b00e6188c5d781750de602ba039c54d160501ae53380e3022a06b44df405d94262db4113803b94f626fa018c4810055009e2a78baf004e15340988e49082e00c401d8905045500ee277854d009a009c02e915d103e392401885db0286384c91f8bbf00761b940f180c90196024c324801d1aca06140588ee28077009c72485db028613bc2a6804d22ba207c0188bbf250a48fc2a78083012600740c280b11ae23b840c08ede8063013472480270bb201cc2a780d2804f02f4013854f0c4213bc57e8538804f45740a08ba9021a153401580310b8a21dc0458026806301ac724841702c205040a1854f021a1534277803101160be42988db701023962018c54d0056384c0358e49082e05040b481430a9e2ea4358810d029e0134277802700620cbc38c80df0126))) (q (ReplayFast.packedGroup 5 0xebc0194003803600140088001004600bc003815d00e200f4001850f02f205dc0134003802200140118001000e05740178071007a00a406981750005001e0028023000e00040098cad003a04ac725401d804600140008cad06c2004c0178007003a4cdc59c8173002226fc509822100423a3a019c02100563abc0708ed6805f001401180010c4200bc20e842707fe01f4011800500521a94295402f800230dc03191e080530074000862101fe0612011c8490001005e043803e800b00140548b6c800b002c06b803d002e00440008a7b035e007400585bb0ba21f8c3ab802301ce053400281568047007400585bb035e17443f187570fb21f9411c80230c4600ac014809d12ee274a014c00100261a2404f863102e60b92011c01d0002004c02f901d025e05cc93c8a52803f00042b28067005a29ec1cd8557049e00847454017805a00440008a7b003a002c015839b002e155c06b801f17da028200fc00b0b76004453d81af0ba21f8c3ab86ab00330a1461280fa802f0dcc04d401186be0002006c0d922cd000600880190002005c1cd800d14f626fc0158127001f299c09481028003006400b8001001a29ec0078121073633ec00889bf1642007c99b8b0300420884060800b23da30ec12a81171d0d004600080191425003e000801911ce003c008801f801a007c099811e803f00340008019142629ec00f8a6680230e6c00b400f802200a4000800d14f6006400b838f14260084011800f24be056491f83e3078e0f445808a6702c6090c037401180020064473800d14f60044011c019001a29ec4df8b21160600840078f3d02b202dc05a923f0046032415088bd106a04b2014c0190002239a010c9bf12b602545814019801a001c0008a7b002e08e40d78005004200640068007000229ec11c81af000a00a40e7925f1af23c54002827f1e1e05b42d94029a312005a00cc47d001a001c0008a7b002e08e40d78005003200868c48bf1023d00660068007000229ec00b8239035e002c002838f045210a4789933702ea05e47468dc5202614cc042817d0291005e00b821d0002003453d8239000e24e41f38305007a046a00bc001002e284c00b800d14f6006411089be803300f40068c81023e005c01e8001001a29ec00c89bf16422c0c4ad87c7012a23da00cc03d19020034295800d002e2c0c590803d14f6002c060840702420f9c80283150185005e97e802b002e00040068007033200f40028c810032280c2728a7b12f2002c51389f50c4601844ec85a700723fe4182824107c90066006800714f6002c00280c10056006408f899a803300040068007033200f400283410e9a) (q (ReplayFast.packedGroup 4 0xe000803d22aa21e40068011002a000c007818516b5000e0009155000605fa008c001007a21e400480a3044a003e0008003002a08e4805400d9cd20002003c001000e00f400a40078002001c005d0a30001001e0039155026a23a2003c0012146452453d80251cd2095c001823904c20004003899f0f1205dc0e740098002000c03b400790f20002002c9ab0001000e0278001800239f45b680030022000400289f300ce1f5c015800b0146284c0928102800b000453d80030022004c00281af0472001c00786b1005602645818019002e00341d780870012007401e801a803b19c433d811102bd005e5a38016803724bc31e8a4101561e541de83dd0ffd006611f836709a1003e00380110076284c007802a800f00440028a7b047206bc00c801f000d00660158127002200ec00c800f142500665818a7b002200140d7800b0056049c01d8a13005a040c07e831d05161d4c18980350fe6128c4d34007800a002c0518011000a29ec00c8127000e06bc015800b1a121f8c3ab80fa80332c0c002800b002229ec05181af000e00ec07185d70fc6284c01087570032439a003c01114f60014005803d014601ac5814005800618840008a7b18764a9400980f700ea00441b089431e7a17040668053152a46f432780610cde18f4292803112ae) (ReplayFast.packedGroup 2 0x20e9c00080050016000c012915514c90016000800f000e00f400291550e7e0034004899f0a7e041c08e804b19ba347a007c00b001a03ca003c00f000600040129155000d003e0008003004a00148aa800902462c7a003c00712b1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41621 : (runProg 6 (evenMask 217) (s41621,get4 s41621 0) p41621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h63 h64 h76 h80 h84 h94 h96 h99 h104 h110 h116 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u60 := (R u64 (R u63 (R u62 Z3265 62) 63) 64)
  have u56 := (R u64 (R u63 (R u62 Z3266 62) 63) 64)
  have u48 := (R u64 (R u63 (R u62 Z3267 62) 63) 64)
  have good : Claims4 f s41621 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,Z7516,(R u1 Z3 1)⟩,⟨Z811,(R Z5386 u117 117),Z811,Z811⟩,⟨Z1723,Z6140,Z1723,Z1723⟩,⟨(R Z2661 u116 116),Z6840,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4408 u117 117),(R Z7678 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z990 20),Z5533,(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1879,Z6364,Z1879,Z1879⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6939 u80 80) u99 99),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4722 u56 56) u60 60),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),(R (R Z5735 u48 48) u56 56),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2131,Z6556,Z2131,Z2131⟩,⟨Z3420,(R Z7073 u80 80),Z3420,Z3420⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z5216,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1387,Z5956,Z1387,Z1387⟩,⟨Z2336,(R Z6743 u104 104),Z2336,Z2336⟩,⟨Z3637,(R Z7292 u116 116),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z4080,(R (R Z7559 u104 104) u116 116),(R u65 Z21 65)⟩,⟨(R u20 Z875 20),(R (R Z5413 u60 60) u117 117),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1754,Z6192,Z1754,Z1754⟩,⟨(R u126 Z2809 126),(R (R Z6864 u99 99) u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z287,(R Z4539 u117 117),(R (R Z7749 u99 99) u104 104),Z287⟩,⟨Z1070,(R Z5567 u48 48),Z1070,Z1070⟩,⟨Z1928,Z6406,Z1928,Z1928⟩,⟨(R Z3069 u127 127),Z6963,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z440,Z4955,Z440,Z440⟩,⟨(R u121 Z1265 121),(R (R Z5772 u48 48) u60 60),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2198,Z6620,Z2198,Z2198⟩,⟨Z3472,Z7120,Z3472,Z3472⟩⟩,⟨⟨Z629,(R Z5266 u60 60),Z629,Z629⟩,⟨(R u96 (R u76 Z1432 76) 96),Z5996,(R u96 (R u76 Z1432 76) 96),(R u96 (R u76 Z1432 76) 96)⟩,⟨Z2440,Z6766,Z2440,Z2440⟩,⟨Z3675,Z7326,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4224,(R Z7595 u116 116),(R u1 Z37 1)⟩,⟨(R Z916 u84 84),Z5458,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1791,Z6252,Z1791,Z1791⟩,⟨(R (R Z2872 u117 117) u127 127),Z6888,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4614 u60 60),(R Z7790 u104 104),(R u7 Z317 7)⟩,⟨Z1105,(R Z5670 u60 60),Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z6454,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u63 Z3231 63),(R Z7004 u104 104),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u76 Z481 76),(R Z5010 u60 60),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5814 u56 56) u60 60),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2244,(R Z6668 u116 116),Z2244,Z2244⟩,⟨Z3534,(R Z7183 u104 104),Z3534,Z3534⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5298,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1497 u94 94),Z6040,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u121 Z2535 121),Z6795,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3722,(R (R Z7416 u80 80) u99 99),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4334,(R Z7632 u116 116),(R u65 Z71 65)⟩,⟨(R u20 Z974 20),(R Z5489 u48 48),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1833,(R Z6308 u80 80),Z1833,Z1833⟩,⟨(R u121 Z2949 121),Z6918,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z334,(R (R Z4666 u48 48) u60 60),(R (R Z7828 u99 99) u116 116),Z334⟩,⟨(R u7 Z1137 7),(R Z5698 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6502,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3359,(R Z7032 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u76 Z526 76),(R Z5048 u56 56),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1361,(R (R Z5841 u48 48) u60 60),Z1361,Z1361⟩,⟨(R u76 Z2281 76),(R Z6716 u80 80),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3583,Z7254,Z3583,Z3583⟩⟩,⟨⟨(R u7 Z722 7),(R Z5356 u48 48),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),Z6092,(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨(R Z2610 u116 116),Z6815,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3782,(R (R Z7474 u80 80) u104 104),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3841,(R Z7526 u104 104),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R Z5395 u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1734,(R Z6152 u104 104),Z1734,Z1734⟩,⟨(R Z2665 u99 99),(R Z6846 u116 116),(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4416 u60 60),(R Z7700 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1027,(R Z5547 u117 117),Z1027,Z1027⟩,⟨Z1895,(R Z6374 u99 99),Z1895,Z1895⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6947,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u1 Z398 1),Z4925,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1210 96),(R Z5741 u60 60),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6572,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3427,(R Z7078 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z599,Z5227,Z599,Z599⟩,⟨Z1391,Z5968,Z1391,Z1391⟩,⟨(R Z2345 u110 110),Z6751,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3645,(R Z7298 u80 80),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4114 u60 60),(R Z7576 u116 116),(R u65 Z25 65)⟩,⟨Z895,(R Z5424 u48 48),Z895,Z895⟩,⟨Z1759,(R Z6208 u99 99),Z1759,Z1759⟩,⟨(R u126 Z2816 126),Z6871,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z291,(R Z4548 u60 60),(R Z7757 u116 116),Z291⟩,⟨(R Z1075 u117 117),(R Z5575 u60 60),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6416,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z3120 u128 128),Z6970,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4975 u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1274 121),(R (R Z5786 u56 56) u60 60),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2219,(R Z6632 u99 99),Z2219,Z2219⟩,⟨Z3503,(R Z7140 u104 104),Z3503,Z3503⟩⟩,⟨⟨Z644,(R Z5278 u48 48),Z644,Z644⟩,⟨Z1447,(R Z6004 u99 99),Z1447,Z1447⟩,⟨(R Z2451 u127 127),(R Z6772 u99 99),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3690,Z7335,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4243 u56 56),(R Z7612 u99 99),(R u1 Z41 1)⟩,⟨(R u20 Z926 20),(R Z5466 u48 48),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1821,(R Z6268 u99 99),Z1821,Z1821⟩,⟨(R Z2876 u127 127),Z6892,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u71 Z321 71),Z4632,(R Z7806 u116 116),(R u71 Z321 71)⟩,⟨Z1114,(R Z5676 u117 117),Z1114,Z1114⟩,⟨(R u7 Z1992 7),Z6464,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3319,Z7015,Z3319,Z3319⟩⟩,⟨⟨Z485,(R Z5022 u48 48),Z485,Z485⟩,⟨(R Z1336 u94 94),(R (R Z5820 u48 48) u56 56),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2269,(R (R Z6682 u104 104) u116 116),Z2269,Z2269⟩,⟨Z3550,(R Z7193 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z701 u80 80) u94 94) u110 110),(R (R Z5308 u60 60) u117 117),(R (R (R Z701 u80 80) u94 94) u110 110),(R (R (R Z701 u80 80) u94 94) u110 110)⟩,⟨Z1564,Z6052,Z1564,Z1564⟩,⟨(R u121 Z2548 121),Z6800,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3733,(R Z7424 u80 80),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4356 u117 117),(R Z7647 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z978 20),(R Z5497 u60 60),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1837,(R Z6328 u80 80),Z1837,Z1837⟩,⟨(R u121 Z2953 121),Z6923,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4679 u117 117),(R (R Z7835 u104 104) u116 116),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R (R Z5703 u60 60) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2093 57),(R Z6514 u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3376,Z7054,Z3376,Z3376⟩⟩,⟨⟨(R u76 Z574 76),Z5194,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1367,(R (R (R Z5847 u48 48) u56 56) u117 117),Z1367,Z1367⟩,⟨Z2285,Z6722,Z2285,Z2285⟩,⟨Z3593,(R Z7263 u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z745 71),(R Z5361 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1659,Z6104,Z1659,Z1659⟩,⟨Z2619,Z6819,Z2619,Z2619⟩,⟨Z3789,(R (R Z7488 u80 80) u116 116),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,Z7540,(R u1 Z13 1)⟩,⟨(R u65 Z849 65),(R (R Z5400 u48 48) u56 56),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1740,(R Z6164 u116 116),Z1740,Z1740⟩,⟨(R u20 Z2682 20),Z6853,(R u20 Z2682 20),(R u20 Z2682 20)⟩⟩,⟨⟨Z247,Z4492,(R Z7721 u116 116),Z247⟩,⟨Z1044,(R Z5555 u117 117),Z1044,Z1044⟩,⟨Z1902,(R Z6384 u104 104),Z1902,Z1902⟩,⟨(R u57 Z3033 57),Z6953,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4932,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1223 96),(R Z5754 u48 48),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2183 u110 110),Z6588,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3445,Z7085,Z3445,Z3445⟩⟩,⟨⟨Z609,Z5249,Z609,Z609⟩,⟨(R u20 Z1396 20),Z5978,(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R u63 Z2413 63),Z6756,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3656,(R Z7303 u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4190,(R Z7586 u116 116),(R u65 Z29 65)⟩,⟨Z908,Z5443,Z908,Z908⟩,⟨Z1763,Z6224,Z1763,Z1763⟩,⟨(R u63 Z2836 63),Z6878,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z295,(R Z4582 u60 60),(R Z7766 u116 116),Z295⟩,⟨Z1082,(R (R Z5581 u56 56) u117 117),Z1082,Z1082⟩,⟨Z1969,Z6428,Z1969,Z1969⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6980 u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z470 76),Z4997,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1280 121),(R Z5796 u48 48),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2234,(R Z6644 u99 99),Z2234,Z2234⟩,⟨Z3517,(R Z7158 u104 104),Z3517,Z3517⟩⟩,⟨⟨Z650,Z5287,Z650,Z650⟩,⟨(R (R Z1471 u30 30) u61 61),Z6016,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),(R Z6780 u80 80),(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3707,(R (R Z7378 u99 99) u104 104),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4271,Z7620,(R u65 Z63 65)⟩,⟨(R Z964 u84 84),(R Z5477 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1825,Z6284,Z1825,Z1825⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z6896 u104 104),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4641 u60 60),(R (R Z7818 u99 99) u104 104),(R u71 Z326 71)⟩,⟨(R Z1123 u94 94),(R Z5687 u48 48),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1997 7),(R Z6474 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3324,(R Z7021 u99 99),Z3324,Z3324⟩⟩,⟨⟨(R Z514 u12 12),(R Z5034 u60 60),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1341,(R Z5829 u56 56),Z1341,Z1341⟩,⟨Z2273,(R Z6696 u116 116),Z2273,Z2273⟩,⟨Z3566,Z7205,Z3566,Z3566⟩⟩,⟨⟨Z705,(R Z5323 u117 117),Z705,Z705⟩,⟨(R u96 Z1580 96),Z6064,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R (R Z2582 u54 54) u58 58),Z6807,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3752,(R (R Z7451 u80 80) u116 116),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4376,(R Z7655 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z982 20),(R (R Z5503 u56 56) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R Z6342 u80 80) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R u121 Z2957 121),(R Z6927 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4688 u60 60),(R (R Z7844 u104 104) u116 116),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R Z5715 u60 60),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),Z6524,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3384,Z7060,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z581 76),(R Z5201 u48 48),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1375,(R Z5855 u60 60),Z1375,Z1375⟩,⟨Z2289,(R Z6729 u116 116),Z2289,Z2289⟩,⟨Z3609,(R Z7275 u99 99),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z751 71),Z5368,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1692 65),Z6116,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z6823,Z2632,Z2632⟩,⟨Z3805,Z7495,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3886,Z7545,(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z5406 u60 60),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1749,Z6178,Z1749,Z1749⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6858 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z269,(R Z4506 u60 60),(R Z7730 u116 116),Z269⟩,⟨Z1050,Z5561,Z1050,Z1050⟩,⟨(R Z1922 u117 117),(R Z6394 u116 116),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z3048 121),Z6959,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4945 u48 48),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,(R Z5768 u48 48),Z1235,Z1235⟩,⟨(R Z2188 u110 110),(R Z6602 u99 99),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3458,Z7097,Z3458,Z3458⟩⟩,⟨⟨Z621,(R Z5256 u60 60),Z621,Z621⟩,⟨Z1424,Z5986,Z1424,Z1424⟩,⟨Z2431,Z6760,Z2431,Z2431⟩,⟨Z3666,Z7308,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4197,Z7591,(R u65 Z33 65)⟩,⟨(R Z912 u84 84),Z5449,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1773,(R Z6236 u80 80),Z1773,Z1773⟩,⟨(R u63 Z2842 63),Z6884,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4594 u48 48),(R Z7782 u104 104),(R u7 Z304 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5658,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1975 u110 110),(R Z6442 u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u64 (R u63 Z3217 63) 64),Z6998,(R u64 (R u63 Z3217 63) 64),(R u64 (R u63 Z3217 63) 64)⟩⟩,⟨⟨(R u76 Z477 76),(R Z5005 u48 48),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R (R Z5800 u48 48) u60 60),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R Z2239 u99 99),(R Z6654 u104 104),(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3527,(R Z7172 u116 116),Z3527,Z3527⟩⟩,⟨⟨Z654,(R Z5293 u48 48),Z654,Z654⟩,⟨Z1487,Z6028,Z1487,Z1487⟩,⟨Z2507,(R (R Z6788 u80 80) u104 104),Z2507,Z2507⟩,⟨Z3715,(R Z7393 u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4303 u56 56),(R Z7626 u104 104),(R u65 Z67 65)⟩,⟨Z969,(R Z5484 u117 117),Z969,Z969⟩,⟨Z1829,(R Z6294 u80 80),Z1829,Z1829⟩,⟨(R u57 Z2945 57),Z6900,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4654 u48 48),(R (R Z7823 u99 99) u104 104),(R u71 Z330 71)⟩,⟨(R Z1128 u94 94),(R (R Z5691 u48 48) u60 60),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6488 u116 116),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z3351,(R Z7025 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z519,(R (R Z5039 u48 48) u56 56),Z519,Z519⟩,⟨Z1352,(R (R Z5835 u56 56) u60 60),Z1352,Z1352⟩,⟨(R u76 Z2277 76),(R Z6712 u116 116),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3572,(R Z7236 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z714 7),(R Z5338 u60 60),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u96 Z1585 96),Z6080,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2596,(R Z6811 u99 99),Z2596,Z2596⟩,⟨Z3775,(R (R Z7463 u80 80) u104 104),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4397,(R (R Z7671 u99 99) u116 116),(R u76 Z182 76)⟩,⟨(R u20 Z986 20),Z5524,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z6356,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R u121 Z2961 121),(R Z6933 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4704 u60 60),(R Z7851 u116 116),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R Z5730 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2123 121),Z6536,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3390,Z7067,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z588 76),(R Z5206 u60 60),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1381,(R (R Z5864 u60 60) u117 117),Z1381,Z1381⟩,⟨(R (R Z2318 u46 46) u61 61),Z6734,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3620,(R Z7281 u116 116),Z3620,Z3620⟩⟩,⟨⟨(R (R (R Z781 u12 12) u32 32) u48 48),Z5376,(R (R (R Z781 u12 12) u32 32) u48 48),(R (R (R Z781 u12 12) u32 32) u48 48)⟩,⟨(R u65 Z1704 65),Z6126,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2638,Z6829,Z2638,Z2638⟩,⟨Z3823,Z7502,Z3823,Z3823⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,(R Z7520 u116 116),(R u1 Z4 1)⟩,⟨(R u1 Z817 1),(R Z5388 u60 60),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1724,(R Z6144 u99 99),Z1724,Z1724⟩,⟨(R (R Z2662 u99 99) u116 116),(R Z6841 u99 99),(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4411 u56 56),(R (R Z7680 u104 104) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z994 20),Z5537,(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1885,Z6366,Z1885,Z1885⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6941 u80 80) u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4723 u56 56) u60 60),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),(R (R Z5736 u48 48) u60 60),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z6560,Z2136,Z2136⟩,⟨Z3422,(R Z7074 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z596 76),Z5217,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1388,Z5958,Z1388,Z1388⟩,⟨Z2339,(R Z6746 u116 116),Z2339,Z2339⟩,⟨Z3641,(R Z7293 u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z4092,(R Z7564 u116 116),(R u65 Z22 65)⟩,⟨(R u20 Z877 20),(R (R Z5415 u56 56) u60 60),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1755,Z6196,Z1755,Z1755⟩,⟨(R u126 Z2812 126),(R Z6865 u99 99),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z288,(R Z4543 u56 56),(R Z7751 u99 99),Z288⟩,⟨(R Z1072 u117 117),(R (R Z5568 u48 48) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1931,Z6408,Z1931,Z1931⟩,⟨Z3107,(R Z6964 u99 99),Z3107,Z3107⟩⟩,⟨⟨Z459,(R Z4962 u117 117),Z459,Z459⟩,⟨(R u121 Z1268 121),(R Z5777 u60 60),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,(R Z6622 u116 116),Z2207,Z2207⟩,⟨Z3473,(R Z7123 u104 104),Z3473,Z3473⟩⟩,⟨⟨Z632,(R Z5270 u48 48),Z632,Z632⟩,⟨(R u96 Z1433 96),Z5998,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R Z2448 u127 127),Z6767,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3677,(R Z7327 u104 104),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4227 u48 48),Z7596,(R u1 Z38 1)⟩,⟨Z917,Z5459,Z917,Z917⟩,⟨Z1818,Z6256,Z1818,Z1818⟩,⟨(R (R Z2873 u117 117) u127 127),Z6889,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4616 u60 60),(R Z7792 u116 116),(R u71 Z318 71)⟩,⟨Z1108,(R Z5673 u48 48),Z1108,Z1108⟩,⟨(R u7 Z1986 7),Z6456,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u63 (R Z3237 u61 61) 63),(R Z7009 u99 99),(R u63 (R Z3237 u61 61) 63),(R u63 (R Z3237 u61 61) 63)⟩⟩,⟨⟨(R u76 Z482 76),(R Z5014 u48 48),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1316,(R Z5817 u48 48),Z1316,Z1316⟩,⟨(R (R Z2264 u12 12) u48 48),Z6672,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3545,Z7185,Z3545,Z3545⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5301 u60 60),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1498 u94 94),(R Z6044 u80 80),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u121 Z2541 121),Z6796,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3727,(R Z7417 u80 80),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z88,(R Z4342 u48 48),Z7637,Z88⟩,⟨(R u20 Z975 20),(R (R Z5490 u48 48) u117 117),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1834,(R Z6312 u80 80),Z1834,Z1834⟩,⟨(R u121 Z2950 121),Z6919,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4667 u48 48) u60 60),(R (R Z7830 u99 99) u116 116),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R Z5699 u56 56),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z6504,Z2083,Z2083⟩,⟨Z3372,(R Z7036 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z529 76),(R Z5049 u60 60),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1363,(R (R Z5843 u48 48) u117 117),Z1363,Z1363⟩,⟨Z2282,Z6718,Z2282,Z2282⟩,⟨Z3585,(R Z7255 u116 116),Z3585,Z3585⟩⟩,⟨⟨(R u7 Z723 7),Z5357,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R Z6094 u116 116),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2611,(R Z6816 u116 116),Z2611,Z2611⟩,⟨Z3783,(R (R Z7479 u80 80) u104 104),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3854,(R Z7529 u116 116),(R u1 Z9 1)⟩,⟨(R u65 Z843 65),(R Z5397 u48 48),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1735,Z6154,Z1735,Z1735⟩,⟨Z2669,Z6847,Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4472,(R Z7710 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1032,(R Z5549 u60 60),Z1032,Z1032⟩,⟨Z1897,(R Z6376 u99 99),Z1897,Z1897⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6949,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u1 Z401 1),Z4929,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1212,(R Z5745 u60 60),Z1212,Z1212⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6576 u99 99),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3430,(R Z7081 u80 80),Z3430,Z3430⟩⟩,⟨⟨Z602,(R Z5231 u117 117),Z602,Z602⟩,⟨Z1392,(R Z5972 u80 80),Z1392,Z1392⟩,⟨(R Z2346 u110 110),Z6752,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3647,(R Z7299 u80 80),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4115 u60 60),Z7578,(R u65 Z26 65)⟩,⟨Z897,Z5426,Z897,Z897⟩,⟨Z1760,Z6212,Z1760,Z1760⟩,⟨(R u126 Z2818 126),(R Z6872 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z292,(R Z4563 u48 48),(R (R Z7761 u104 104) u116 116),Z292⟩,⟨Z1076,(R Z5577 u117 117),Z1076,Z1076⟩,⟨Z1956,Z6418,Z1956,Z1956⟩,⟨(R Z3121 u116 116),Z6972,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4977 u60 60),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1276 121),(R Z5789 u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2221,(R (R Z6634 u99 99) u104 104),Z2221,Z2221⟩,⟨Z3505,(R Z7143 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z646,Z5279,Z646,Z646⟩,⟨Z1461,Z6008,Z1461,Z1461⟩,⟨(R Z2452 u127 127),Z6773,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3691,(R Z7341 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4246 u60 60),(R (R Z7613 u99 99) u104 104),(R u1 Z42 1)⟩,⟨Z943,(R Z5471 u60 60),Z943,Z943⟩,⟨Z1822,Z6272,Z1822,Z1822⟩,⟨(R (R Z2877 u117 117) u127 127),Z6893,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4635 u117 117),(R (R Z7810 u104 104) u116 116),(R u71 Z322 71)⟩,⟨Z1115,(R Z5677 u56 56),Z1115,Z1115⟩,⟨(R u7 Z1993 7),(R Z6466 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3320,(R Z7016 u99 99),Z3320,Z3320⟩⟩,⟨⟨Z486,(R Z5027 u60 60),Z486,Z486⟩,⟨(R Z1337 u94 94),(R (R Z5821 u48 48) u60 60),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2270,(R (R Z6684 u104 104) u116 116),Z2270,Z2270⟩,⟨Z3551,(R (R Z7197 u80 80) u104 104),Z3551,Z3551⟩⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z5310 u56 56) u60 60),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,⟨(R u63 Z1566 63),Z6056,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2560,(R Z6801 u104 104),Z2560,Z2560⟩,⟨Z3737,(R (R Z7429 u80 80) u104 104),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4362 u60 60),Z7649,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z979 20),(R Z5499 u117 117),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z1838,(R (R Z6332 u80 80) u104 104),Z1838,Z1838⟩,⟨(R u121 Z2954 121),Z6924,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4683 u56 56),(R Z7838 u116 116),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R (R Z5705 u56 56) u60 60),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2095 57),(R Z6516 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3378,Z7055,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z575 76),Z5196,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1369,(R (R (R Z5848 u48 48) u60 60) u117 117),Z1369,Z1369⟩,⟨(R u76 Z2286 76),(R Z6724 u99 99),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3594,(R Z7265 u99 99),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z746 71),Z5363,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1663 1),Z6108,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2620,Z6820,Z2620,Z2620⟩,⟨Z3797,Z7490,Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3875,Z7542,(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R (R Z5401 u48 48) u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1741,Z6168,Z1741,Z1741⟩,⟨(R (R Z2687 u56 56) u60 60),Z6855,(R (R Z2687 u56 56) u60 60),(R (R Z2687 u56 56) u60 60)⟩⟩,⟨⟨Z262,Z4496,(R Z7723 u104 104),Z262⟩,⟨Z1046,(R Z5557 u60 60),Z1046,Z1046⟩,⟨Z1919,Z6386,Z1919,Z1919⟩,⟨(R u57 Z3034 57),Z6956,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4935 u60 60),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1224,(R Z5759 u60 60),Z1224,Z1224⟩,⟨(R Z2185 u110 110),Z6592,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3446,Z7087,Z3446,Z3446⟩⟩,⟨⟨Z615,(R Z5251 u48 48),Z615,Z615⟩,⟨(R (R (R Z1417 u12 12) u32 32) u60 60),Z5980,(R (R (R Z1417 u12 12) u32 32) u60 60),(R (R (R Z1417 u12 12) u32 32) u60 60)⟩,⟨(R Z2423 u48 48),(R Z6757 u99 99),(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3661,(R (R Z7305 u80 80) u116 116),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4191,Z7588,(R u65 Z30 65)⟩,⟨Z909,Z5445,Z909,Z909⟩,⟨Z1764,(R Z6226 u116 116),Z1764,Z1764⟩,⟨Z2837,(R Z6879 u116 116),Z2837,Z2837⟩⟩,⟨⟨Z296,(R Z4583 u60 60),(R Z7768 u116 116),Z296⟩,⟨Z1088,(R (R Z5582 u60 60) u117 117),Z1088,Z1088⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6432 u104 104),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u126 Z3197 126),Z6986,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z472,(R Z5000 u60 60),Z472,Z472⟩,⟨Z1282,(R Z5797 u48 48),Z1282,Z1282⟩,⟨(R Z2236 u99 99),(R (R Z6646 u99 99) u116 116),(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3519,(R Z7163 u104 104),Z3519,Z3519⟩⟩,⟨⟨Z651,(R Z5288 u117 117),Z651,Z651⟩,⟨(R (R Z1472 u30 30) u61 61),Z6020,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R Z6783 u80 80),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3710,(R (R Z7381 u99 99) u116 116),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4291,(R Z7621 u116 116),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),(R Z5479 u60 60),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1826,(R Z6286 u116 116),Z1826,Z1826⟩,⟨(R (R Z2928 u104 104) u128 128),Z6897,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4643 u60 60),(R Z7820 u99 99),(R u71 Z327 71)⟩,⟨(R Z1124 u94 94),(R Z5688 u48 48),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2018 71),(R Z6476 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3326,(R Z7022 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R Z515 u12 12),(R Z5036 u48 48),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1346,(R Z5830 u60 60),Z1346,Z1346⟩,⟨Z2274,(R Z6702 u116 116),Z2274,Z2274⟩,⟨Z3568,Z7217,Z3568,Z3568⟩⟩,⟨⟨(R u7 Z707 7),(R Z5325 u60 60),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u96 Z1581 96),Z6068,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R Z2584 u58 58),Z6808,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3754,(R (R Z7456 u80 80) u104 104),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z141,Z4392,(R Z7665 u116 116),Z141⟩,⟨(R u20 Z983 20),(R (R Z5504 u60 60) u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z1866 u99 99) u104 104),(R (R Z6344 u80 80) u116 116),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u121 Z2958 121),Z6928,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4696 u117 117),(R (R Z7846 u104 104) u116 116),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),Z5719,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),(R Z6526 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3385,(R Z7061 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z582 76),Z5202,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1376,(R (R Z5858 u60 60) u117 117),Z1376,Z1376⟩,⟨Z2295,Z6731,Z2295,Z2295⟩,⟨Z3610,(R (R Z7276 u99 99) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R Z754 u80 80),(R Z5369 u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1694 65),Z6118,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2634,Z6826,Z2634,Z2634⟩,⟨Z3806,Z7498,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z3967 u60 60),(R (R Z7547 u99 99) u104 104),(R u1 Z18 1)⟩,⟨Z859,(R Z5408 u117 117),Z859,Z859⟩,⟨Z1750,Z6180,Z1750,Z1750⟩,⟨(R (R Z2743 u54 54) u61 61),Z6859,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z270,(R Z4508 u60 60),(R Z7741 u99 99),Z270⟩,⟨Z1051,(R Z5562 u117 117),Z1051,Z1051⟩,⟨(R Z1923 u117 117),(R Z6396 u116 116),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z3058 121),Z6960,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4946,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),(R Z5769 u48 48),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,(R Z6604 u99 99),Z2189,Z2189⟩,⟨Z3469,Z7110,Z3469,Z3469⟩⟩,⟨⟨Z623,(R Z5261 u48 48),Z623,Z623⟩,⟨(R u96 (R u76 Z1426 76) 96),Z5988,(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨Z2432,Z6761,Z2432,Z2432⟩,⟨Z3670,Z7320,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4199,(R Z7592 u104 104),(R u65 Z34 65)⟩,⟨(R Z913 u84 84),(R Z5450 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1787,Z6240,Z1787,Z1787⟩,⟨(R Z2848 u56 56),Z6885,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4595 u48 48),(R Z7785 u116 116),(R u7 Z305 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5661 u60 60),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6444 u116 116),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u64 (R u63 Z3219 63) 64),(R Z6999 u116 116),(R u64 (R u63 Z3219 63) 64),(R u64 (R u63 Z3219 63) 64)⟩⟩,⟨⟨(R u76 Z478 76),Z5006,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z5805 u60 60),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R Z2240 u99 99),(R Z6656 u104 104),(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3530,(R Z7173 u80 80),Z3530,Z3530⟩⟩,⟨⟨Z657,(R (R Z5294 u48 48) u117 117),Z657,Z657⟩,⟨Z1490,Z6030,Z1490,Z1490⟩,⟨(R u57 Z2509 57),(R Z6790 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3716,(R Z7398 u80 80),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4306 u60 60),Z7627,(R u65 Z68 65)⟩,⟨(R u20 Z971 20),(R Z5485 u56 56),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1830,(R Z6296 u80 80),Z1830,Z1830⟩,⟨(R u57 Z2946 57),(R Z6912 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4655 u48 48),(R (R (R Z7825 u99 99) u104 104) u116 116),(R u71 Z331 71)⟩,⟨Z1129,Z5693,Z1129,Z1129⟩,⟨(R Z2052 u48 48),Z6492,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3352,Z7026,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5040 u48 48) u60 60),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1355,(R Z5838 u48 48),Z1355,Z1355⟩,⟨(R u76 Z2278 76),Z6713,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3574,(R Z7243 u104 104),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z716 7),Z5352,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1605 u127 127),(R Z6084 u104 104),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2605,Z6812,Z2605,Z2605⟩,⟨Z3776,(R (R Z7466 u80 80) u116 116),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4399,(R Z7672 u99 99),(R u76 Z185 76)⟩,⟨(R u20 Z987 20),Z5526,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1871,Z6358,Z1871,Z1871⟩,⟨(R u121 Z2962 121),(R Z6936 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4711 u56 56) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),(R Z5732 u48 48),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2125 121),(R Z6544 u99 99),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3413,(R Z7068 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z592 76),Z5213,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1384,(R (R Z5866 u56 56) u60 60),Z1384,Z1384⟩,⟨(R (R Z2319 u46 46) u61 61),Z6735,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3632,(R Z7283 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R (R Z782 u32 32) u48 48),(R Z5378 u117 117),(R (R Z782 u32 32) u48 48),(R (R Z782 u32 32) u48 48)⟩,⟨(R Z1706 u99 99),Z6128,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨Z2652,(R Z6832 u99 99),Z2652,Z2652⟩,⟨Z3825,Z7506,Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3839,Z7523,(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R Z5390 u48 48),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1726,Z6148,Z1726,Z1726⟩,⟨(R (R Z2663 u99 99) u116 116),Z6842,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4414 u60 60),(R Z7683 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1023,(R Z5538 u117 117),Z1023,Z1023⟩,⟨Z1888,Z6368,Z1888,Z1888⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6942 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4724 u56 56) u60 60),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1182,Z5738,Z1182,Z1182⟩,⟨Z2151,(R Z6562 u116 116),Z2151,Z2151⟩,⟨Z3424,(R (R Z7075 u80 80) u99 99),Z3424,Z3424⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5218 u117 117),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1389,Z5960,Z1389,Z1389⟩,⟨(R Z2342 u110 110),Z6748,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3642,(R Z7294 u80 80),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4108 u117 117),(R Z7566 u116 116),(R u65 Z23 65)⟩,⟨(R u20 Z879 20),Z5419,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1757,Z6200,Z1757,Z1757⟩,⟨(R u126 Z2813 126),(R (R Z6867 u99 99) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z289,(R Z4546 u60 60),(R (R Z7752 u99 99) u116 116),Z289⟩,⟨(R Z1073 u117 117),(R (R Z5569 u48 48) u56 56),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1937,Z6410,Z1937,Z1937⟩,⟨(R (R Z3118 u116 116) u128 128),Z6965,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z460,(R Z4964 u60 60),Z460,Z460⟩,⟨(R u121 Z1270 121),(R Z5781 u60 60),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2210,(R Z6624 u116 116),Z2210,Z2210⟩,⟨Z3475,(R Z7126 u116 116),Z3475,Z3475⟩⟩,⟨⟨Z635,(R Z5275 u60 60),Z635,Z635⟩,⟨(R u76 Z1436 76),Z6000,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2449,Z6770,Z2449,Z2449⟩,⟨Z3679,Z7332,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4231,(R Z7605 u99 99),(R u1 Z39 1)⟩,⟨(R u20 Z919 20),(R Z5460 u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1819,Z6260,Z1819,Z1819⟩,⟨(R Z2874 u117 117),Z6890,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4624 u48 48),(R (R Z7798 u99 99) u104 104),(R u71 Z319 71)⟩,⟨Z1109,Z5674,Z1109,Z1109⟩,⟨(R u7 Z1987 7),Z6460,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3317,Z7013,Z3317,Z3317⟩⟩,⟨⟨Z483,(R Z5019 u60 60),Z483,Z483⟩,⟨Z1322,(R Z5818 u48 48),Z1322,Z1322⟩,⟨(R (R (R Z2267 u12 12) u48 48) u60 60),(R Z6676 u104 104),(R (R (R Z2267 u12 12) u48 48) u60 60),(R (R (R Z2267 u12 12) u48 48) u60 60)⟩,⟨Z3546,(R Z7186 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z683,(R Z5304 u56 56),Z683,Z683⟩,⟨Z1499,Z6046,Z1499,Z1499⟩,⟨(R u121 Z2542 121),Z6798,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3729,(R (R Z7418 u80 80) u104 104),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4348,(R Z7641 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z976 20),(R (R Z5491 u48 48) u56 56),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1835,(R Z6316 u80 80),Z1835,Z1835⟩,⟨(R u121 Z2951 121),Z6920,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4668 u48 48) u60 60),(R (R Z7832 u99 99) u116 116),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R Z5700 u60 60),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2086 57),(R Z6508 u99 99),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3373,(R Z7048 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z535,(R (R Z5052 u60 60) u117 117),Z535,Z535⟩,⟨Z1364,(R (R Z5844 u48 48) u56 56),Z1364,Z1364⟩,⟨(R u76 Z2283 76),Z6719,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3589,(R Z7260 u104 104),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z725 7),Z5358,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R Z6096 u116 116),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨(R Z2612 u116 116),Z6817,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3784,(R (R (R Z7481 u80 80) u104 104) u116 116),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3861,Z7530,(R u1 Z11 1)⟩,⟨(R u65 Z845 65),(R Z5398 u48 48),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1738,Z6158,Z1738,Z1738⟩,⟨(R u20 Z2670 20),Z6848,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4486 u48 48),(R (R Z7713 u99 99) u104 104),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1038,Z5551,Z1038,Z1038⟩,⟨Z1898,Z6380,Z1898,Z1898⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6951,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4930 u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u96 Z1217 96),(R (R Z5748 u60 60) u117 117),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6580,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3441,Z7082,Z3441,Z3441⟩⟩,⟨⟨Z605,(R Z5233 u60 60),Z605,Z605⟩,⟨Z1393,Z5974,Z1393,Z1393⟩,⟨Z2347,Z6754,Z2347,Z2347⟩,⟨Z3649,(R (R Z7300 u80 80) u99 99),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4116 u60 60),Z7582,(R u65 Z27 65)⟩,⟨Z899,(R Z5427 u117 117),Z899,Z899⟩,⟨Z1761,(R Z6216 u104 104),Z1761,Z1761⟩,⟨(R Z2821 u117 117),(R Z6874 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z293,(R Z4575 u117 117),(R Z7764 u116 116),Z293⟩,⟨Z1077,(R Z5578 u56 56),Z1077,Z1077⟩,⟨Z1957,Z6420,Z1957,Z1957⟩,⟨(R (R Z3123 u116 116) u128 128),Z6976,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z467 76),Z4991,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1277 121),(R Z5792 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2222,(R (R Z6636 u99 99) u104 104),Z2222,Z2222⟩,⟨Z3506,(R (R Z7153 u99 99) u104 104),Z3506,Z3506⟩⟩,⟨⟨Z647,(R Z5283 u60 60),Z647,Z647⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6010 u104 104),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2453 u127 127),(R Z6774 u104 104),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3692,Z7353,Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4247 u60 60),(R Z7615 u99 99),(R u1 Z44 1)⟩,⟨Z958,Z5473,Z958,Z958⟩,⟨Z1823,(R Z6276 u104 104),Z1823,Z1823⟩,⟨Z2908,(R Z6894 u99 99),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z324 71),(R Z4636 u117 117),(R Z7813 u116 116),(R u71 Z324 71)⟩,⟨Z1118,(R Z5678 u60 60),Z1118,Z1118⟩,⟨(R u7 Z1995 7),(R Z6468 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3321,(R (R Z7017 u99 99) u104 104),Z3321,Z3321⟩⟩,⟨⟨Z491,(R Z5029 u48 48),Z491,Z491⟩,⟨(R Z1339 u94 94),(R Z5826 u60 60),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2271,(R Z6688 u104 104),Z2271,Z2271⟩,⟨Z3563,(R (R Z7200 u80 80) u116 116),Z3563,Z3563⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5315,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u63 Z1568 63),Z6058,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2576,(R Z6804 u116 116),Z2576,Z2576⟩,⟨Z3738,(R (R Z7439 u80 80) u104 104),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4363 u60 60),(R Z7650 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z980 20),(R Z5500 u56 56),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1842,(R Z6336 u80 80),Z1842,Z1842⟩,⟨(R u121 Z2955 121),(R Z6925 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4686 u60 60),(R Z7840 u116 116),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R Z5710 u48 48),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2099 57),Z6518,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3380,Z7058,Z3380,Z3380⟩⟩,⟨⟨(R u76 Z576 76),Z5197,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1372,(R (R (R Z5850 u48 48) u56 56) u60 60),Z1372,Z1372⟩,⟨(R u76 Z2287 76),Z6725,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3595,(R Z7267 u104 104),Z3595,Z3595⟩⟩,⟨⟨(R u71 Z748 71),(R Z5366 u48 48),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1666 1),(R Z6112 u80 80),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2623,Z6821,Z2623,Z2623⟩,⟨Z3801,Z7491,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3881,Z7543,(R u1 Z15 1)⟩,⟨(R u65 Z853 65),Z5403,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1744,Z6172,Z1744,Z1744⟩,⟨Z2735,(R Z6856 u99 99),Z2735,Z2735⟩⟩,⟨⟨Z267,(R Z4499 u117 117),(R (R Z7725 u104 104) u116 116),Z267⟩,⟨Z1047,(R Z5559 u48 48),Z1047,Z1047⟩,⟨(R Z1920 u117 117),Z6390,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z3046 121),(R Z6957 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4940,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1228 96),(R Z5761 u48 48),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2186,(R Z6596 u116 116),Z2186,Z2186⟩,⟨Z3447,(R Z7093 u116 116),Z3447,Z3447⟩⟩,⟨⟨Z618,Z5252,Z618,Z618⟩,⟨(R u96 Z1421 96),Z5982,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2428,Z6758,Z2428,Z2428⟩,⟨Z3663,(R Z7306 u80 80),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4192,Z7589,(R u65 Z31 65)⟩,⟨Z910,(R Z5447 u48 48),Z910,Z910⟩,⟨Z1767,(R Z6228 u116 116),Z1767,Z1767⟩,⟨(R u63 Z2839 63),(R Z6881 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z297,(R Z4584 u60 60),(R (R Z7777 u99 99) u104 104),Z297⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5584 u56 56) u60 60),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6436,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u126 Z3204 126),(R Z6990 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z473,Z5003,Z473,Z473⟩,⟨Z1288,(R (R Z5798 u48 48) u117 117),Z1288,Z1288⟩,⟨(R Z2237 u99 99),(R (R Z6648 u99 99) u116 116),(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3521,(R (R Z7165 u104 104) u116 116),Z3521,Z3521⟩⟩,⟨⟨Z652,(R Z5290 u60 60),Z652,Z652⟩,⟨Z1484,(R Z6022 u116 116),Z1484,Z1484⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R Z6785 u80 80),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3712,(R Z7388 u104 104),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4292,Z7622,(R u65 Z65 65)⟩,⟨(R Z967 u84 84),(R Z5481 u48 48),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1827,(R Z6288 u116 116),Z1827,Z1827⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6898,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4644 u60 60),(R (R Z7821 u99 99) u116 116),(R u71 Z328 71)⟩,⟨(R Z1126 u94 94),(R (R Z5689 u48 48) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2019 71),Z6480,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3328,Z7023,Z3328,Z3328⟩⟩,⟨⟨(R Z517 u12 12),(R Z5037 u48 48),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1347,(R (R Z5832 u56 56) u117 117),Z1347,Z1347⟩,⟨(R u76 Z2275 76),(R Z6704 u116 116),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3569,(R Z7225 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z710 7),(R Z5333 u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u96 Z1582 96),Z6072,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6809,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3756,(R (R Z7459 u80 80) u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4393 u48 48),Z7666,(R Z163 u12 12)⟩,⟨(R u20 Z984 20),(R (R Z5506 u56 56) u60 60),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z6348 u80 80),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R u121 Z2959 121),Z6931,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4702 u60 60),(R (R Z7848 u104 104) u116 116),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R Z5723 u60 60),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),(R Z6528 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3386,Z7064,Z3386,Z3386⟩⟩,⟨⟨(R u76 Z586 76),Z5203,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1378,(R (R Z5860 u56 56) u60 60),Z1378,Z1378⟩,⟨Z2310,Z6732,Z2310,Z2310⟩,⟨Z3611,(R Z7278 u104 104),Z3611,Z3611⟩⟩,⟨⟨(R (R Z779 u12 12) u32 32),(R Z5371 u60 60),(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨(R u65 Z1695 65),Z6120,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2635,(R Z6827 u116 116),Z2635,Z2635⟩,⟨Z3808,(R Z7499 u116 116),Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4056,(R (R Z7550 u99 99) u116 116),(R u65 Z19 65)⟩,⟨Z864,(R Z5410 u60 60),Z864,Z864⟩,⟨Z1752,Z6184,Z1752,Z1752⟩,⟨(R (R Z2744 u54 54) u61 61),Z6860,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z271,Z4524,(R Z7743 u104 104),Z271⟩,⟨Z1054,(R Z5563 u56 56),Z1054,Z1054⟩,⟨Z1924,Z6400,Z1924,Z1924⟩,⟨(R u121 Z3059 121),Z6961,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4947,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1242 57),(R (R Z5770 u48 48) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2194,(R Z6610 u104 104),Z2194,Z2194⟩,⟨Z3470,(R Z7113 u104 104),Z3470,Z3470⟩⟩,⟨⟨Z625,Z5262,Z625,Z625⟩,⟨(R u96 Z1427 96),Z5990,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2434,(R Z6762 u116 116),Z2434,Z2434⟩,⟨Z3671,Z7322,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z35,Z4200,Z7593,Z35⟩,⟨(R Z914 u84 84),(R Z5452 u60 60),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1788,Z6244,Z1788,Z1788⟩,⟨Z2857,(R Z6886 u80 80),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z306 7),(R Z4596 u48 48),(R Z7787 u104 104),(R u7 Z306 7)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5665 u48 48),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1977,Z6448,Z1977,Z1977⟩,⟨(R u64 (R u63 Z3220 63) 64),Z7000,(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩,⟨⟨(R u76 Z479 76),Z5007,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1312 u58 58),(R Z5809 u60 60),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R Z2241 u99 99),Z6660,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3531,Z7174,Z3531,Z3531⟩⟩,⟨⟨Z663,(R (R Z5295 u48 48) u56 56),Z663,Z663⟩,⟨(R Z1495 u94 94),Z6032,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u57 Z2512 57),(R (R Z6791 u80 80) u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3718,(R Z7411 u80 80),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4307 u60 60),(R Z7628 u116 116),(R u65 Z69 65)⟩,⟨(R u20 Z972 20),(R Z5486 u60 60),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1831,(R Z6300 u80 80),Z1831,Z1831⟩,⟨(R u57 Z2947 57),Z6914,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4659 u48 48) u117 117),(R (R Z7826 u99 99) u104 104),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R Z5694 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2053 u56 56),Z6496,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3353,(R Z7027 u104 104),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z523 76),(R Z5045 u60 60),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1358,(R (R Z5839 u48 48) u117 117),Z1358,Z1358⟩,⟨Z2279,Z6714,Z2279,Z2279⟩,⟨Z3575,(R Z7246 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z719 7),Z5353,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u96 Z1637 96),Z6088,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R Z2607 u116 116),(R Z6813 u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3778,(R (R (R Z7469 u80 80) u99 99) u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4404,Z7675,(R Z190 u84 84)⟩,⟨(R u20 Z988 20),Z5527,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨Z1876,Z6360,Z1876,Z1876⟩,⟨(R u121 Z2963 121),(R Z6937 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R Z4715 u60 60) u117 117),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u71 Z1171 71),(R Z5733 u48 48),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z6548,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3415,(R Z7069 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z5214,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1385,(R (R (R Z5869 u56 56) u60 60) u117 117),Z1385,Z1385⟩,⟨(R (R Z2320 u46 46) u61 61),Z6737,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3633,(R (R Z7285 u104 104) u116 116),Z3633,Z3633⟩⟩,⟨⟨(R (R (R Z783 u12 12) u32 32) u48 48),(R Z5380 u60 60),(R (R (R Z783 u12 12) u32 32) u48 48),(R (R (R Z783 u12 12) u32 32) u48 48)⟩,⟨Z1712,Z6134,Z1712,Z1712⟩,⟨Z2657,Z6833,Z2657,Z2657⟩,⟨Z3830,(R Z7510 u116 116),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3840,Z7525,(R u1 Z6 1)⟩,⟨(R u1 Z827 1),(R Z5393 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1729,(R Z6150 u104 104),Z1729,Z1729⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6843 u104 104),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4415 u60 60),(R Z7695 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1025,(R Z5540 u60 60),Z1025,Z1025⟩,⟨Z1893,Z6370,Z1893,Z1893⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6946,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4921,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1206 u32 32) u56 56),(R Z5739 u117 117),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6568,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3425,(R (R Z7077 u80 80) u104 104),Z3425,Z3425⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5220 u60 60),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1390,Z5964,Z1390,Z1390⟩,⟨(R Z2344 u110 110),(R Z6749 u80 80),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3644,(R Z7297 u80 80),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4113 u60 60),Z7568,(R u65 Z24 65)⟩,⟨Z882,Z5420,Z882,Z882⟩,⟨Z1758,Z6204,Z1758,Z1758⟩,⟨(R u126 Z2815 126),(R Z6868 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z290,(R Z4547 u60 60),(R Z7753 u99 99),Z290⟩,⟨(R Z1074 u117 117),(R (R Z5570 u48 48) u60 60),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6412,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6968,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z461 u12 12),Z4971,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1271 121),(R (R Z5784 u60 60) u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2212,Z6628,Z2212,Z2212⟩,⟨Z3501,(R Z7135 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z641,Z5277,Z641,Z641⟩,⟨(R u96 (R u76 Z1439 76) 96),(R Z6002 u99 99),(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨(R Z2450 u127 127),Z6771,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3689,Z7333,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4239 u117 117),(R Z7607 u104 104),(R u1 Z40 1)⟩,⟨(R u20 Z922 20),(R Z5462 u60 60),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1820,Z6264,Z1820,Z1820⟩,⟨(R (R Z2875 u117 117) u127 127),Z6891,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z320 71),Z4630,(R (R Z7801 u99 99) u116 116),(R u71 Z320 71)⟩,⟨Z1112,Z5675,Z1112,Z1112⟩,⟨(R u7 Z1990 7),Z6462,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3318,(R Z7014 u116 116),Z3318,Z3318⟩⟩,⟨⟨Z484,Z5021,Z484,Z484⟩,⟨Z1328,(R (R Z5819 u48 48) u117 117),Z1328,Z1328⟩,⟨(R (R (R Z2268 u12 12) u48 48) u60 60),(R Z6680 u104 104),(R (R (R Z2268 u12 12) u48 48) u60 60),(R (R (R Z2268 u12 12) u48 48) u60 60)⟩,⟨Z3548,Z7187,Z3548,Z3548⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R Z5305 u60 60),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1553,Z6048,Z1553,Z1553⟩,⟨(R u121 Z2547 121),(R Z6799 u99 99),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3732,(R (R Z7421 u80 80) u116 116),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4352,Z7646,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z977 20),(R (R Z5492 u48 48) u60 60),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1836,(R (R Z6324 u80 80) u99 99),Z1836,Z1836⟩,⟨(R u121 Z2952 121),Z6922,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4676,(R Z7834 u104 104),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R (R Z5702 u56 56) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z6512,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3375,(R Z7051 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z545,(R (R Z5054 u56 56) u60 60),Z545,Z545⟩,⟨Z1365,(R (R Z5845 u48 48) u60 60),Z1365,Z1365⟩,⟨(R u76 Z2284 76),Z6721,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3591,Z7262,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z742 71),(R Z5359 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),Z6100,(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2613,Z6818,Z2613,Z2613⟩,⟨Z3786,(R (R Z7484 u80 80) u116 116),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R Z7539 u99 99),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),(R (R Z5399 u48 48) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1739,(R Z6162 u116 116),Z1739,Z1739⟩,⟨(R u20 Z2676 20),Z6850,(R u20 Z2676 20),(R u20 Z2676 20)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4488 u48 48),(R (R Z7716 u99 99) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1041,(R Z5552 u48 48),Z1041,Z1041⟩,⟨Z1899,(R Z6382 u104 104),Z1899,Z1899⟩,⟨(R u57 Z3032 57),(R Z6952 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4931,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u96 Z1222 96),(R (R Z5750 u56 56) u60 60),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2177,(R Z6584 u104 104),Z2177,Z2177⟩,⟨Z3443,Z7084,Z3443,Z3443⟩⟩,⟨⟨Z606,Z5247,Z606,Z606⟩,⟨Z1394,Z5976,Z1394,Z1394⟩,⟨Z2401,Z6755,Z2401,Z2401⟩,⟨Z3651,(R (R Z7302 u80 80) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4189,Z7585,(R u65 Z28 65)⟩,⟨Z907,(R Z5429 u60 60),Z907,Z907⟩,⟨Z1762,Z6220,Z1762,Z1762⟩,⟨Z2825,(R (R Z6876 u104 104) u116 116),Z2825,Z2825⟩⟩,⟨⟨Z294,(R Z4579 u56 56),Z7765,Z294⟩,⟨Z1079,(R Z5579 u60 60),Z1079,Z1079⟩,⟨Z1960,(R Z6424 u99 99),Z1960,Z1960⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6979,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4995 u48 48),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 Z1279 121),(R Z5794 u60 60),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2228,(R Z6640 u99 99),Z2228,Z2228⟩,⟨Z3512,(R (R Z7156 u99 99) u116 116),Z3512,Z3512⟩⟩,⟨⟨Z649,(R Z5285 u48 48),Z649,Z649⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6012 u104 104),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6779 u80 80),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,⟨Z3696,Z7367,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4248 u60 60),(R (R Z7616 u99 99) u116 116),(R u65 Z62 65)⟩,⟨Z961,(R Z5474 u48 48),Z961,Z961⟩,⟨Z1824,Z6280,Z1824,Z1824⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6895,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4639 u56 56),(R Z7817 u116 116),(R u71 Z325 71)⟩,⟨Z1121,(R Z5685 u60 60),Z1121,Z1121⟩,⟨(R u7 Z1996 7),Z6472,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3322,(R (R Z7020 u99 99) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z493,Z5031,Z493,Z493⟩,⟨(R Z1340 u94 94),(R Z5828 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u76 Z2272 76),(R Z6694 u116 116),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3564,(R Z7201 u80 80),Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z704 u80 80) u94 94) u110 110),(R Z5320 u48 48),(R (R (R Z704 u80 80) u94 94) u110 110),(R (R (R Z704 u80 80) u94 94) u110 110)⟩,⟨(R Z1574 u32 32),Z6060,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6806,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3739,(R Z7444 u80 80),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4364 u60 60),Z7654,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z981 20),(R Z5501 u60 60),(R u20 Z981 20),(R u20 Z981 20)⟩,⟨Z1859,(R Z6340 u80 80),Z1859,Z1859⟩,⟨(R u121 Z2956 121),Z6926,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4687 u60 60),(R Z7842 u116 116),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),Z5712,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2112 121),Z6520,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3382,Z7059,Z3382,Z3382⟩⟩,⟨⟨(R u76 Z580 76),Z5198,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1373,(R Z5854 u56 56),Z1373,Z1373⟩,⟨(R u76 Z2288 76),Z6728,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3596,(R (R Z7273 u99 99) u104 104),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z749 71),Z5367,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1672 1),Z6114,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2625,(R Z6822 u99 99),Z2625,Z2625⟩,⟨Z3803,Z7493,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3883,(R Z7544 u116 116),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),(R Z5404 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1746,(R Z6176 u80 80),Z1746,Z1746⟩,⟨(R (R Z2740 u54 54) u61 61),Z6857,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z268,(R Z4503 u56 56),(R Z7728 u116 116),Z268⟩,⟨Z1049,Z5560,Z1049,Z1049⟩,⟨(R Z1921 u117 117),Z6392,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z3047 121),Z6958,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4942,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1231 u84 84),(R Z5766 u60 60),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R Z2187 u110 110),Z6600,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3456,Z7096,Z3456,Z3456⟩⟩,⟨⟨Z620,Z5253,Z620,Z620⟩,⟨(R u76 Z1423 76),Z5984,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2429,(R Z6759 u104 104),Z2429,Z2429⟩,⟨Z3665,Z7307,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4195,(R Z7590 u99 99),(R u65 Z32 65)⟩,⟨(R Z911 u84 84),Z5448,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1770,Z6232,Z1770,Z1770⟩,⟨(R u63 Z2840 63),(R Z6883 u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z298,Z4590,(R (R Z7780 u99 99) u116 116),Z298⟩,⟨(R Z1099 u54 54),(R Z5656 u48 48),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6440,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),Z6992,(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u110 110) 126) u128 128)⟩⟩,⟨⟨Z476,Z5004,Z476,Z476⟩,⟨Z1302,(R (R Z5799 u48 48) u56 56),Z1302,Z1302⟩,⟨Z2238,(R Z6652 u99 99),Z2238,Z2238⟩,⟨Z3524,(R Z7166 u104 104),Z3524,Z3524⟩⟩,⟨⟨Z653,(R Z5292 u48 48),Z653,Z653⟩,⟨Z1485,(R Z6024 u116 116),Z1485,Z1485⟩,⟨(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R Z6786 u80 80) u99 99),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128)⟩,⟨Z3713,(R (R Z7390 u104 104) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4299 u117 117),(R (R Z7625 u104 104) u116 116),(R u65 Z66 65)⟩,⟨(R Z968 u84 84),Z5483,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1828,Z6292,Z1828,Z1828⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z6899 u116 116),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4651 u48 48),(R Z7822 u99 99),(R u71 Z329 71)⟩,⟨(R Z1127 u94 94),(R (R Z5690 u48 48) u56 56),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2023 71),Z6484,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3341,Z7024,Z3341,Z3341⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z5038 u48 48) u117 117),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1349,(R (R Z5833 u60 60) u117 117),Z1349,Z1349⟩,⟨Z2276,Z6708,Z2276,Z2276⟩,⟨Z3570,(R Z7233 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z713 7),(R Z5336 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u96 Z1584 96),(R Z6076 u99 99),(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6810,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3763,(R (R Z7461 u80 80) u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4396 u48 48),(R (R Z7668 u99 99) u104 104),(R u76 Z178 76)⟩,⟨(R u20 Z985 20),Z5523,(R u20 Z985 20),(R u20 Z985 20)⟩,⟨(R (R Z1868 u99 99) u116 116),Z6352,(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨(R u121 Z2960 121),(R Z6932 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4703 u60 60),(R Z7849 u116 116),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R Z5725 u48 48),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2121 121),Z6532,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3388,(R Z7066 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z587 76),(R Z5204 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1379,(R (R Z5863 u56 56) u117 117),Z1379,Z1379⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6733 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3613,Z7280,Z3613,Z3613⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),(R Z5375 u48 48),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨(R u65 Z1703 65),Z6124,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2637,Z6828,Z2637,Z2637⟩,⟨Z3809,Z7500,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4068,Z7554,(R u65 Z20 65)⟩,⟨(R u20 Z868 20),(R (R Z5412 u56 56) u117 117),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨Z1753,Z6188,Z1753,Z1753⟩,⟨(R Z2745 u61 61),(R Z6861 u116 116),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z284,Z4531,(R Z7746 u116 116),Z284⟩,⟨Z1060,(R Z5564 u60 60),Z1060,Z1060⟩,⟨Z1925,Z6404,Z1925,Z1925⟩,⟨(R u121 Z3060 121),Z6962,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z436,(R Z4950 u60 60),Z436,Z436⟩,⟨(R u57 Z1248 57),(R (R Z5771 u48 48) u56 56),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2196,(R Z6612 u104 104),Z2196,Z2196⟩,⟨Z3471,(R Z7116 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z628,Z5263,Z628,Z628⟩,⟨(R u76 Z1430 76),Z5992,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2438,(R Z6764 u80 80),Z2438,Z2438⟩,⟨Z3674,(R Z7325 u99 99),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4211,Z7594,(R u1 Z36 1)⟩,⟨Z915,(R Z5457 u48 48),Z915,Z915⟩,⟨Z1790,Z6248,Z1790,Z1790⟩,⟨Z2858,Z6887,Z2858,Z2858⟩⟩,⟨⟨(R u7 Z316 7),Z4602,(R (R Z7789 u104 104) u116 116),(R u7 Z316 7)⟩,⟨Z1103,Z5667,Z1103,Z1103⟩,⟨(R u7 Z1981 7),Z6452,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u64 (R u63 Z3221 63) 64),Z7003,(R u64 (R u63 Z3221 63) 64),(R u64 (R u63 Z3221 63) 64)⟩⟩,⟨⟨(R u76 Z480 76),(R Z5008 u117 117),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5812 u60 60) u117 117),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2242,Z6664,Z2242,Z2242⟩,⟨Z3533,Z7179,Z3533,Z3533⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5296 u48 48) u60 60),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1496 u94 94),Z6036,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u57 Z2518 57),Z6793,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3719,(R Z7413 u80 80),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4308 u60 60),(R Z7630 u116 116),(R u65 Z70 65)⟩,⟨(R u20 Z973 20),(R Z5488 u48 48),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1832,(R Z6304 u80 80),Z1832,Z1832⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6915 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4663 u48 48) u56 56),(R Z7827 u99 99),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),(R Z5696 u60 60),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2054 u48 48) u56 56),Z6500,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3355,(R (R Z7029 u104 104) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z525 76),(R Z5047 u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1359,(R (R Z5840 u48 48) u56 56),Z1359,Z1359⟩,⟨Z2280,Z6715,Z2280,Z2280⟩,⟨Z3581,Z7249,Z3581,Z3581⟩⟩,⟨⟨(R u7 Z720 7),Z5354,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),Z6090,(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨(R Z2608 u116 116),Z6814,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3780,(R (R (R Z7472 u80 80) u99 99) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨Z194,(R Z4406 u117 117),(R Z7676 u116 116),Z194⟩,⟨(R u20 Z989 20),(R Z5530 u60 60),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨Z1877,Z6362,Z1877,Z1877⟩,⟨(R u121 Z2964 121),(R Z6938 u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z387,(R (R Z4716 u60 60) u117 117),Z387,Z387⟩,⟨(R u71 Z1172 71),(R (R Z5734 u48 48) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),(R Z6552 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3417,(R Z7072 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5215 u48 48),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1386,Z5954,Z1386,Z1386⟩,⟨Z2334,(R Z6741 u99 99),Z2334,Z2334⟩,⟨Z3635,(R Z7290 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R (R (R Z784 u12 12) u32 32) u48 48),(R Z5383 u48 48),(R (R (R Z784 u12 12) u32 32) u48 48),(R (R (R Z784 u12 12) u32 32) u48 48)⟩,⟨Z1714,Z6136,Z1714,Z1714⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z6837 u116 116),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z3833,Z7512,Z3833,Z3833⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41621 ok41621)
