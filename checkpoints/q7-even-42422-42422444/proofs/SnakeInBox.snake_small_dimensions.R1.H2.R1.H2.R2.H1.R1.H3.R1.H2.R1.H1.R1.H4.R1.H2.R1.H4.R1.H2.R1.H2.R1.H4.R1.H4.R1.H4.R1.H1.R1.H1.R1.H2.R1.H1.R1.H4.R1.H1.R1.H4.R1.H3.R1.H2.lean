import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s31549 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490139) (lf 90117) (lf 90117)) (node (lf 15100813471) (lf 864785690750451752) (lf 15100813471) (lf 15100813471)) (node (lf 5973286921) (lf 9150611986836148224064) (lf 5973286921) (lf 5973286921)) (node (lf 7584145449) (lf 936849889374634032) (lf 7584145449) (lf 7584145449))) (node (node (lf 42333143932933) (lf 116553870016523) (lf 42333143932933) (lf 42333143932933)) (node (lf 10994520702000933650442) (lf 1026938369496236072) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14430150867) (lf 8855464093750886432854) (lf 14430150867) (lf 14430150867)) (lf 141303419363505)) (node (node (lf 14161207443) (lf 136348770959418) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607889) (lf 9150611975841031946284) (lf 132504104607889) (lf 132504104607889)) (node (lf 136903762043081) (lf 6493920523659648335884) (lf 136903762043081) (lf 136903762043081)) (lf 17248952545)) (node (node (lf 50031738724379) (lf 1117019160754192486) (lf 50031738724379) (lf 50031738724379)) (node (lf 1441187618913386528) (lf 1035933474257109050) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123160269340830) (lf 828753600967917590) (lf 123160269340830) (lf 123160269340830)) (lf 3162411))) (node (node (node (lf 1335435) (lf 3162479) (lf 1335435) (lf 1335435)) (node (lf 12013838499) (lf 981884780365135912) (lf 12013838499) (lf 12013838499)) (node (lf 12175202411205714526218) (lf 9150593976835685220424) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13282196226605658472488) (lf 8191327254005001420868) (lf 13282196226605658472488) (lf 13282196226605658472488))) (node (node (lf 253963) (lf 864785690750451723) (lf 253963) (lf 253963)) (node (lf 90673421238057828838834188) (lf 1080990361923141672) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 102762974726248130400518164) (lf 9150621013826612281444) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 2023635)) (node (node (lf 10537312389) (lf 1116998268757737483) (lf 10537312389) (lf 10537312389)) (node (lf 12349489300) (lf 864791189114060854) (lf 12349489300) (lf 12349489300)) (node (lf 12765570287955625000986) (lf 7453178237092054122508) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3227913)) (node (node (lf 33537319477269) (lf 6715389547731715719196) (lf 33537319477269) (lf 33537319477269)) (node (lf 1663171) (lf 1035945568885194810) (lf 1663171) (lf 1663171)) (node (lf 123710025113761) (lf 7969759136447480545306) (lf 123710025113761) (lf 123710025113761)) (lf 3506491))) (node (node (node (lf 9463472261) (lf 3375485) (lf 9463472261) (lf 9463472261)) (node (lf 125905692565637) (lf 136347495383080) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449747535) (lf 1035947767908483148) (lf 7449747535) (lf 7449747535)) (lf 7584194637)) (node (node (lf 2214731789) (lf 100060658843659) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 1026915279751823404) (lf 3288719399) (lf 3288719399)) (node (lf 119311441748119) (lf 936836691275677728) (lf 119311441748119) (lf 119311441748119)) (lf 7986798679)) (node (node (lf 14429642899) (lf 963886877818667092) (lf 14429642899) (lf 14429642899)) (node (lf 9076626847213796245654) (lf 1026920777310109750) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1810525) (lf 8191147079233580695564) (lf 1810525) (lf 1810525)) (lf 3178773)) (node (node (lf 990879889489084556) (lf 7822284264148849655836) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 117111478853827) (lf 7896107289032050409536) (lf 117111478853827) (lf 117111478853827)) (node (lf 15369789603) (lf 8781587012478017601562) (lf 15369789603) (lf 15369789603)) (lf 3195211))) (node (node (node (lf 79791760605864921497911300) (lf 85765799510027) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1035927981531652258) (lf 1117002666804314152) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 101553901350691461164236816) (lf 9150548947436481200212) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 16175194343)) (node (node (lf 11879587985) (lf 105557411708939) (lf 11879587985) (lf 11879587985)) (node (lf 1450033) (lf 1026915279751970860) (lf 1450033) (lf 1450033)) (node (lf 66526963769431) (lf 828752500516749320) (lf 66526963769431) (lf 66526963769431)) (lf 1153058410315055288)) (node (node (lf 10805747849) (lf 1117012562409111559) (lf 10805747849) (lf 10805747849)) (node (lf 4094124077) (lf 8486511180285328752694) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 828747003763834900) (lf 14832803997) (lf 14832803997)) (lf 3440925)) (node (node (lf 14966595743) (lf 8412679153700431380508) (lf 14966595743) (lf 14966595743)) (node (lf 15503909059) (lf 8855392024062220468288) (lf 15503909059) (lf 15503909059)) (node (lf 129757741613220) (lf 6494001601647080685604) (lf 129757741613220) (lf 129757741613220)) (lf 3375445)))) (node (node (node (node (lf 548871) (lf 3244383) (lf 548871) (lf 548871)) (node (lf 15100813469) (lf 963864884028997672) (lf 15100813469) (lf 15100813469)) (node (lf 14564335817) (lf 1008916274136842312) (lf 14564335817) (lf 14564335817)) (node (lf 8121098341) (lf 8191291214212866113584) (lf 8121098341) (lf 8121098341))) (node (node (lf 81000834017446539126980612) (lf 125351036780555) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 783720904639398026) (lf 1008926169741606952) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14698602707) (lf 8412724223781565628506) (lf 14698602707) (lf 14698602707)) (lf 1153054011731837136)) (node (node (lf 1220629) (lf 954868679756480523) (lf 1220629) (lf 1220629)) (node (lf 8855301943827497320592) (lf 864791188308705334) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 15101272277) (lf 7674512144379207122956) (lf 15101272277) (lf 15101272277)) (lf 3187075)) (node (node (lf 120407194837147) (lf 819740897712603164) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115221553312) (lf 1008916274136809530) (lf 106115221553312) (lf 106115221553312)) (node (lf 53332690018385) (lf 7969930271034297679894) (lf 53332690018385) (lf 53332690018385)) (lf 3391789))) (node (node (node (lf 1597603) (lf 3408241) (lf 1597603) (lf 1597603)) (node (lf 15235080355) (lf 1080963973643681832) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 8855473093253559795784) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906463915) (lf 8781650092559614853200) (lf 15906463915) (lf 15906463915))) (node (node (lf 647199) (lf 954857684640038923) (lf 647199) (lf 647199)) (node (lf 95119232770189) (lf 7084369473998944649260) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330671253) (lf 666609718516678668) (lf 121510330671253) (lf 121510330671253)) (lf 1728691)) (node (node (lf 14295408773) (lf 954873077803057163) (lf 14295408773) (lf 14295408773)) (node (lf 1499191) (lf 8265006136212335362102) (lf 1499191) (lf 1499191)) (node (lf 122610379350219) (lf 8781343810401557757964) (lf 122610379350219) (lf 122610379350219)) (lf 3178765)) (node (node (lf 85837127663780156267462668) (lf 9150359765465805717532) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15235375299) (lf 1117012562409111610) (lf 15235375299) (lf 15235375299)) (node (lf 141302345441489) (lf 7674638252865355120666) (lf 141302345441489) (lf 141302345441489)) (lf 3408193))) (node (node (node (lf 10000375941) (lf 3473789) (lf 10000375941) (lf 10000375941)) (node (lf 56628540153895) (lf 963875879145439272) (lf 56628540153895) (lf 56628540153895)) (node (lf 1712209) (lf 1080987063388209228) (lf 1712209) (lf 1712209)) (lf 7315497005)) (node (node (lf 3288473609) (lf 981884780365135879) (lf 3288473609) (lf 3288473609)) (node (lf 385067) (lf 7822284272944942678060) (lf 385067) (lf 385067)) (node (lf 14564384919) (lf 999913474338046032) (lf 14564384919) (lf 14564384919)) (lf 16712130743)) (node (node (lf 118209782210711) (lf 1008922874092453972) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515703) (lf 8265096208204882935862) (lf 1515703) (lf 1515703)) (node (lf 6241869853) (lf 972878683977744396) (lf 6241869853) (lf 6241869853)) (lf 3162391)) (node (node (lf 2214846491) (lf 8486367050803601473564) (lf 2214846491) (lf 2214846491)) (node (lf 117111478853765) (lf 9150485886046581620800) (lf 117111478853765) (lf 117111478853765)) (node (lf 1859779) (lf 7674593220167616217120) (lf 1859779) (lf 1859779)) (lf 3375437))) (node (node (node (lf 13490069641) (lf 954848892238331932) (lf 13490069641) (lf 13490069641)) (node (lf 26940786663433) (lf 123151745384488) (lf 26940786663433) (lf 26940786663433)) (node (lf 132506252353681) (lf 8855446078252865290324) (lf 132506252353681) (lf 132506252353681)) (lf 131957436235950)) (node (node (lf 1204243) (lf 5100748811) (lf 1204243) (lf 1204243)) (node (lf 35737416605737) (lf 8412670155297269645356) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526426865737) (lf 882806691161735176) (lf 66526426865737) (lf 66526426865737)) (lf 892989)) (node (node (lf 14564139157) (lf 1080987063388209163) (lf 14564139157) (lf 14564139157)) (node (lf 4094009373) (lf 8855464076158700388406) (lf 4094009373) (lf 4094009373)) (node (lf 6510338139) (lf 7674566191972782178324) (lf 6510338139) (lf 6510338139)) (lf 3178785)) (node (node (lf 999887088878043286) (lf 8855419025868775440412) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 15436792008) (lf 8412679173491640680512) (lf 15436792008) (lf 15436792008)) (node (lf 15504007335) (lf 828755801064947750) (lf 15504007335) (lf 15504007335)) (lf 3359063)))) (node (node (node (node (lf 548883) (lf 3408225) (lf 548883) (lf 548883)) (node (lf 15101075617) (lf 1035922479140667432) (lf 15101075617) (lf 15101075617)) (node (lf 114912455598217) (lf 7896161336625625464904) (lf 114912455598217) (lf 114912455598217)) (node (lf 8120999977) (lf 936859785516154954) (lf 8120999977) (lf 8120999977))) (node (node (lf 702640716170477700) (lf 131948911853575) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 24741897609229) (lf 1117012562409111592) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 8855473103149164445786) (lf 14698569875) (lf 14698569875)) (lf 1153054011731607728)) (node (node (lf 10182981046450943836164) (lf 981890281211904064) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1499315) (lf 963870381587251254) (lf 1499315) (lf 1499315)) (node (lf 136904298930377) (lf 5682272791614206427148) (lf 136904298930377) (lf 136904298930377)) (lf 3252619)) (node (node (lf 8043492070650799079562) (lf 85767007567900) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1597507) (lf 116553870311482) (lf 1597507) (lf 1597507)) (node (lf 12986944728738600517712) (lf 6272613645666841002010) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3178801))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1409359877) (lf 1409359877)) (node (lf 1351717) (lf 5100748840) (lf 1351717) (lf 1351717)) (node (lf 59928551661581) (lf 1008922871206674508) (lf 59928551661581) (lf 59928551661581)) (lf 15235375275)) (node (node (lf 1302673) (lf 1026915279751708683) (lf 1302673) (lf 1302673)) (node (lf 130304007577741) (lf 8412535047308448284716) (lf 130304007577741) (lf 130304007577741)) (node (lf 990909030104334484) (lf 936825696159399948) (lf 990909030104334484) (lf 990909030104334484)) (lf 958549)) (node (node (lf 14295408773) (lf 1035937872303685643) (lf 14295408773) (lf 14295408773)) (node (lf 101717107957911) (lf 9150449851752004452406) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066907) (lf 7969732107153134878732) (lf 122610245066907) (lf 122610245066907)) (lf 3293453)) (node (node (lf 121506840682651) (lf 8412535038512355262492) (lf 121506840682651) (lf 121506840682651)) (node (lf 55530505183301) (lf 1117015860944044090) (lf 55530505183301) (lf 55530505183301)) (node (lf 8302034753247350751392) (lf 936849887898239002) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3522881))) (node (node (node (lf 13221666949) (lf 3383707) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 1035933474257109032) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 62127843418185) (lf 1117018059967332428) (lf 62127843418185) (lf 62127843418185)) (lf 16175177957)) (node (node (lf 5436219409) (lf 1026920777309929483) (lf 5436219409) (lf 5436219409)) (node (lf 909359) (lf 8412580083304722071596) (lf 909359) (lf 909359)) (node (lf 14967038103) (lf 6272523563778688778248) (lf 14967038103) (lf 14967038103)) (lf 1117028512710705334)) (node (node (lf 12416376981) (lf 1117009265149542484) (lf 12416376981) (lf 12416376981)) (node (lf 16711622839) (lf 8412679167994082541622) (lf 16711622839) (lf 16711622839)) (node (lf 6241820749) (lf 8781559983183671934988) (lf 6241820749) (lf 6241820749)) (lf 3293463)) (node (node (lf 2080595991) (lf 954848888547278876) (lf 2080595991) (lf 2080595991)) (node (lf 954873085387358340) (lf 1008911876090331200) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 6778560549) (lf 8781442900588476366880) (lf 6778560549) (lf 6778560549)) (lf 3490125))) (node (node (node (lf 221195) (lf 1116978477548142603) (lf 221195) (lf 221195)) (node (lf 3288670245) (lf 136347495530536) (lf 3288670245) (lf 3288670245)) (node (lf 131956429430928) (lf 9150611997831264501844) (lf 131956429430928) (lf 131956429430928)) (lf 7584211025)) (node (node (lf 3422740499) (lf 119852807700491) (lf 3422740499) (lf 3422740499)) (node (lf 91880723694654925561987088) (lf 8855401020266358947884) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 12691900407449987498056) (lf 7969930263337716285448) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 2105565)) (node (node (lf 14564139145) (lf 1035953267949748324) (lf 14564139145) (lf 14564139145)) (node (lf 532535) (lf 9150666024534118629430) (lf 532535) (lf 532535)) (node (lf 105784551419033653416149022) (lf 936849887495585812) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3326241)) (node (node (lf 53328528777233) (lf 8486529180390187106332) (lf 53328528777233) (lf 53328528777233)) (node (lf 5436416069) (lf 8265123235300205346880) (lf 5436416069) (lf 5436416069)) (node (lf 16577781927) (lf 936849888703545382) (lf 16577781927) (lf 16577781927)) (lf 3178841)))) (node (node (node (node (lf 1204357) (lf 3457381) (lf 1204357) (lf 1204357)) (node (lf 2885984291) (lf 864791188308672552) (lf 2885984291) (lf 2885984291)) (node (lf 1663051) (lf 8043744296414825070664) (lf 1663051) (lf 1663051)) (node (lf 7583899689) (lf 999917876880851032) (lf 7583899689) (lf 7583899689))) (node (node (lf 139275) (lf 136348770959400) (lf 139275) (lf 139275)) (node (lf 90671650296583557193433100) (lf 1117015860944044072) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 48933972254741) (lf 9150612004428334268512) (lf 48933972254741) (lf 48933972254741)) (lf 811091)) (node (node (lf 14295408787) (lf 1026926277485690944) (lf 14295408787) (lf 14295408787)) (node (lf 12282388627) (lf 1035927976698921014) (lf 12282388627) (lf 12282388627)) (node (lf 9150593986187843240136) (lf 6125012663782550487052) (lf 9150593986187843240136) (lf 9150593986187843240136)) (lf 3350935)) (node (node (lf 18143888236565) (lf 1026906483658653724) (lf 18143888236565) (lf 18143888236565)) (node (lf 1614019) (lf 963886874261880890) (lf 1614019) (lf 1614019)) (node (lf 123710025212113) (lf 6494019610548032061466) (lf 123710025212113) (lf 123710025212113)) (lf 3309873))) (node (node (node (lf 2483134469) (lf 3449251) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565667) (lf 123151745237032) (lf 125905692565667) (lf 125905692565667)) (node (lf 100344827939107644646129676) (lf 1008923970718318668) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 129757540335786)) (node (node (lf 1433759) (lf 100064886734902) (lf 1433759) (lf 1433759)) (node (lf 1062944631225090188) (lf 94563100737580) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12618104422856315822162) (lf 936831193717538838) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 8121147479)) (node (node (lf 10256777044238822162438) (lf 119852807847947) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 100617327796375) (lf 8486403093894271664182) (lf 100617327796375) (lf 100617327796375)) (node (lf 999920078253867162) (lf 828755799320117260) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244303)) (node (node (lf 121506840682637) (lf 963856087936090140) (lf 121506840682637) (lf 121506840682637)) (node (lf 97926090784102505085681668) (lf 1117019159478976570) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9445746396616225063072) (lf 7674755346455666966554) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3227973))) (node (node (node (lf 319495) (lf 3506559) (lf 319495) (lf 319495)) (node (lf 100067236438178) (lf 1008916274136809512) (lf 100067236438178) (lf 100067236438178)) (node (lf 101553310987325458780586000) (lf 8265105231896812109908) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 7584211047)) (node (node (lf 14026940557) (lf 1080963973643681803) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 8486403088396713525292) (lf 11745452199) (lf 11745452199)) (node (lf 53332287348821) (lf 7453178234893030866952) (lf 53332287348821) (lf 53332287348821)) (lf 141303956299961)) (node (node (lf 14563942551) (lf 1117010363385823243) (lf 14563942551) (lf 14563942551)) (node (lf 16711688377) (lf 8486484158687564480566) (lf 16711688377) (lf 16711688377)) (node (lf 14832853205) (lf 8781623033578455236620) (lf 14832853205) (lf 14832853205)) (lf 3244315)) (node (node (lf 6375596055) (lf 1116978477548535836) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276696404100) (lf 7896161332227578953792) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 129757741859012) (lf 7969930276531855818784) (lf 129757741859012) (lf 129757741859012)) (lf 3244369))) (node (node (node (lf 1269899) (lf 100064886702120) (lf 1269899) (lf 1269899)) (node (lf 32438613270563) (lf 1035944469373550632) (lf 32438613270563) (lf 32438613270563)) (node (lf 6107603027) (lf 8486511197877514797142) (lf 6107603027) (lf 6107603027)) (lf 7583965233)) (node (node (lf 12013707411) (lf 126450682773515) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607919) (lf 9150566939844758159404) (lf 132504104607919) (lf 132504104607919)) (node (lf 136903762043093) (lf 5903624713299868942348) (lf 136903762043093) (lf 136903762043093)) (lf 210014640652382)) (node (node (lf 972878684649324680) (lf 1117018061242564708) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 450607) (lf 963875879145439290) (lf 450607) (lf 450607)) (node (lf 122610245099679) (lf 8781623037976501747732) (lf 122610245099679) (lf 122610245099679)) (lf 3227943)) (node (node (lf 87046201075363972919820304) (lf 9150620974244193681436) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4899512329) (lf 9150566950839874437184) (lf 4899512329) (lf 4899512329)) (node (lf 6913040457) (lf 936849888971980842) (lf 6913040457) (lf 6913040457)) (lf 3359067))))) (node (node (node (node (node (lf 155653) (lf 3539291) (lf 155653) (lf 155653)) (node (lf 123708011454623) (lf 900814488306286632) (lf 123708011454623) (lf 123708011454623)) (node (lf 14027399365) (lf 8855473088855513284672) (lf 14027399365) (lf 14027399365)) (node (lf 8121016393) (lf 972878686393663536) (lf 8121016393) (lf 8121016393))) (node (node (lf 42334217805837) (lf 117653515862027) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745468587) (lf 1035945568885194792) (lf 11745468587) (lf 11745468587)) (node (lf 14698586323) (lf 9150611998930776129622) (lf 14698586323) (lf 14698586323)) (lf 132507191877809)) (node (node (lf 12013756563) (lf 900825483422728199) (lf 12013756563) (lf 12013756563)) (node (lf 864788446912544912) (lf 8855473077860397006892) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564384969) (lf 828743704692031500) (lf 14564384969) (lf 14564384969)) (lf 17248952513)) (node (node (lf 85231410240267290920763402) (lf 1117024657037197323) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115288670369) (lf 1080969471201902650) (lf 106115288670369) (lf 106115288670369)) (node (lf 122610177982622) (lf 828759098526138390) (lf 122610177982622) (lf 122610177982622)) (lf 3195179))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 15235063971) (lf 1008906378532012072) (lf 15235063971) (lf 15235063971)) (node (lf 12175256455500754599946) (lf 8486529204579442917448) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13282196226605524254760) (lf 8781623064364780814404) (lf 13282196226605524254760) (lf 13282196226605524254760))) (node (node (lf 385035) (lf 900814488306286603) (lf 385035) (lf 385035)) (node (lf 90673421238059478307602444) (lf 1117019159478976552) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 117112149942421) (lf 9150666049822886068324) (lf 117112149942421) (lf 117112149942421)) (lf 2023603)) (node (node (lf 1286293) (lf 1116998270033264704) (lf 1286293) (lf 1286293)) (node (lf 101167016476820) (lf 7822284278442500816950) (lf 101167016476820) (lf 101167016476820)) (node (lf 12765570287955624935450) (lf 7674539165976971395084) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3260681)) (node (node (lf 33537319477261) (lf 774704901707366428) (lf 33537319477261) (lf 33537319477261)) (node (lf 1728707) (lf 1117010363385823290) (lf 1728707) (lf 1728707)) (node (lf 141302345490593) (lf 8191120065332397817882) (lf 141302345490593) (lf 141302345490593)) (lf 3244351))) (node (node (node (lf 10000343173) (lf 3391869) (lf 10000343173) (lf 10000343173)) (node (lf 15369281669) (lf 900825483422728232) (lf 15369281669) (lf 15369281669)) (node (lf 6375989323) (lf 1080983764853276748) (lf 6375989323) (lf 6375989323)) (lf 7584194605)) (node (node (lf 3288473613) (lf 100064886882358) (lf 3288473613) (lf 3288473613)) (node (lf 401455) (lf 1035922479140782124) (lf 401455) (lf 401455)) (node (lf 14967054551) (lf 999887086058979360) (lf 14967054551) (lf 14967054551)) (lf 7986667575)) (node (node (lf 14429708439) (lf 981901273039798279) (lf 14429708439) (lf 14429708439)) (node (lf 1107986675685179542) (lf 1035927976699068470) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 6510321755) (lf 8781442889593360089100) (lf 6510321755) (lf 6510321755)) (lf 3195157)) (node (node (lf 990878240020267148) (lf 7896071240443822080028) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125907571876035) (lf 8265042170506912530496) (lf 125907571876035) (lf 125907571876035)) (node (lf 1892579) (lf 8781623041275036631066) (lf 1892579) (lf 1892579)) (lf 3244363))) (node (node (node (lf 9740205152082650513412) (lf 85771235573788) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26940786663461) (lf 116553870311464) (lf 26940786663461) (lf 26940786663461)) (node (lf 132506252353737) (lf 9150566961834990714964) (lf 132506252353737) (lf 132506252353737)) (lf 16175194287)) (node (node (lf 14027071633) (lf 105562444922938) (lf 14027071633) (lf 14027071633)) (node (lf 35737416622125) (lf 1035922479140929580) (lf 35737416622125) (lf 35737416622125)) (node (lf 66526426882121) (lf 6494001586253917896712) (lf 66526426882121) (lf 66526426882121)) (lf 136905708208312)) (node (node (lf 14563942549) (lf 1117012562409111563) (lf 14563942549) (lf 14563942549)) (node (lf 4094124061) (lf 8855446061760190873654) (lf 4094124061) (lf 4094124061)) (node (lf 1008927827197329564) (lf 7453178241490100633620) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3473693)) (node (node (lf 10671579287) (lf 8265123215508996046876) (lf 10671579287) (lf 10671579287)) (node (lf 14362935490) (lf 9150539929242110165056) (lf 14362935490) (lf 14362935490)) (node (lf 1892455) (lf 828753601907441700) (lf 1892455) (lf 1892455)) (lf 3391829)))) (node (node (node (node (lf 155659) (lf 3277151) (lf 155659) (lf 155659)) (node (lf 123708011454621) (lf 981879282806915112) (lf 123708011454621) (lf 123708011454621)) (node (lf 14027399305) (lf 1035937872303718472) (lf 14027399305) (lf 14027399305)) (node (lf 7584129097) (lf 8191327243009885143088) (lf 7584129097) (lf 7584129097))) (node (node (lf 95118293082253) (lf 125353654517800) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 1026940568519524392) (lf 1417261) (lf 1417261)) (node (lf 14430134467) (lf 8486529214475047567450) (lf 14430134467) (lf 14430134467)) (lf 1153054011731837104)) (node (node (lf 46731190509587) (lf 963875879145439243) (lf 46731190509587) (lf 46731190509587)) (node (lf 1080969475564880016) (lf 900819985864540214) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 136903762026697) (lf 7969660049559096819724) (lf 136903762026697) (lf 136903762026697)) (lf 3195139)) (node (node (lf 120407060603027) (lf 85765799608348) (lf 120407060603027) (lf 120407060603027)) (node (lf 140750441873584) (lf 1026930672914726970) (lf 140750441873584) (lf 140750441873584)) (node (lf 53332690018337) (lf 8191291199919214952470) (lf 53332690018337) (lf 53332690018337)) (lf 3457325))) (node (node (node (lf 873787397950750852) (lf 3457393) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 12013887651) (lf 1116992771199516712) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 9150620998433449492552) (lf 44535388921869) (lf 44535388921869)) (lf 16040878283)) (node (node (lf 647215) (lf 963864884028997643) (lf 647215) (lf 647215)) (node (lf 130303739125901) (lf 819749695282135084) (lf 130303739125901) (lf 130303739125901)) (node (lf 990910679573217476) (lf 720652914045222924) (lf 990910679573217476) (lf 990910679573217476)) (lf 135255098540210)) (node (node (lf 1745045) (lf 963880277192015879) (lf 1745045) (lf 1745045)) (node (lf 3691405335) (lf 8412580088802280210486) (lf 3691405335) (lf 3691405335)) (node (lf 121510733439179) (lf 7453205258689818394636) (lf 121510733439179) (lf 121510733439179)) (lf 3195149)) (node (node (lf 85837127663781805736230924) (lf 819740897981153308) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 1026943867054456890) (lf 1613893) (lf 1613893)) (node (lf 123709622460577) (lf 7969786158045244817434) (lf 123709622460577) (lf 123709622460577)) (lf 3440961))) (node (node (node (lf 11074117765) (lf 3506557) (lf 11074117765) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 981890277923356712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 53331750412365) (lf 1117015860944044108) (lf 53331750412365) (lf 53331750412365)) (lf 1974509)) (node (node (lf 5435957257) (lf 981884783653765174) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 7896071249239915102252) (lf 7449468971) (lf 7449468971)) (node (lf 14967038163) (lf 1071978764957499486) (lf 14967038163) (lf 14967038163)) (lf 16577781975)) (node (node (lf 963870386419851410) (lf 1035944469373550603) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16711622839) (lf 8486457137089800208438) (lf 16711622839) (lf 16711622839)) (node (lf 6510321749) (lf 7969876222341210996748) (lf 6510321749) (lf 6510321749)) (lf 3211543)) (node (node (lf 2214846487) (lf 9150449837458353291292) (lf 2214846487) (lf 2214846487)) (node (lf 125907571875973) (lf 954868679756578880) (lf 125907571875973) (lf 125907571875973)) (node (lf 1859747) (lf 7969759139746015428640) (lf 1859747) (lf 1859747)) (lf 3391821))) (node (node (node (lf 109960827576452) (lf 1008892087766876188) (lf 109960827576452) (lf 109960827576452)) (node (lf 3288670247) (lf 125351037075496) (lf 3288670247) (lf 3288670247)) (node (lf 131956429430984) (lf 9150593983432754987092) (lf 131956429430984) (lf 131956429430984)) (lf 1974385)) (node (node (lf 1543675923) (lf 116553870163979) (lf 1543675923) (lf 1543675923)) (node (lf 62125695672361) (lf 9150539918246993887276) (lf 62125695672361) (lf 62125695672361)) (node (lf 66526963769417) (lf 936849886690279432) (lf 66526963769417) (lf 66526963769417)) (lf 761917)) (node (node (lf 12416458889) (lf 1117015860944044043) (lf 12416458889) (lf 12416458889)) (node (lf 4362559543) (lf 9150611981338590085174) (lf 4362559543) (lf 4362559543)) (node (lf 6510338135) (lf 7969714097152671875092) (lf 6510338135) (lf 6510338135)) (lf 3211553)) (node (node (lf 1318945) (lf 9150566931048665137180) (lf 1318945) (lf 1318945)) (node (lf 15436792002) (lf 8486466149786613104704) (lf 15436792002) (lf 15436792002)) (node (lf 16577847527) (lf 828759099599880230) (lf 16577847527) (lf 16577847527)) (lf 3408215)))) (node (node (node (node (lf 548899) (lf 3440993) (lf 548899) (lf 548899)) (node (lf 8265006124671624773776) (lf 1080958476085461032) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 119310502109321) (lf 8265096218100487585864) (lf 119310502109321) (lf 119310502109321)) (node (lf 6778593321) (lf 972891881070067792) (lf 6778593321) (lf 6778593321))) (node (node (lf 774698310208405636) (lf 131948911853579) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 59926403964965) (lf 1026943867054456872) (lf 59926403964965) (lf 59926403964965)) (node (lf 8043744303020015894674) (lf 9150666044325327929434) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1153054011597390000)) (node (node (lf 1243039678052057092) (lf 1008911876090232839) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1466531) (lf 981884780365168694) (lf 1466531) (lf 1466531)) (node (lf 15101272265) (lf 7453160222693544607756) (lf 15101272265) (lf 15101272265)) (lf 3260675)) (node (node (lf 981870491076804746) (lf 954848888546983964) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 5033730115) (lf 123151745384506) (lf 5033730115) (lf 5033730115)) (node (lf 12986944728738600517664) (lf 828750302701420570) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211569))) (node (node (node (lf 2483101701) (lf 3375481) (lf 2483101701) (lf 2483101701)) (node (lf 55528357437477) (lf 116553870164008) (lf 55528357437477) (lf 55528357437477)) (node (lf 100344827939109294114947140) (lf 1026937269984591948) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 130857723248842)) (node (node (lf 1433745) (lf 1035922479140667403) (lf 1433745) (lf 1433745)) (node (lf 792728653582860428) (lf 8486322023603420708908) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 990910679573102740) (lf 999876090942701580) (lf 990910679573102740) (lf 990910679573102740)) (lf 2023543)) (node (node (lf 1237015) (lf 1035937874786959432) (lf 1237015) (lf 1237015)) (node (lf 101717107859607) (lf 7822320307239519846454) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245001371) (lf 6494001588452941152268) (lf 122610245001371) (lf 122610245001371)) (lf 3326221)) (node (node (lf 86322065875085) (lf 8486322014807327686684) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 1035953265466703930) (lf 55531042054213) (lf 55531042054213)) (node (lf 9445746397716005191840) (lf 972878684917268506) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3547567))) (node (node (node (lf 13221798021) (lf 3408255) (lf 13221798021) (lf 13221798021)) (node (lf 100617059360931) (lf 1080969471201902632) (lf 100617059360931) (lf 100617059360931)) (node (lf 62128917192781) (lf 1080990361923141708) (lf 62128917192781) (lf 62128917192781)) (lf 16175177901)) (node (node (lf 9731940489) (lf 1026920779927552054) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 8486367059599694495788) (lf 11879702699) (lf 11879702699)) (node (lf 16577650839) (lf 6493884492663606050824) (lf 16577650839) (lf 16577650839)) (lf 2039929)) (node (node (lf 14563860629) (lf 1008923973604081750) (lf 14563860629) (lf 14563860629)) (node (lf 1581241) (lf 9150548930943806783542) (lf 1581241) (lf 1581241)) (node (lf 6241820701) (lf 7969930265536739541004) (lf 6241820701) (lf 6241820701)) (lf 3326231)) (node (node (lf 253979) (lf 981870486714155036) (lf 253979) (lf 253979)) (node (lf 1026930679425286276) (lf 1026926274868248640) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 107598678076771388835266596) (lf 936849888300892192) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539277))) (node (node (node (lf 352267) (lf 1116978478823964700) (lf 352267) (lf 352267)) (node (lf 2751766537) (lf 963886874261880872) (lf 2751766537) (lf 2751766537)) (node (lf 1080987069898621072) (lf 8855473099850629562452) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 7584210993)) (node (node (lf 5570224147) (lf 123154631229498) (lf 5570224147) (lf 5570224147)) (node (lf 91882494582086001678942224) (lf 8412697176895033917484) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 12691900407449987481672) (lf 8191291192222633558024) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 1941725)) (node (node (lf 828750302433935496) (lf 1080989262411497483) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 532511) (lf 900825483422728250) (lf 532511) (lf 532511)) (node (lf 123710025195735) (lf 972878684514615316) (lf 123710025195735) (lf 123710025195735)) (lf 3195173)) (node (node (lf 53330676293661) (lf 8855464061865049227292) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120437257) (lf 8412697187890150195264) (lf 44535120437257) (lf 44535120437257)) (node (lf 1108016365720846502) (lf 972878685722574886) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3227993)))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 1335429) (lf 1335429)) (node (lf 2886000675) (lf 900819985864507432) (lf 2886000675) (lf 2886000675)) (node (lf 50033081294923) (lf 8265105225299742343240) (lf 50033081294923) (lf 50033081294923)) (node (lf 8120770601) (lf 7969903274725300846660) (lf 8120770601) (lf 8120770601))) (node (node (lf 253969) (lf 819749693805658123) (lf 253969) (lf 253969)) (node (lf 90673421238059478307651620) (lf 1035953265466703912) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 102762974726248130400632900) (lf 8855473106447699329120) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 679987)) (node (node (lf 10537312403) (lf 1035933474257109003) (lf 10537312403) (lf 10537312403)) (node (lf 12416606373) (lf 1080963973643714614) (lf 12416606373) (lf 12416606373)) (node (lf 1794139) (lf 6272586616372495335436) (lf 1794139) (lf 1794139)) (lf 3482023)) (node (node (lf 18143888236557) (lf 1035913683047612444) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 1008922871206674490) (lf 13624713411) (lf 13624713411)) (node (lf 123710025179345) (lf 828755800259641370) (lf 123710025179345) (lf 123710025179345)) (lf 3326257))) (node (node (node (lf 4630618117) (lf 3506553) (lf 4630618117) (lf 4630618117)) (node (lf 15369281699) (lf 125351036928040) (lf 15369281699) (lf 15369281699)) (node (lf 100344827939109294114897932) (lf 1035945568885194828) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 130857051963562)) (node (node (lf 95668115996810) (lf 864791188308672523) (lf 95668115996810) (lf 95668115996810)) (node (lf 1062946280693858444) (lf 954857684640153644) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511432038939215151126) (lf 936833392740794394) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 8121147447)) (node (node (lf 10256777044239291965446) (lf 126450682920971) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 828762948696850582) (lf 9150485880549023481910) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 999920078253801626) (lf 7231889365801174908940) (lf 999920078253801626) (lf 999920078253801626)) (lf 3260687)) (node (node (lf 121506572181645) (lf 981870486714007580) (lf 121506572181645) (lf 121506572181645)) (node (lf 97926681079912863791333380) (lf 1117024657037197370) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504023779) (lf 7969903251635556663322) (lf 15504023779) (lf 15504023779)) (lf 3260741))) (node (node (node (lf 1122313) (lf 100064886702087) (lf 1122313) (lf 1122313)) (node (lf 126455515504802) (lf 1026930672914726952) (lf 126455515504802) (lf 126455515504802)) (node (lf 101553901283135817486237712) (lf 8412679184486756958292) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 7584211023)) (node (node (lf 10805715081) (lf 1080963975456096310) (lf 10805715081) (lf 10805715081)) (node (lf 16040452267) (lf 954857684640301100) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603593) (lf 8191047997842755108872) (lf 48934106603593) (lf 48934106603593)) (lf 141303956054201)) (node (node (lf 12416376969) (lf 1117010364661170262) (lf 12416376969) (lf 12416376969)) (node (lf 3959775259) (lf 8855419040162426601526) (lf 3959775259) (lf 3959775259)) (node (lf 14832853149) (lf 8781650055176219508748) (lf 14832853149) (lf 14832853149)) (lf 3277083)) (node (node (lf 778271) (lf 8265096193911231774748) (lf 778271) (lf 778271)) (node (lf 14430052547) (lf 8265096213702441074752) (lf 14430052547) (lf 14430052547)) (node (lf 129757741858980) (lf 8781587015776552484896) (lf 129757741858980) (lf 129757741858980)) (lf 3260753))) (node (node (node (lf 1400971) (lf 9328607272) (lf 1400971) (lf 1400971)) (node (lf 90067113590792198824411146) (lf 1080980466318344232) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107619411) (lf 8855446079352376918102) (lf 6107619411) (lf 6107619411)) (lf 13577312605488510795824)) (node (node (lf 14161191059) (lf 131948912001035) (lf 14161191059) (lf 14161191059)) (node (lf 106114751766673) (lf 8412724198492798189612) (lf 106114751766673) (lf 106114751766673)) (node (lf 14564384981) (lf 6051198665889813790732) (lf 14564384981) (lf 14564384981)) (lf 17249018097)) (node (node (lf 972878685320429704) (lf 1080990361923141643) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 11732417493144888000542) (lf 981890277923356730) (lf 11732417493144888000542) (lf 11732417493144888000542)) (node (lf 123160269373654) (lf 5903651740395191353366) (lf 123160269373654) (lf 123160269373654)) (lf 3260711)) (node (node (lf 10625756967207516225552) (lf 9150666010240467468316) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5973352521) (lf 9150593972437638709312) (lf 5973352521) (lf 5973352521)) (node (lf 6913040425) (lf 972878685991010346) (lf 6913040425) (lf 6913040425)) (lf 3391835))))) (node (node (node (node (node (lf 286725) (lf 3162463) (lf 286725) (lf 286725)) (node (lf 10805813393) (lf 94563100622888) (lf 10805813393) (lf 10805813393)) (node (lf 14564270277) (lf 9150620994035402981440) (lf 14564270277) (lf 14564270277)) (node (lf 8121016361) (lf 7674728336952530599984) (lf 8121016361) (lf 8121016361))) (node (node (lf 80999653353768227677749252) (lf 119852807553035) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611234467) (lf 1080981565829988392) (lf 11611234467) (lf 11611234467)) (node (lf 14295916739) (lf 8855473100950141190230) (lf 14295916739) (lf 14295916739)) (lf 132507057660081)) (node (node (lf 14161240211) (lf 900825483422728203) (lf 14161240211) (lf 14161240211)) (node (lf 1080969475564880044) (lf 9150620983040286703660) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16711885015) (lf 7231790286609372577804) (lf 16711885015) (lf 16711885015)) (lf 17248821441)) (node (node (lf 85232590831888008332066826) (lf 1117024658312331376) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 141300197695649) (lf 1116998268757737530) (lf 141300197695649) (lf 141300197695649)) (node (lf 1843297) (lf 936849887629803542) (lf 1843297) (lf 1843297)) (lf 3244331))) (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 1026920777309929512) (lf 11476983971) (lf 11476983971)) (node (lf 14698504387) (lf 8855464086054305038408) (lf 14698504387) (lf 14698504387)) (node (lf 16040960227) (lf 7969930299621600002122) (lf 16040960227) (lf 16040960227))) (node (node (lf 647179) (lf 94563100622859) (lf 647179) (lf 647179)) (node (lf 97318390292645) (lf 1117024657037197352) (lf 97318390292645) (lf 97318390292645)) (node (lf 121510599237829) (lf 9150666050922397696102) (lf 121510599237829) (lf 121510599237829)) (lf 1859795)) (node (node (lf 14295474325) (lf 109956263641099) (lf 14295474325) (lf 14295474325)) (node (lf 11946721428) (lf 7896071254737473241142) (lf 11946721428) (lf 11946721428)) (node (lf 12765561280206010400794) (lf 7969687071156861091852) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3293449)) (node (node (lf 85837127663781805736280084) (lf 7084324429206577840156) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1859779) (lf 1026940568519524410) (lf 1859779) (lf 1859779)) (node (lf 123709890961617) (lf 8781415875692177211418) (lf 123709890961617) (lf 123709890961617)) (lf 3309887))) (node (node (node (lf 11074084997) (lf 3416479) (lf 11074084997) (lf 11074084997)) (node (lf 1026915284114751620) (lf 105558217064488) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 1117012562409111628) (lf 7449731147) (lf 7449731147)) (lf 7315693645)) (node (node (lf 5435957261) (lf 954863185889493046) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 1116987273641410604) (lf 7449485359) (lf 7449485359)) (node (lf 135804653084887) (lf 101166210785318) (lf 135804653084887) (lf 135804653084887)) (lf 16712130791)) (node (node (lf 14429905047) (lf 981901273039798283) (lf 14429905047) (lf 14429905047)) (node (lf 1107986125593821334) (lf 1116992771199696950) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6241869909) (lf 909828289194442764) (lf 6241869909) (lf 6241869909)) (lf 3227925)) (node (node (lf 990879889489035404) (lf 8043645193033766928412) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 125908377182403) (lf 8412616123096857378880) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 8781650062872800903194) (lf 15504007363) (lf 15504007363)) (lf 3260747))) (node (node (node (lf 9740205152083120300038) (lf 864776894657298443) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 22542605918217) (lf 117653516156968) (lf 22542605918217) (lf 22542605918217)) (node (lf 123709085524113) (lf 8412724220483030745172) (lf 123709085524113) (lf 123709085524113)) (lf 132507192058031)) (node (node (lf 14027202705) (lf 109955995090955) (lf 14027202705) (lf 14027202705)) (node (lf 35737416622121) (lf 1080958476085723180) (lf 35737416622121) (lf 35737416622121)) (node (lf 53332287332425) (lf 828753600028393480) (lf 53332287332425) (lf 53332287332425)) (lf 140754200232120)) (node (node (lf 12416360585) (lf 1117012563684425818) (lf 12416360585) (lf 12416360585)) (node (lf 4362575917) (lf 9150593966940080570422) (lf 4362575917) (lf 4362575917)) (node (lf 1826911) (lf 7674539170375017906196) (lf 1826911) (lf 1826911)) (lf 3490077)) (node (node (lf 14966579355) (lf 8412697168098940895260) (lf 14966579355) (lf 14966579355)) (node (lf 15436677314) (lf 8043744292016778559552) (lf 15436677314) (lf 15436677314)) (node (lf 7449927719) (lf 828759099465662500) (lf 7449927719) (lf 7449927719)) (lf 3424597)))) (node (node (node (node (lf 286731) (lf 3318163) (lf 286731) (lf 286731)) (node (lf 12953329809) (lf 1008900880973791272) (lf 12953329809) (lf 12953329809)) (node (lf 14564270217) (lf 1080973869248512072) (lf 14564270217) (lf 14564270217)) (node (lf 7584129065) (lf 8781623053369664536624) (lf 7584129065) (lf 7584129065))) (node (node (lf 95118293049477) (lf 126450682626059) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131685) (lf 1035947767908483112) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430134419) (lf 8855464095949909688410) (lf 14430134419) (lf 14430134419)) (lf 1085498367919390896)) (node (node (lf 46731190509573) (lf 981890277923356679) (lf 46731190509573) (lf 46731190509573)) (node (lf 1080969475564863632) (lf 100060658876470) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14564368585) (lf 8191020978444014092300) (lf 14564368585) (lf 14564368585)) (lf 3219847)) (node (node (lf 120407194820755) (lf 864776894657396764) (lf 120407194820755) (lf 120407194820755)) (node (lf 140750441873568) (lf 1080973869248479290) (lf 140750441873568) (lf 140750441873568)) (node (lf 53332689952801) (lf 8191327228716233981974) (lf 53332689952801) (lf 53332689952801)) (lf 3506477))) (node (node (node (lf 1089541) (lf 3482023) (lf 1089541) (lf 1089541)) (node (lf 15235113123) (lf 105557411708968) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 9150666034429723279432) (lf 42336231399437) (lf 42336231399437)) (lf 16040878251)) (node (node (lf 81605370723245044590002182) (lf 981879282806915083) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 97318390243469) (lf 8043600165833586163756) (lf 97318390243469) (lf 97318390243469)) (node (lf 990910679573217428) (lf 792710508083281932) (lf 990910679573217428) (lf 990910679573217428)) (lf 991349)) (node (node (lf 10537312389) (lf 1008916274136809479) (lf 10537312389) (lf 10537312389)) (node (lf 3691307031) (lf 8486367065097252634678) (lf 3691307031) (lf 3691307031)) (node (lf 121510733373595) (lf 7969714092754625363980) (lf 121510733373595) (lf 121510733373595)) (lf 3244301)) (node (node (lf 88521223397525) (lf 7084369465202851627036) (lf 88521223397525) (lf 88521223397525)) (node (lf 42336097181763) (lf 1035951066443415610) (lf 42336097181763) (lf 42336097181763)) (node (lf 141302345375905) (lf 8191147086930162090010) (lf 141302345375905) (lf 141302345375905)) (lf 3473729))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 1008911876090232872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 62128917192783) (lf 1035953265466703948) (lf 62128917192783) (lf 62128917192783)) (lf 1941733)) (node (node (lf 3288604689) (lf 1008906378532012043) (lf 3288604689) (lf 3288604689)) (node (lf 385063) (lf 8043645201829859950636) (lf 385063) (lf 385063)) (node (lf 14430134423) (lf 5460866824533992112136) (lf 14430134423) (lf 14430134423)) (lf 16577781943)) (node (node (lf 10805764245) (lf 1080980466318344203) (lf 10805764245) (lf 10805764245)) (node (lf 12953526455) (lf 9150539923744552026166) (lf 12953526455) (lf 12953526455)) (node (lf 6510321741) (lf 7969903243938975268876) (lf 6510321741) (lf 6510321741)) (lf 3227927)) (node (node (lf 270367) (lf 900805692481929244) (lf 270367) (lf 270367)) (node (lf 125908377182341) (lf 963875879145537600) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876069) (lf 7674638256163890004000) (lf 1876069) (lf 1876069)) (lf 3440973))) (node (node (node (lf 1138699) (lf 1035913683047514123) (lf 1138699) (lf 1138699)) (node (lf 2751782921) (lf 126450682921000) (lf 2751782921) (lf 2751782921)) (node (lf 123159329702032) (lf 8486529211176512684116) (lf 123159329702032) (lf 123159329702032)) (lf 7584211053)) (node (node (lf 1812111379) (lf 116557561364538) (lf 1812111379) (lf 1812111379)) (node (lf 62126769446957) (lf 8412679162496524402732) (lf 62126769446957) (lf 62126769446957)) (node (lf 12691792317210438565960) (lf 7674728314962298044424) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 1711431637323710524)) (node (node (lf 14563942537) (lf 1117015862219309152) (lf 14563942537) (lf 14563942537)) (node (lf 532539) (lf 8855473083357955145782) (lf 532539) (lf 532539)) (node (lf 6376087639) (lf 828753600833699860) (lf 6376087639) (lf 6376087639)) (lf 3244321)) (node (node (lf 35736342749213) (lf 8412724189696705167388) (lf 35736342749213) (lf 35736342749213)) (node (lf 1646665) (lf 8855401031261475225664) (lf 1646665) (lf 1646665)) (node (lf 135805726941351) (lf 882806693175001126) (lf 135805726941351) (lf 135805726941351)) (lf 3424599)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 1116987273641295912) (lf 1335331) (lf 1335331)) (node (lf 119311039013001) (lf 8412670170690432434248) (lf 119311039013001) (lf 119311039013001)) (node (lf 8121098313) (lf 999913478834339920) (lf 8121098313) (lf 8121098313))) (node (node (lf 774704907479523466) (lf 131950724382760) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941055082509) (lf 1035951066443415592) (lf 26941055082509) (lf 26941055082509)) (node (lf 1744981) (lf 8486529217773582450784) (lf 1744981) (lf 1744981)) (lf 958515)) (node (node (lf 1243039678521843716) (lf 1008911876090232843) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1466515) (lf 1008906378532044854) (lf 1466515) (lf 1466515)) (node (lf 16711950553) (lf 7674521151578461880332) (lf 16711950553) (lf 16711950553)) (lf 3285391)) (node (node (lf 981871590588432522) (lf 981870486713860124) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5570601027) (lf 125351037075514) (lf 5570601027) (lf 5570601027)) (node (lf 12986944728738600452128) (lf 7969714100451206758426) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3244337))) (node (node (node (lf 4630585349) (lf 3408249) (lf 4630585349) (lf 4630585349)) (node (lf 10773096719422698307588) (lf 117653516009512) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 100344237589254090412032012) (lf 1080980466318344268) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 130857723248810)) (node (node (lf 1302667) (lf 1116987273641295883) (lf 1302667) (lf 1302667)) (node (lf 1062946280693907620) (lf 9150404810258172526636) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1761367) (lf 1071933684980760588) (lf 1761367) (lf 1761367)) (lf 991351)) (node (node (lf 10256632915856606773254) (lf 1080973871060746312) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802102669479) (lf 8265042165009354391606) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 828753600296828940) (lf 120410684874907) (lf 120410684874907)) (lf 3162383)) (node (node (lf 121506572230797) (lf 9150404801462079504412) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042086981) (lf 1080989262411497530) (lf 55531042086981) (lf 55531042086981)) (node (lf 9445746397716005126304) (lf 999900282681540634) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3178821))) (node (node (node (lf 73735) (lf 3441023) (lf 73735) (lf 73735)) (node (lf 127005875298467) (lf 1116998268757737512) (lf 127005875298467) (lf 127005875298467)) (node (lf 62128917192777) (lf 1117019159478976588) (lf 62128917192777) (lf 62128917192777)) (lf 15906676909)) (node (node (lf 10805715085) (lf 1035927976698888203) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 9150449846254446313516) (lf 11879702695) (lf 11879702695)) (node (lf 9076798002144061571222) (lf 8191029983444245594120) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 1693419988264583256)) (node (node (lf 10805764233) (lf 1035945568885194763) (lf 10805764233) (lf 10805764233)) (node (lf 16711688377) (lf 8265123229802647207990) (lf 16711688377) (lf 16711688377)) (node (lf 6241755165) (lf 8191291194421656813580) (lf 6241755165) (lf 6241755165)) (lf 3162395)) (node (node (lf 6375596059) (lf 1008892084881031196) (lf 6375596059) (lf 6375596059)) (node (lf 8412670170696942895236) (lf 1035933474257207360) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 125909316706469) (lf 7674728328156437577760) (lf 125909316706469) (lf 125909316706469)) (lf 3178833))) (node (node (node (lf 614411) (lf 94560953106443) (lf 614411) (lf 614411)) (node (lf 3288670217) (lf 1008922871206674472) (lf 3288670217) (lf 3288670217)) (node (lf 1728595) (lf 9150666041026793046100) (lf 1728595) (lf 1728595)) (lf 62129856716849)) (node (node (lf 10134659219) (lf 125351036928011) (lf 10134659219) (lf 10134659219)) (node (lf 91882494649641645491159056) (lf 8486484153190006341676) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 123709622509781) (lf 5534689831825006821388) (lf 123709622509781) (lf 123709622509781)) (lf 17181802716)) (node (node (lf 972865490509791368) (lf 1080989264223535204) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 483383) (lf 105558217064506) (lf 483383) (lf 483383)) (node (lf 123710025195679) (lf 7674755343157132083220) (lf 123710025195679) (lf 123710025195679)) (lf 3162407)) (node (node (lf 10625612834976808796176) (lf 9150611967044938924060) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5973286981) (lf 8486484164185122619456) (lf 5973286981) (lf 5973286981)) (node (lf 7584145509) (lf 999900283486847014) (lf 7584145509) (lf 7584145509)) (lf 3277145)))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 11208532131) (lf 100060658843688) (lf 11208532131) (lf 11208532131)) (node (lf 50032947060803) (lf 9150548940839411433544) (lf 50032947060803) (lf 50032947060803)) (node (lf 13282160192310947151912) (lf 7969930296323065118788) (lf 13282160192310947151912) (lf 13282160192310947151912))) (node (node (lf 385041) (lf 819749699509993516) (lf 385041) (lf 385041)) (node (lf 90673421184014633310388236) (lf 1080989262411497512) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 102762974726248130400632852) (lf 9150666047623862812768) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13651122103079349665842)) (node (node (lf 117108525670547) (lf 1080969471201902603) (lf 117108525670547) (lf 117108525670547)) (node (lf 12013838485) (lf 1116992771199549494) (lf 12013838485) (lf 12013838485)) (node (lf 52232909840411) (lf 6493947545257412608012) (lf 52232909840411) (lf 52232909840411)) (lf 3178761)) (node (node (lf 15944730714125) (lf 1080949679992406044) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 1117009263874179130) (lf 14161584323) (lf 14161584323)) (node (lf 123710025179297) (lf 7231889373497756303386) (lf 123710025179297) (lf 123710025179297)) (lf 3359035))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 11611185285) (lf 126450682773544) (lf 11611185285) (lf 11611185285)) (node (lf 5436465227) (lf 1008926169741606988) (lf 5436465227) (lf 5436465227)) (lf 1941613)) (node (node (lf 1187857) (lf 864791193341919286) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 981879282807029804) (lf 1433647) (lf 1433647)) (node (lf 12618104422856248672278) (lf 999883787524096026) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 974951)) (node (node (lf 84023517546408279781031942) (lf 136347495530507) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1107986675685277862) (lf 954863182198439990) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 990912328639266970) (lf 7453250294686092181516) (lf 990912328639266970) (lf 990912328639266970)) (lf 3293455)) (node (node (lf 720662262378037388) (lf 1026906483658801180) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 97926681115941660810297348) (lf 900825483691229248) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876195) (lf 7969930273233320935450) (lf 1876195) (lf 1876195)) (lf 3342661))) (node (node (node (lf 9740061023700435124228) (lf 85764591550475) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 126456052375714) (lf 1035937872303685672) (lf 126456052375714) (lf 126456052375714)) (node (lf 101553901350691461298487312) (lf 8486466160781729382484) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 7584210991)) (node (node (lf 11879456905) (lf 1116992771199516683) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 963864884029259820) (lf 16040452263) (lf 16040452263)) (node (lf 66526426882133) (lf 6125057697579801018376) (lf 66526426882133) (lf 66526426882133)) (lf 140754200477912)) (node (node (lf 14563860617) (lf 1026940568519524363) (lf 14563860617) (lf 14563860617)) (node (lf 11584825526706189451290) (lf 9150566945342316298294) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101305045) (lf 7674521155976508391444) (lf 15101305045) (lf 15101305045)) (lf 3293467)) (node (node (lf 10805829787) (lf 8412670146501176623132) (lf 10805829787) (lf 10805829787)) (node (lf 15503794371) (lf 8412670166292385923136) (lf 15503794371) (lf 15503794371)) (node (lf 125909249589412) (lf 8191327234213792120864) (lf 125909249589412) (lf 125909249589412)) (lf 3293521))) (node (node (node (lf 1663115) (lf 105557411561483) (lf 1663115) (lf 1663115)) (node (lf 10994466657705893576714) (lf 1117009263874179112) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5839151171) (lf 9150593984532266614870) (lf 5839151171) (lf 5839151171)) (lf 132507192107185)) (node (node (lf 10403111059) (lf 131950724382778) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607917) (lf 8486529189186280128556) (lf 132504104607917) (lf 132504104607917)) (node (lf 136904298930391) (lf 6124985642184786214924) (lf 136904298930391) (lf 136904298930391)) (lf 17249018081)) (node (node (lf 972878685320413320) (lf 1080990363735162982) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1581121) (lf 1008911876090232890) (lf 1581121) (lf 1581121)) (node (lf 1008928926708973726) (lf 7674539171474529533974) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3309863)) (node (node (lf 10805829789) (lf 819749693805658152) (lf 10805829789) (lf 10805829789)) (node (lf 48933703852041) (lf 8486529200181396406336) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121098343) (lf 7969876238833885413418) (lf 8121098343) (lf 8121098343)) (lf 3440987))))) (node (node (node (node (node (lf 155655) (lf 3211615) (lf 155655) (lf 155655)) (node (lf 12953329821) (lf 954857684640038952) (lf 12953329821) (lf 12953329821)) (node (lf 13490495625) (lf 9150666030031676768320) (lf 13490495625) (lf 13490495625)) (node (lf 6912811049) (lf 7969930285327948841008) (lf 6912811049) (lf 6912811049))) (node (node (lf 81000833945388945089052676) (lf 123151745089547) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452195) (lf 1117010363385823272) (lf 11745452195) (lf 11745452195)) (node (lf 14295916691) (lf 9150666042126304673878) (lf 14295916691) (lf 14295916691)) (lf 141303419117745)) (node (node (lf 7748434236364146507923) (lf 105558217064459) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080961229026328720) (lf 9150666019036560490540) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136904298930389) (lf 7453151215494289850380) (lf 136904298930389) (lf 136904298930389)) (lf 3162371)) (node (node (lf 85232590957989897410068490) (lf 774704900767809564) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 141300197630113) (lf 963880277192015930) (lf 141300197630113) (lf 141300197630113)) (node (lf 53332690051105) (lf 1071957876451164182) (lf 53332690051105) (lf 53332690051105)) (lf 3309867))) (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (node (lf 12013854883) (lf 1035927976698888232) (lf 12013854883) (lf 12013854883)) (node (lf 119860392116362) (lf 9150611991234194735176) (lf 119860392116362) (lf 119860392116362)) (node (lf 16040960203) (lf 8781623070961850581072) (lf 16040960203) (lf 16040960203))) (node (node (lf 385055) (lf 94567328743468) (lf 385055) (lf 385055)) (node (lf 97318390292621) (lf 819749694074175532) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307415701) (lf 999873891919446024) (lf 119311307415701) (lf 119311307415701)) (lf 1859763)) (node (node (lf 1220741) (lf 954873077803057159) (lf 1220741) (lf 1220741)) (node (lf 12349374612) (lf 8043645207327418089526) (lf 12349374612) (lf 12349374612)) (node (lf 12765570287405265141786) (lf 8191048000041778364428) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326217)) (node (node (lf 85837127663781805736280076) (lf 8043555121041219354652) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 14161633475) (lf 1035947767908483130) (lf 14161633475) (lf 14161633475)) (node (lf 123709890896033) (lf 828759098794573850) (lf 123709890896033) (lf 123709890896033)) (lf 3350935))) (node (node (node (lf 13221568645) (lf 3441021) (lf 13221568645) (lf 13221568645)) (node (lf 30239724216359) (lf 954868679756480552) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449862223) (lf 1026943867054456908) (lf 7449862223) (lf 7449862223)) (lf 7315693613)) (node (node (lf 2214731785) (lf 963870385144250422) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 864785691555921964) (lf 3154468903) (lf 3154468903)) (node (lf 16577667287) (lf 999895882152001584) (lf 16577667287) (lf 16577667287)) (lf 16712130775)) (node (node (lf 118209782145171) (lf 1008922871206674443) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526455) (lf 7896161326730020814902) (lf 12953526455) (lf 12953526455)) (node (lf 6241869901) (lf 936849886958714892) (lf 6241869901) (lf 6241869901)) (lf 3277077)) (node (node (lf 1302559) (lf 8412580074508629049372) (lf 1302559) (lf 1302559)) (node (lf 125908377215173) (lf 8855337980866691924032) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007331) (lf 828753601639006240) (lf 15504007331) (lf 15504007331)) (lf 3342667))) (node (node (node (lf 13490004101) (lf 85771235721244) (lf 13490004101) (lf 13490004101)) (node (lf 2751782949) (lf 119852807847976) (lf 2751782949) (lf 2751782949)) (node (lf 132505178546321) (lf 8486511196778003169364) (lf 132505178546321) (lf 132505178546321)) (lf 16040911023)) (node (node (lf 7674638256168252833928) (lf 109960491499578) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 62126769446959) (lf 1116987273641558060) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526963769429) (lf 828759097586614280) (lf 66526963769429) (lf 66526963769429)) (lf 893021)) (node (node (lf 14563844233) (lf 1035951066443415563) (lf 14563844233) (lf 14563844233)) (node (lf 4362575901) (lf 8486529194683838267446) (lf 4362575901) (lf 4362575901)) (node (lf 53332690034775) (lf 7969687075554907602964) (lf 53332690034775) (lf 53332690034775)) (lf 3522845)) (node (node (lf 14966579351) (lf 8486484144393913319452) (lf 14966579351) (lf 14966579351)) (node (lf 126458200129730) (lf 8265105220901695832128) (lf 126458200129730) (lf 126458200129730)) (node (lf 16040911075) (lf 7969903257133114802212) (lf 16040911075) (lf 16040911075)) (lf 3490133)))) (node (node (node (node (lf 286739) (lf 3342687) (lf 286739) (lf 286739)) (node (lf 15100813457) (lf 1026915279751708712) (lf 15100813457) (lf 15100813457)) (node (lf 119311039013061) (lf 1117002666804346952) (lf 119311039013061) (lf 119311039013061)) (node (lf 8121000009) (lf 936856486981271620) (lf 8121000009) (lf 8121000009))) (node (node (lf 6346382602072256233604) (lf 126453166161960) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055131661) (lf 1080983764853276712) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 9150612001129799385178) (lf 14698569923) (lf 14698569923)) (lf 9445818464107209818288)) (node (node (lf 1243008891726479364) (lf 981890277923356683) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 3959873587) (lf 954863182198292534) (lf 3959873587) (lf 3959873587)) (node (lf 16711885013) (lf 8781316788803793485836) (lf 16711885013) (lf 16711885013)) (lf 3227907)) (node (node (lf 711654513434574986) (lf 900805692213231644) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1153027619828400288) (lf 1117002666804314170) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 53332287299617) (lf 8781623039076013375510) (lf 53332287299617) (lf 53332287299617)) (lf 3522861))) (node (node (node (lf 872488965) (lf 3506547) (lf 872488965) (lf 872488965)) (node (lf 8338730055520019054755) (lf 109955995090984) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535388872717) (lf 963886874261880908) (lf 44535388872717) (lf 44535388872717)) (lf 16040681643)) (node (node (lf 1187979) (lf 1008900880973791243) (lf 1187979) (lf 1187979)) (node (lf 130304007577765) (lf 8264961094718503436332) (lf 130304007577765) (lf 130304007577765)) (node (lf 972894631594852500) (lf 101164465954828) (lf 972894631594852500) (lf 972894631594852500)) (lf 958565)) (node (node (lf 14295474325) (lf 1008916274136809483) (lf 14295474325) (lf 14295474325)) (node (lf 101717107957927) (lf 8855301946572114755638) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066955) (lf 8781370831999322030092) (lf 122610245066955) (lf 122610245066955)) (lf 3260685)) (node (node (lf 88521223397517) (lf 8043600157037493141532) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734412161093) (lf 1080987063388209210) (lf 46734412161093) (lf 46734412161093)) (node (lf 9445746397716005191888) (lf 909828290133966874) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3506497))) (node (node (node (lf 11074183301) (lf 3359103) (lf 11074183301) (lf 11074183301)) (node (lf 88859811120685952419553286) (lf 1026926274868150312) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 53331750395977) (lf 1080989262411497548) (lf 53331750395977) (lf 53331750395977)) (lf 1941677)) (node (node (lf 5436088337) (lf 1008906381418037302) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 8265006130714777223212) (lf 7449468967) (lf 7449468967)) (node (lf 16577716439) (lf 6124949611188743929864) (lf 16577716439) (lf 16577716439)) (lf 16577650871)) (node (node (lf 10134659209) (lf 1117009263874179083) (lf 10134659209) (lf 10134659209)) (node (lf 136902151184567) (lf 8265105215404137693238) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510321693) (lf 8191264172823892541452) (lf 6510321693) (lf 6510321693)) (lf 3277079)) (node (node (lf 6375612447) (lf 8486403079600620503068) (lf 6375612447) (lf 6375612447)) (node (lf 1026937276696404162) (lf 981890277923455040) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315693637) (lf 7969786161343779700768) (lf 7315693637) (lf 7315693637)) (lf 3457357))) (node (node (node (lf 106507) (lf 1080949679992307723) (lf 106507) (lf 106507)) (node (lf 26940786647049) (lf 131948912148520) (lf 26940786647049) (lf 26940786647049)) (node (lf 131955422724240) (lf 8855464092651374805076) (lf 131955422724240) (lf 131955422724240)) (lf 62129856946257)) (node (node (lf 1812127763) (lf 117653516009483) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446953) (lf 8486466138791496826924) (lf 62126769446953) (lf 62126769446953)) (node (lf 12691900403601495457864) (lf 7969876220142187741192) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 2105581)) (node (node (lf 14564139169) (lf 1035953265466703883) (lf 14564139169) (lf 14564139169)) (node (lf 4362526767) (lf 9150620988537844842550) (lf 4362526767) (lf 4362526767)) (node (lf 6376054815) (lf 7674638249566820237332) (lf 6376054815) (lf 6376054815)) (lf 3277089)) (node (node (lf 53328528793629) (lf 9150593952646429409308) (lf 53328528793629) (lf 53328528793629)) (node (lf 48933703852101) (lf 9150548936441364922432) (lf 48933703852101) (lf 48933703852101)) (node (lf 16040911015) (lf 909828290939273254) (lf 16040911015) (lf 16040911015)) (lf 3490135)))) (node (node (node (node (lf 1138821) (lf 3514795) (lf 1138821) (lf 1138821)) (node (lf 2617548835) (lf 100059450884136) (lf 2617548835) (lf 2617548835)) (node (lf 972891882211803272) (lf 9150539933640156676168) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 8121098281) (lf 1071971072872398928) (lf 8121098281) (lf 8121098281))) (node (node (lf 774704907278172292) (lf 136347495235595) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 33538393350157) (lf 1080987063388209192) (lf 33538393350157) (lf 33538393350157)) (node (lf 46734814781461) (lf 8855464099248444571744) (lf 46734814781461) (lf 46734814781461)) (lf 974931)) (node (node (lf 1220755) (lf 1026926274868150283) (lf 1220755) (lf 1220755)) (node (lf 12282388643) (lf 1026920777309962294) (lf 12282388643) (lf 12282388643)) (node (lf 16711885001) (lf 5903651734897633214476) (lf 16711885001) (lf 16711885001)) (lf 3318163)) (node (node (lf 1286173) (lf 1008892084880736284) (lf 1286173) (lf 1286173)) (node (lf 6644342851) (lf 136347495530554) (lf 6644342851) (lf 6644342851)) (node (lf 12986944727638820388896) (lf 828753601236353050) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3260721))) (node (node (node (lf 1409392645) (lf 3424633) (lf 1409392645) (lf 1409392645)) (node (lf 11611185315) (lf 119852807700520) (lf 11611185315) (lf 11611185315)) (node (lf 100344827939109294114947084) (lf 1117009263874179148) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 130857723052202)) (node (node (lf 1433739) (lf 100059450884107) (lf 1433739) (lf 1433739)) (node (lf 1062946280693907596) (lf 864785690750566444) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 52232775720983) (lf 936830094205911060) (lf 52232775720983) (lf 52232775720983)) (lf 8121147495)) (node (node (lf 10256777031044682629126) (lf 1117002668079775816) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135802102669463) (lf 8412616117599299239990) (lf 135802102669463) (lf 135802102669463)) (node (lf 999920078253867210) (lf 7453232280287582666764) (lf 999920078253867210) (lf 999920078253867210)) (lf 3211535)) (node (node (lf 88521223348365) (lf 864776894657544220) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042021381) (lf 1117018059967332410) (lf 55531042021381) (lf 55531042021381)) (node (lf 9445746397715736690848) (lf 7453367395972985421850) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3195205))) (node (node (node (lf 188423) (lf 3473791) (lf 188423) (lf 188423)) (node (lf 127005875364007) (lf 109956263641128) (lf 127005875364007) (lf 127005875364007)) (node (lf 53331750363153) (lf 1117024657037197388) (lf 53331750363153) (lf 53331750363153)) (lf 1957999)) (node (node (lf 11879456909) (lf 1035927979182309430) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 900814488574951468) (lf 16040468655) (lf 16040468655)) (node (lf 1777753) (lf 6272586614173472079880) (lf 1777753) (lf 1777753)) (lf 141303956299993)) (node (node (lf 12416458903) (lf 1080981565829988363) (lf 12416458903) (lf 12416458903)) (node (lf 2039993) (lf 8412697182392592056374) (lf 2039993) (lf 2039993)) (node (lf 15101305051) (lf 8781587004781436207116) (lf 15101305051) (lf 15101305051)) (lf 3195163)) (node (node (lf 253975) (lf 1026906483658948636) (lf 253975) (lf 253975)) (node (lf 1026937276495052932) (lf 1116998268757835840) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307497435301) (lf 7969903254934091546656) (lf 130307497435301) (lf 130307497435301)) (lf 3211601))) (node (node (node (lf 1155211) (lf 100059182333963) (lf 1155211) (lf 1155211)) (node (lf 1400875) (lf 1026937269984591912) (lf 1400875) (lf 1400875)) (node (lf 5839167571) (lf 8412724221582542372950) (lf 5839167571) (lf 5839167571)) (lf 7584194641)) (node (node (lf 10403094675) (lf 125353654517818) (lf 10403094675) (lf 10403094675)) (node (lf 106114751783085) (lf 8855419034664868462636) (lf 106114751783085) (lf 106114751783085)) (node (lf 119311441764553) (lf 5682263784414951669772) (lf 119311441764553) (lf 119311441764553)) (lf 909407)) (node (node (lf 972878685320429716) (lf 1117018059967332363) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 483359) (lf 954868679756480570) (lf 483359) (lf 483359)) (node (lf 123710025162911) (lf 7969930269934786052116) (lf 123710025162911) (lf 123710025162911)) (lf 3211559)) (node (node (lf 10625756950164884652048) (lf 8855473069064303984668) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933166948361) (lf 8855419045659984740416) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121016421) (lf 1071957877524906022) (lf 8121016421) (lf 8121016421)) (lf 3342681)))) (node (node (node (node (lf 1204363) (lf 3342697) (lf 1204363) (lf 1204363)) (node (lf 11476967587) (lf 963870381587218472) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 8265123239698251857992) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13282196221107966115880) (lf 8191291225207982391364) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 647185) (lf 94561892663307) (lf 647185) (lf 647185)) (node (lf 90673421238059478307651596) (lf 1117018059967332392) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 102762974726246480931749908) (lf 8855473108646722584676) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 2023651)) (node (node (lf 14295408787) (lf 1080969473014235200) (lf 14295408787) (lf 14295408787)) (node (lf 12349489316) (lf 7379562420672666271798) (lf 12349489316) (lf 12349489316)) (node (lf 12765570287955625001034) (lf 828747003226963980) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3211529)) (node (node (lf 18143888187405) (lf 1116978477548240924) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 1008923970718318650) (lf 15235326147) (lf 15235326147)) (node (lf 141302345490641) (lf 7674611231267590848538) (lf 141302345490641) (lf 141302345490641)) (lf 3391803))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 15369347237) (lf 131948912001064) (lf 15369347237) (lf 15369347237)) (node (lf 6376005711) (lf 1026940568519524428) (lf 6376005711) (lf 6376005711)) (lf 7584194661)) (node (node (lf 1140957193) (lf 900819990360948790) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 1008900880973905964) (lf 3288719403) (lf 3288719403)) (node (lf 14564384979) (lf 792721503199559712) (lf 14564384979) (lf 14564384979)) (lf 974935)) (node (node (lf 12282159251) (lf 136348770959436) (lf 12282159251) (lf 12282159251)) (node (lf 1107986675685277846) (lf 1008906378532192310) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 999919527894007962) (lf 7969759128750899150860) (lf 999919527894007962) (lf 999919527894007962)) (lf 3326223)) (node (node (lf 990879889489084564) (lf 1116978477548388380) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 97926681115943860034904068) (lf 7822320312737077985344) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15369789635) (lf 8191291202118238208026) (lf 15369789635) (lf 15369789635)) (lf 3162443))) (node (node (node (lf 9740205138888510980100) (lf 819740903416971292) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 126456052433063) (lf 1080973869248479272) (lf 126456052433063) (lf 126456052433063)) (node (lf 101553901350691461298454544) (lf 8855401042256591503444) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 13503521126143398363182)) (node (node (lf 14026940553) (lf 1116992772475125814) (lf 14026940553) (lf 14026940553)) (node (lf 1071953480082866342) (lf 1008900880974053420) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 53332287348809) (lf 6493992579054663139336) (lf 53332287348809) (lf 53332287348809)) (lf 140754200477880)) (node (node (lf 14564139159) (lf 1035947767908483083) (lf 14564139159) (lf 14564139159)) (node (lf 4362575931) (lf 8412724203990356328502) (lf 4362575931) (lf 4362575931)) (node (lf 15101304989) (lf 6272586620770541846548) (lf 15101304989) (lf 15101304989)) (lf 3375389)) (node (node (lf 10805829783) (lf 9150539909450900865052) (lf 10805829783) (lf 10805829783)) (node (lf 15503909065) (lf 8486457142587358347328) (lf 15503909065) (lf 15503909065)) (node (lf 1062975421309026468) (lf 8781623044573571514400) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3342673))) (node (node (node (lf 1155085) (lf 5100601355) (lf 1155085) (lf 1155085)) (node (lf 10994520702001000833034) (lf 1008923970718318632) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 5839151123) (lf 8486529212276024311894) (lf 5839151123) (lf 5839151123)) (lf 141303419363537)) (node (node (lf 12013723795) (lf 136347495383051) (lf 12013723795) (lf 12013723795)) (node (lf 132503030833297) (lf 8855464070661142249516) (lf 132503030833297) (lf 132503030833297)) (node (lf 15101272279) (lf 6272559594774731063308) (lf 15101272279) (lf 15101272279)) (lf 17249018049)) (node (node (lf 1269787) (lf 1117019159478976523) (lf 1269787) (lf 1269787)) (node (lf 4362477601) (lf 1026926274868150330) (lf 4362477601) (lf 4362477601)) (node (lf 123160269373598) (lf 828750302432985110) (lf 123160269373598) (lf 123160269373598)) (lf 3326247)) (node (node (lf 12953329823) (lf 94561892663336) (lf 12953329823) (lf 12953329823)) (node (lf 5436416009) (lf 8855464081656258527296) (lf 5436416009) (lf 5436416009)) (node (lf 7584145481) (lf 7969930282029413957674) (lf 7584145481) (lf 7584145481)) (lf 3473755))))))
set_option maxRecDepth 524288 in
private def p31549 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x390603d8e40812301dc048408f80ee023a04ac0770129064603c8190831f01e40c7419380f2064a7cbc6c51d553e561d083e29cbb011472e4f938eda07d24e3c9c700b93d9e2c783fd1ecd3e462e4802a8f1720b43c54f8f8a023e3636386dc9f170b0c066837f05e13afe1458ebe8e9b1e14418874d1e3b074c02c832d1e393e260f08582846b0a5411a4f418afe1604762c4890a791e96071846e8f4720343d24779859a01640e98f411d8a1de441887a28f8f1e9c3e34755907a1d527c3c06f01860a5401c80849f0b03ac09a4f83881a05da7c0c40b1cb93dfe0ef80ba9efb087412247838f060a025c1c04500d52cbe5c18375165d3dee06a80ba8e77102c03540ad8e7602b27a3cf4714313de606e80ba9eef26ac1b889b68e8f208c3a3473980aa02b402a873910621d347a781349eeb0dfc0fa4f7388c61a4a7b8cf1303f51e663cc80ac9edf0b1c76247c1907e1f027b6c07b05a602ea7b5c26d0e6b01540568735107a1c7403080051d913ba60568ee9026d3da61f984589ecf01947b2cefd03f53d8e42986f89ec30cb43be4f5f80fa3d7607280ba9eb717341224f59805e02227abc0ad0e721c84030473f8e7e02b27aac4b507c53d4e02a81369ea30dac0fa4f4f865209627a6c58d1cb53d2e39087d89e931cd40564ec99d92093279ec32d1e793d1e1b68a1696230dc45884f45964e0dd45bd4f4380aa0994019805c9e7b0b3479e4f4186b60dea79fc7210f293cf6136877c9e77031c13482c10ef93ce61a4833e9e6f015401a83f900bd3cd61bf82f49e6702e475e4f318b1a117a76bc37d06151df602a8ef1101a1df4125800f000a3b5a778c0550e4a1d4477847998f32093a797c36d16251c46056871103f53cb61ba88e09e573bac3ac4787901a1e1a3dcc8310f711cde39b80ac9dbf0d6c0568edf0305396e056845f1cb61cd2794c2d70d113c9e0188055018e066402f8f258e86043a3d5c7ab07013c8e06b8302938f3bf40fa49bd938e0db44de4f2180aa02fc042805f1e3f1c843964f1d81de04d213dc35b04f53c6e2a1847b0ace148278cc2d501753c5e039827a9e2b0d9417483808f3f21143cf4f139dd61db2788c347067d3c3e3ef87a70e651cc63c3880d0e613bee03b80d7055a3bea3d5c8370f551c6638c87de9e1b0b5412c4f0b829a0e32784c2d51d793a2e74585929e0f0d4c18f47fb908a1fea41bc839106d1cf639e80ac8fc721143f14f0582460c82781c35307193afe06a8ebe8e871d0c41f871e9dbb09f43c1c0ad1dba1e0a3c0c83d0f013c062058ebb80823aea77fc8310ef13bf63b6872190621c82428c057015a3ba409e479d90a21e723c9c7830f260bca395c83f0e553bee025808e9df320fc3c147998f321de277ac0591de91c6605687190e7d3bde39c80ac9deb086c1264ef381de1c52778c05d000604d23c9c83f0f253bbe03e80ba9ddb3ba405647158e2a02b2775c8310e993ba63a6879990621ce238ac7150e751c5e38b87989d7f01dc0db8ebe8e9320f43a4470980ae1c22773c0570066031c769c05d1d8302b4760871c8eb7208c3ad474f88060f4a38ac7150e9e04d23baced30ee93b960e881349dc720f43ba4757907e1d5a770c0ad1dbf1d5c76ec83f0e6d3b6e3b481f68e233b043b4470d81620c0a384c0ef015a1cd439b87390e121c3438887690eae1d340fb81850ace04da76cc74f10461dea76bc13500ba3b563a48ed3907a1c72768c1f5021e3b3e3b58ecd907e1d0a765c7170ef93b263be80ad0e2e1cf2763c72d0e221d14087419580f20652762c21b0495065607e81949d8702b43c88ec1907a1cd275fc049011d3af610e825890570d2c36f471b8e3620aa727c0471c9d3aee069806a9d7301e40ca4eb7844e08a43554341828a0d0275ac18103493ace0f5838e9d630c441904e9f8dda165474f88429d5f1b241a586e09d5b1b2437f834f0dc13aae37d86dc9d5339cc0154ea78b261ac423b88130fca1272752c21f00960912751c35706413a862c887e31d3f21144084e9d890213ec74dc561024a12b274cc35302560c8236ac6ad0da93a5e36385051d2b1bfc749c3550dc11f9641c87e48ff321443fc4e9181c20c0a747c4b90fc21fa642887e885f30c0417c80ba9d1b1644745c8371072204a744c5d90de612aa743c6b109b611dc24d4e8580a20f62741c4d10996041a740c3a1084d39fe5318c370c2230ca73ec6fd0dc939ee0f384d10af939e61f286cb07c539de411874e9ceb07842bf4e738442088c3554e718d960f92737c2d7017539b607d84929cd71a7c35284d49cd307842be4e678dfe1b92732c6c50dc5398e18e86aa900b20f44024e618a221b9272fc0b90425397606e806a9cb720f43ea4e59822e08dc01545ad85ae19a2213c07d084d169e2d685a70de9167e2cf85990de9395e26a86cb1ca5395603e839b084d394e2018e5187320f92727c0df082201aa726c40b07c9392e20583e29c93102c2394e4789161234354831f1c8b090c11d802a9c871bb43fc88511081390611282889c7f1bb43c5882d109138f62f78e2c9c7703ec08281be9c73119405d4e379066213e428884e9c6b1a84719c6fd06a231ee28a86e098bf317c63484dd18f5317e27084e718bd38c635686bb0da938be2428487005538b611282d904c110ce320854d086538ae22884551895) (ReplayFast.packedGroup 6 0x1a6e84a869b12ce155c084909d0dea1c1448d8367213f048c436509d8d5a211c3b2807100de06a4843c86d210e23e284dd05d11654266436812f1295425e326860912dd425631e869b12ce155c847909392f6424638086f4a11f190449d508d8b7a18ca845c3711235421e1ba88d506da246c836c34720d31c14105838c8d370424834812b1296139c03a806f20da20d43cf87cb0fc6127434d90870dd2422621b893aa10f01c4039906ea0db04ac836894aa10b41d44af8475091212744aa87e30ad6420e4088590a1031b3c0a284fb09a93a261e38e88a0d341a4095894aa0ff0494436507d8ad2148a83dc07100ea11d4241852512bd41e61b188f8a0ef1f9c41d86d4a0eb01c403a903108f21ff4839c7e5093941a608484e70d6a41a43f184a112760eac22983b512f63fa44b750718d3641be1ae88f8a0db139c835c6b50da941a641a86d4a0cf1c0c37a48139022204c3f19065906e127434b86d4a0c7114c3208436a0c317042df802aa07f153c81f505f890614da818c545206141761b088f8a0b7135c36a5059825e0c9282bc64b0de94156176829ea0a7151c49d50518c2e2232826c07100ea15042ab855d2099413e03880750ac2156c826c95f2062252a825c7670dd941262de85daa08301d40379040a08f153449d50458542410e119888ca083114c21b503f80e201bc1b381f3034d40f678d903ba06e1ff281cc1eb071940de41b86d4a06b11a405d50338e0a1bd2818c4790a4940be03a8445102d3dee03b8f7aa05b0e6420283e2a05701340484fdf81c63f7a814c0e30175409e0cf8084a04b0b0c1bf837aa04700d4064827507f20182810c5c30c65407e061842d0076022280ec55f0389406e0f180fd031d16de28985b18b6e1bc42d84fcd810a3f340fb50198206063a80bc37f039a271a80ac1d7065a04d2809c4890aae15cc29b501181ee07740d6818ea01f09141898320a01b0e6426883e2a017031401d842f01113f0e3268fc28f270a3410c87929ce30b1c10d835b065a39c27c8c5cb1f21402601380f901f60fac803c5e70bd61aaa802c0770385400e2b086f4a0030e941d186aa9dbf01cc1648ede8f0701cc164835b0f051dd63ba824c9fff0cb478e8ed904953ff676c8134870f0e1c37a468783721bd42d3868708e13fee2b081c085630ac40494e719ce20a027eac0d71fa93fe6188831e9fef0c1c381838c9feb10fc40b4ff3805e0fcc2178ff180be3fbe78f80869fdb1f7c22f4feb8092024a76dc7491db53fa63258fe78b7a17627f2c04101213f8e34386850de93f861658ef69fbf16841094fd580963f527eec441102d3f6e1ad82c90eaa1e047eb800f05013f6602480909faf0d6c0e981829fab0ab40494fd38cd23f462e186388f4f1e9c3bf4fcf83ee021c7e6c72b0ed53f2e2a886ec9f930b042f28fc78ce6197a7e2c4d107d13f0e2de86389f831d143964fbf8c9618e27dec3fd0b1e019477e81f69f771d540c24fa99f52043a7dcc42f010d3ede017805c9f6b163c0fb4fb3826e3b6412840159cee00527d8c39907a13ebe01483d29f5b0ff40324fab9ce60912789c58b096e07dc78981369f531d243a04fa7902e3b6a7d2c49902213cae09b8f2b03093e8e1cc83ea9f4312d47cfc5e307d53e7639080609e4f03241fe8f269ce339c43c24793857e1e4c13e4f9b8c7e20827c2c7d508b13da602580929ecf0354049469d89721fbc34e4f598e82043a7a9cec701093d2639080649e770364049439f873e0e743554f3583aa205a798c05d1daa3b92793c6750882116a790c19701213b9e42388150b213b26071846c9ce33bfc7b7434386b60a0219dc33b0d460d0a384c1d50e11396602a8f66909b0164764479980b21e62425c1cb1dcd212673884d4908b049c72c427b80e609ea421c0cb1ed120fe21f8f30907b0b0c79a483981da3c9a418c06f1e4120b60e58f84904f072c7a9482583963cea411c06f1eb1018602a806080bb015402e406380aa018a02fc05500bd019602a80648ba71abc2e9418380e2060a125c05904950226037808884fb01cc13e418580e206120c3c071030d02160378084884301d4210425180b20942126c0590499093e02c824e827b015c09e413780ae04da09cc057027104ee02b813a826b015c09a441f80ea107a043c06f010d10ce229843289431ac4250449f8d62127a24ec6b109390a060398280884701d4211449b8d62126a13fc07304fd1fb641c87ec9043211442147cb908a1f2a3c4c8450f111c3e418870e903720c440d47f390621fca3a2c8310e89205e41e8f488e0f20f438347bf907a20823d9c83d0f7d1ec63d987b08f1f1ecc3c747678f661d9a40ac8171029200640b88008fdf205c3f747e7902e1f9a3e8c8170fa11d9640b87648f9f20b43e74819905a20623d3c7a7104d207e3d3881e901f1e9c40747f78f4e1fda3efc7a70fbd1ef63d387bc901b2034412481d901a2072405c82310151fd641187f48edf208c3b7470b907e1c2a3dbc83f0f6d1dce41f87728ddb2134376484790961bb2421c8430dd9210642086ec905f21243764713908e1bb234ec82f0d39005638980148e1f1c3c00a470b8e160052383c7070029271e0638055138d3e661ad81d305920dea7b7c0591edd3b9607780571dc9392606f8e48812f01dc04b409380ee024a144c07b0511)) (q (ReplayFast.packedGroup 6 0x141e283888c8f9b18f4292897f00ea01bc326896f127610dc21c8451076a24c44a58511111916be31e87cf0c9a25bc32786af20ba22ca250c52512fe1bfc48d836d11f10f6606c8470876714944bf903f1d2a246a155c52512fe24c4155810907b216bc37786fd0df6259c4bd84550f9a252c2a584e5210a379c40887e3093a128423b83b312aa25bc2de86c71cc6177a6f3c52512fe16bc37e89670f9a252c2a582ab021224c4272907512be1bec4bd8455210a1bc42c885650a6e352e1d083e48f9b24c4292897f0b5e1bf44b386fb12f6115437883d90956120c24090a512be25543fd85430ad2137c84145af85560424498807100ea01bc6f389670b5e1504827894b0ac2156449d886d12be113c83e87ff10061f3c3b384370dd206a22d7c3d90a4a25fc2d7894b09561a8436e45af9bce259c2d788b307b224c427286f50caa194c49d846b12de25ec1d884511c3916be6fe83d90b5e252c3e690428b5f37f46f389670556042449885af1a960ecc821c6f50c9a25ba6fed0950555379e292897f1bfa22cc6f3836906ca21b4743c91b04163a161aa838c9c6b195437a4dfd926237f4712c64f0de9379e4988dfd07b214944bf8e2512de1abc32387cd129642641d98e350f4a379a3e6c4ab214a1ffc3c587cc9c6b14941ab897e9c4b24c48438dfd8aba413c4a545afa09e14944bf863d0c8616ba6f3ce870dc21b1c4aa4d4b8d62152c2728d318f4a12823e6c64700de01cc82243d9855624ec1ec87cd0aaa41fa3e9c6510d251f36155893b07b21f3425483ab00ea01bc21c87d30ece34c4459864f1a9534c6084807100de34c41b4907e9a971bd4292897f0dfa1bfc4b3891b207e41fa698c1a920fd1f36254852512fe18f432085af92f610d637d86f487b324ec155805107560424498807500de252c74283d1209e15441cd864d07b210d421c844f2126259a1ecc07100ea1f343e487e50ff23a1c250903112aa13944af901312cd0aae4988e35055616bc32683cf879e00741ec45af855624c471a894b0b5e259c272904f0a4a25fc0378d3121661bd437d897b08aa11ac6a94d31926238d44a585af12ce1394827852512fe01d437a893b0df6113c2358e24855724c471a894b05560ebc49d42ab926238d44a585af12ce34c4272904f0a4a25fc03780731a9637f415586f50df625ec22a846b1c3934c64988e35129616bc4b384e5209e14944bf807500e6379c4b783b31a62386c6fe86290dea1bec305897a9a6342d46f3896f126238d44a585af12ce22cc272904300de34c402683d89bcf24c471a894b0b5e259c272864d215e16f46f385d9216b014c4988e35129616bc4b384e500ea01bc49d83d1089e0e6c6a68f3b1c49379e03a806f1a62379c2f090b3809a42c61cd83d0a15f08c482445af926238d44a5904f0a4a25fc37e85af0de9422e35385de8f4b1f9c42345af926238d44a5904f00ea01c4845903112be4264292897f0dfa01bc31e893b075e10e43e687e51d0e192c4aa85730b5e1e942d9505da0ba20ba84dc6fd0de9422e71a894b209e1ac484c88010a4a25fc37e86f50c7a193c84d8846a09f14944bf86f10a82413c4b3904d0ffa24ec3f283af1d0e3e344aa504f8a821bc4292897f00ea01bc845904f10da24ec22783af086a1f343e987e50ece3a1c81f895512363a4e3638e92a117150403a806f0ffe1f3c49d844f075e10d271ac07100ea01bc446895f1c6a1bcc2a0855d1276259c227907d0ffe1f3c21b84350c8a0eac7f3896e9c6b22344af84ad090242944aa87fb0ada20448458e3512ce150c2c8844f127538d635085251c6a25fa845c6a10a4a25fc26f89671c6b1bf471a86e111aa0d64845488d8ab2120c25645258a4a22344b74433875610cc49d50ada08224ea854c3b508714296038807508ea120c240895f12aa149e2b685268a4b149449d50878c9a1bd2828c48309611496326852512ce41442aa9086a0a3414441a87fb0a4a259c82688370d5a424c38986f50e0a246c1af88f8a14708fc19245258c9a4294292507b86a60c9a292c5251275411e32b86f88a4b149482888350f961fec823894b0a96193403a806f0872192445985bd20b708fc2ed504780e201d4037904720f641f44af855909620eac1e389311276113c21a5051a0b624c435a905112ce13ac36a50a18d9e0cfa82dc6b520b641444b385250d6a1b5427384e1129625541e3909f890212ba828c5251276427c85190a92156252c2a890a120a221b2855c3c7096541461049050a1531ad482d50a1a13e428c49d86ad20a20844850891b0eca0d9c423863d212719048495051a14e41444bd50a78e02118c2dc50a3a13e24ec37986f10a82157c826886d0ffe200c40087cf0ece216483584d7214201d403790a312f6190421c90a587563f9a851c6b508c61a242d886570aca1be2850c07100de07ac10881a706ce246a84fc6b512621b5429284d709d2138c4a589550aba425e24084ac8a4b149484b909d929642662a8893a911b184444650978a4a04bc838c86d0aaa24ea292c10900e201bc84b86e90a4a06a484f469b8d9e051419f45258ebe1e7484b86e900e201cc34d895f00ea1fe48388524a12f425c0919079a0f221b284bc69b12be0424356807100ea01bc42088470ff21d9481881a9213142561b4909e8d371a6c84b864b12f5) (ReplayFast.packedGroup 6 0x2dc057830a9b6708fc15c4d93905e1c6c33d48e78c22182444a415191ce218c0a8891186ea217a0a8c86302a2054c0af891102b2364a488c01f016a052c762891110c505464318151016a007c0a58ec512230dd4465415190c60544435c3752179054605a801f0296054484b88e710c621ac38282110b6615941ba86ad10be23141b18549030211e4488852109d2200445f8847214e236c32088c290d702d400f814b02a2425c473886300ee01e485d815710d60dd46fd8d4890d721ac43484e71b6542ee05a801f0296054484b88e710c60dd442f8dfb0302244603b80791222359a6c9c1811ac301dc03c8d931a3e067c6b050b79cba0e3a488cd95033e349245ec21b0e0d069603e807b0c8e42ea0a8d0b7029a054437a838d0c7a04ac05a801f02963b14488814d02121ab4473886306ea217c46288bd06c615240c08479108e1d9440081a50a4207cc2b285b3119d244648888caa16f42dc85f491186e2244285fc86306ea233c38290bd86da22f285bc01f016a04240a58ec511ce218c095837510be2314465854f030211e4273849d0fc21fe478fc5690a413b1603e80791d8935ce017805f1e3e208a473cd73216e239a45cc207117142ee7e188d2a173081c1c650b780ee01e437981c1029a070a473c07d00f6048c47383209bf7231427388ce9b6701ec03c8db306b637ea6b9c07700f2055c0a881bc9173048c0de48639172218c09188b910c601dc03c81bd02ae01dc03c81c30de635cc19050b58d8e1b826b9c07d00f6239e3538638917322e46b990b511ce05641c648e79ae6239c85ac0b700fa01ec37787031fa73f4c31b50af816e02bc1835073a0e61c4a856c7a50935239e05a801f029622e46b988e3120201dc03c887b071a08440a688f311ce3522471c6c70a0a1bfc37048b991720d4c1b888e291db067469648e789d6139c47388ed213e0f1c30888f69ae7238c1b888b89a9335cc6d9819d1a9142ae16c822504b542a679b90a59daa04d284ed099043a3c3436683110642053419f509985aa422284ac04d0125424e115822d0d55423e03982bf0e79422610e825aa10f16040588470a10b16742c0508381ca11c283fc0e107060c0a83cc0ef12f541d603a8443102d41c616681db1ded41be0938326a0bb035c1538092a0a70384827c1e101754136169904c9eb70a2c7ad504d854a411610f8288a073109c31d47f789e21fdc3934fa581c603546844f8f805e10ac0434f178a3a107a398c28f010a1cc478b4eed8bde0982774cf4b08b53a9e78f80849d2b20544234e87819610f44bd4e85807a3e926fec49909d91d0e1fb84990e86017a6f3c0eb01de33da3a1c743022125fe0818eb892f7015c774496f80a600aa4b3c5c512bf1b343554955857e0864146827c929719d417a493b899224c60f180fd0295246e0e58eed027523e616a8306861b035c0494305861a02cc18246eb8ad640e437548d584220e32375c6eb09b23a9a436c47709b212723e6c5151cf91d8640a88588dd31bfc1aa86e48b5f157481945258d92128637d86de8867122429c43b381ee063a155c52512fe12843e682ab0dfa16bc1d9896685571284374876112f616bc4af876500de10cc4368071034e07ac40082ab0766259c82690a68dd3257c3b2806f086621b403881a703d620042d782ab0766259c82690a711a916be3f7852512fe1ba44b3850f0a0a16bc4a54761894220043e8876512be10cc436807100ea01bc0d381eb0ec20ecc4b3904d0b72112484443b38eca0eca3b0c95f09421f4449886e98a4a14544bf44a192be12844a586b10dd21f3442346e98942252c292897f0dd21d8437d88d5a11e25ea3b0c5250ec225fa1d9c95f086621b4292897f00e201bc0d48109076622ce3518ea28ec30d5c37088f90d920dd446a46e98a4a25fc6f386e912be10cc436852512fe01c40378761207e069c48d81eb0dfe3a123b0c52512fe1d843f685050b5f25542b584770b5d1286292897f0a1e22cc25082ab127619144b785bd078e1762459c95f0f9a211c3d088b292bf10cc83848b38f9a01c4039869520dd1f362199078894310cc436863d0c9a25bc49d86af0aaa211c3278369116510ce3e68e950c7a37f44b786af0866259c292897f0dfa12844af90530c9e211c45983651d0d1f3674a863d0866259c2af87cd0942257c038807500de1f44400903112964294255893b0756151c21c4e958866259c2af8525213625fa6fec43312ce157c292897f0dfa421a219c7cd0942257c292897f00e201d42a1907d0ffa1ffc3f287cf1bfa252c23c8e95208a25bc7c786fb12f616f421985d89f1f14944bf82ab1f1e1b744aa869f09b217641d5849aa08b12844af854300ea01c483e87ff0f9e37f44a5806f1276410e32290a89d2b18f432590ad12f537f603a80710942257c2a1907d0ffe1f3c3e68561025e37f2731c4ab0d4a17626fec2ab00ea01bc25990ab075625bc49d8645087116be26b85ae8f9b12844af852512fe1f346f3c51512cd1f3626b852512fe01c403a85430ad241f43fe87ed0a1e14144a5895508f216be35f84b88943048c2504507890612aa250c52512fe128428389670a96252c287888c8a0f1284292897f0a0e4272250c55b0a4a25fc250897b0df6415a250c55b0b5e128437a45af8c7a16bc3e68931a15a259a3e6c5af0f99))) (q (q (ReplayFast.packedGroup 6 0x14d475c403f807e0fc42e883baa2371bec1ab86dea2330c0c329830aa22f157c38090e6a22b00c4064805ca2270b5412d4e5b8cf2396a87ec19f21f944460d78090a21f06bc0c8510d8a8a11e424d4e378df238dc36a50f3806e43ca74ace950b2d442e2998190a21312d4413510789261aaa692c19f03323492882c3810b2e20543d745a98b52169437a5103821205e2880ce5521ff22341e850fd852a021287dc2ed06ca0e0287cc49507a143de0cf80c1010d0d163678344a1eb1d143ac50f3833e3f3a7e0c03701823f02878c295011143be2b8880f0ea51c6638c845ca1db1ae436a50eb865a092a874c21b10993bd61638ef4904b0cb441250e78ca61bd2872c1cb03f5438e2dd85daa1c30b347b04fc1833e3f0286fc7490269437635a86f892370cb4166891aa1b714cc2bf50d989f60f4283cc1d120f143562ac86f49f83021c7e08110a1a719442ec50d1806a017c864c3bb218f1edc38f434f8d920d3c44e50c388ee126a85fc2ef07013cfe79f82f2a173156c37a50b184d209946f2508b8caa08fc845831ea04b0734812508585822132117c6a50d5208ba7f5c55b03893f4610b82cf04993e767ce87d89d27007401180291c5e12ba6fdc43d0852107c1dc87b90f85358616280c31ded14c62988eb89a233adc12c473186b60a3c68881830006003c3984d118eba1d6c3c3872f04f600140424cbd8a3a061a398c2bf0e6125f60e880ef027924d602b81d90e7924ce1d486aa922314cc7404691858e0942346c68d0dde1a42471d0c30cbd237e12d80210175236e36786aa8d3312141e945d386923ac224bc699092e174a462c3691189235e37981c11fd606fa467c5bb0bb1232e2ed85d900a642c2463c5bd050618d2462c649010620bc3e7843a91870c5408f83248a3f150c2b4851e917f0f0c1e5802a911f191c1b2823305d20a8a43cc5091119217e03e807b1fa11e9600a90cd06a6217c3d2889d10f2223c4c08601113121e644a897d0c0a26123d2c85f002a43341a987a5112a25f43028607130a21e449a47a590be1e94447c6170bfa223a3d2c85f117e1e9444c48bf86a618643008981126621e628b8e6690bf217c00a90cd117e1b1446188d70c2e0dd443c48c386ea236a45fc015219a0d4c44e88bf130a22543088db312e922fe00a88bf0c12185c6d9888a917f0d4c44e8015113218346d9897891731b1444ec6ff0dbd217e00a90cd11fa21ec6d9885e90cf1bfc28786e090bf183447b47758eea018200ac01510be240403e807b10f61844863485f86a61bfc3d286de90b70d4c37f88d48f4b02dc03e807b0d3e1b146a445938e060e2a105c5db0d4e0c7a0d2c3530dfe42e2086c6c50dbd00561ba80148217114c7734015802a0d4c03e807911be22741b081a50216233c08688cb10c62314358854b108e1f9c74b88c7041621b42b281090a7e10763548320841706941b0854b0d62211c3f3807700f2136423b827903d6127408481bd10be06646b0410d80ee01e4086885f2192082a13cce950b25082e086885f119e150c44e81a506c21bfc03b8079118a1ac447188c70416070c08487a510d9082e46788c70ace146c05a857d118a02bc01180170de6230c10586e10a2e22fc23683d1089e0ebc70f420b80fa01ec34f8638821b060447188cf0a86146c44e81a506c202d403c857d118e3c6c2b38801197a211a085c01511be0d4c085820b10be0604488889c82171bfc1a980b500fa01e44658557202614ec29e86a10dc242141c6401586a6054403e807921a2219c45c837510be233c6fd88c50aa600544658557202614ec29e88c70aca11d435c84dd21a61fbc25c4015918a154c0d2885b06c21ab403b806d00f601e40c086ed10821d9c3fc90311186020c20e8d1b1a2206a40d38279021a042c00a882c9bf7218c4658181122301dc03c90d51a3d234e108838e90d71c141a988d490d3194437a4867a1a201dc03c88d310ce21a42b0886a90d3234c4884867917237ec434854b09ce1aec1b086ad217e219a45cc07700f222e26fdc58506c21ab403b8079034a217c8658dfb118a152c42387e7040e07040de855b02123a4a469d0d106c21ab41a981510a9e234c1ba81a5118a1bb442088630ece1fe446581811e36231c86c807700f213ec86a8d24a1b3153c26b88c3010606a40d38109218307ac0bb4d498c7218ec325866891a7153c86883610d5a0d4c27390d711a61aec36a88351042191c86048d389ce153c356807700f20694469882120ca20d408486d51a921ae430788c70a0622fa86bc07d00f63f0a86ac0831185434e1b086ad1076211c71881a4a1a30dd444e50cf8a0613526d9c07700f619546d950cd80ee01ec17e90bca19701dc03c90c98ac204bc0e1420b80ee01e410550c79f8623da862c55d09ea425a861c80d0e7943061ba88d292e325c444585f7111d25c6302861112e142fe3249037a06e1c4a762c0b500fa01e476285810a75082e2af820b038141962a586ad09ce211c38987e720c93a4e24e84791195218e03e80790ab2218a435c2070381218e241853c82a3218c435815110c6007c05a814b217e3a4c28288d6a17f1bfc46b4e9390c602d400f814b02a23a4a85ec653056d3a4e74988d786ea237a0a8c86302a21bcc1ba807d00f63f0c31c85c311a617dc46b4fd380f602dc03e8fd2a177) (ReplayFast.packedGroup 6 0x489e0f3817a99cf1224904426384c6339a912c31900550f9e11f83e6a4470dc41ba8a2ca4430b7412d4e378d6a38da90dcb8506ea2cc21f3d21b078a3a741f3453d831614f290fc3c5024a230a90ec1590675230e4618325062600aa90dc04d0ca248661e885bf0bb5098e137826319c9485e11f9048823b1584717802b023a12b2608c55f212107f60e281c303fa3ae25e4c23f05750d0636783409787048c1934b1186da2c425dfcc11169913a62738b0e89cb13a45e48be309ca2fea274cbbf09d2139c5e14ce79bd642c4673521583721bd2909cb7706ea2c8a908c37106da2c72907c55f2135483607c80fb0d5545b60f08580840b08148b65203a40637ac1368ce6a41744c452f8c290c0a30b2904c55b0a6d416e2de864f20b5481e21a855b084d1e0e10d8782a403113c9005205892214e2901c26b04ea3392900c3af09ca38728ffc7810ed147f62af9032a3f70b4c18351f98c22284a8fbc6cb0be547d614a8ea6a3e70e641f351f18c1e18443048a5ea3df184452951ed841216e2290c521108147ae3e087d6a3d31b1437e85110db9311e6328551188d479e2b084ac98b7138462d51598d5a4562890c6cb0d5617162e29120a3cb469c01551e38c22292281ec4e1207947863068a909eb31c1c7ac51df8f121ea28eecf0f08b1476e3d98728a3b317dc3088a94a02f09a480b51d7815a202c2b851d586963992755c5171d5520ae37d86c91055474e36385011d55474628086e2a39f1cdc3e0911ca39b049428784aca39700a424951c9959a08cc52551c7a0020faa8e2c10909ae12728e1c123064940f635c903ca383122c7224d9385da0d946c951bf85da0bac5254f0586a63c128dec48b0d5544361a58eb08a431fe42904ea1875e113c2728ea1221946ee28b86e8a2cf15ac8b351b985de282a8dbcc59009a070a30fc81d0c3d46d61a886e2a2d30f2c2ee4c498aa231227b1c8211ec53d9e2dd85dc9e3f1ae48b44e8d8ca2438a63ec6510bc1318674686d498b306fc7b381c2868b05141a24c1d803600a41e8495f8b76257a609c4791e3d2d2e35d86b716950a6e175829a98232d942728b3a977f2f6c2758bbe89c72d242748b3489b7136c60e8c1118c1136e2718c7d09b5138e62c8c6b09c6304a63ec4dd09d2306a26dcc2109b631f2630cc6109be305a81bc6ad206d401603c90049d0f01d474351b382223b3c0fb410b8a9a042a779c0571de546c62b584e10ec243728d7c561024a143425951ad8a2e39921c0c7a9070146ae024808ea3532d741b88bf8a34f1b342e386aaa34b3a2c36a51a38c2228728d0c651119d467e36586aa93df467c4ec854d13dd467e2aa854f1895467628684aca337466c2a6854f13ad265e2aa8996a337311c2aa89eca33315642418053009e12c28cbc68922321a328cac6471041464e32283b52159464636386aa8dcb145c372518f8ad61be28c6c551105d3ca679486929f1b14147c650ad8d6242b28c5c4490cae1a3a8c4c04b012d461e10885b292670e9c49951858df61a2263bc4dd09ce31da8c1c0e5060546062318688a2ff38fc15049db8106211c3e8843893a345fc8c089d10a9a276a8c0c54f0aaa30c28bfc5510a96154c4ea517d809602428bdc9df0aaa30da3d5c1f30f5545e664c84d9190509e62b582789a87355c33c8d42a2ef186c3018a9a8ec31d842c851598d7245628bac0df00d545ce0bf81c0a2e3122c015516f85c20e023d5c7ab0da945b60fe80ba87530ea41cd85d8845b08b410f85daa0771ad4273903b0a3d45ae0f180fd032145a626e9036a2cf1af432c86f8982313842758c108a3f11e428f5165891a1aaa3f6c36d176d12e63f684b8a2c7077405d516183e63a528afc63f0dd9307627284e709b230728aec1dd0425456e35a9036a2b3138481b473185861cc2462c55511893f360608fcc9e27073c7894edf83a63b7a7dec0cb1f791e0e0e987829cb3032c72c5145807a4512894c0cb225143f606690fca1e703048794dfb872637ea6b0c06f1ac1252e068894aa0e301648385157818e07da7ffc2cd1ffd450e07091429d6b0d8c75a50f1807243c265ec1d519793ee60628fb8a04f00dc813452788f6149a83ec54320f9410632090409ee71c047b94ff3818a3fca13dc2c904f520fe067883e907b033441e5155888a108a418c02f1061447621e911ca1b7079486d515383ca442a87bc03721ed231e32788c690cf0d6443348f981ba23e2776c2dd1dd921b62a5886c9fbf07847ef50498ca24122158c0d9056120b602b882c904702fc4114e618dfa3982846c64d211914c60f28530a2a3048c2e94e4185b239028a7c2db01754536261902ca297114c2c848b18c9e1934458514989ee12aa8a3c2d504bd451624c8112a2870e0c1095141843a097289fc5bd0c9a176a89eced500bd44ee06c80949f170a347c5469184361a4289cc35f06c6270a692c6090bfa2eca476cd2511da365289bc55d095944d607280e10b6144ae305912aa2671b3c36683e6a26344c42fe861714b944c65308601185544be06e830aa25b44ac613861714b544ae30c8615153d3a9e0178ea68a630414298512987fa163c22f4ed99db204ea893c0d31fc9449610f8244a247120c29c43b383ca0eca75ac5491d6944862e3802aa23f0e641f1511d872610a420f4ea7817e3a9c02e43bb820a)) (q (ReplayFast.packedGroup 6 0x170c93153178ac212c28a4c48122914c563309020a6270b34127531197020dd459650c9806a0e4c21690c9261f02fc030530d839a033c39f4de59bca09c41338dea9bcb37941358de2a6171ac42a98820a6130f8c983c01d00d535ae6858d67033635aa981d30526062a7c55285f515454c1664f9305153a17f454d53058bee18245504c9f8c0a184430b8c9ea6074c0c651860119414c0e2fd860d19494c063098ca2a5cf00cc97352ff84ea019297ec03300bd4bee134927ca5f300bc04252f781de04da97ac0ef03094bce33382870c694bc68498288a5df14cc72a52ed8e8a0452975c1cb251d4ba6196813aa5cf09bc02e52e58806447a971c02f00bd4b86058846ea5bf1c5c41e52dd80e601c468d4ec3858a3b0c4a54e7199ea33dc67e8e7119fd3dc60e58f7102694b6e15f82f4a5b31ef439952d78c9e483a96ac6fd0b713ed60678fb4a5a7089416c8258a5a3037416a830a98db325463684e719414b3e1d083eaa59b3df4965c311068e013c19052c78bca3f443bf881f0c394a5e3269296a3a31bbc15a4ae385ba097a56ec0c91e7e018256dc43d08b513f637e84fc95af1b1c8e84aaba4562b6c01548a7914e281456e8ae315562b9c30886170c362b845728ad71d1a468411d824321230f0c45f8adfa4562b6e08b832095572b8c56e8adb155622e456f4ae395b60d4c5558adf86e22b1a56eca0515c61814303860115ce2b5c57286e586ae1bec3724adba58e2b9c1a586c9259e2b947fc8a0515b618045714adb8d9a28149658add259a2b949678ae70c22186c5708ad7234219441d583c715b64a242a0854b21222b7a967c34b09414b363668311114e185c306861915ce2b8456b834b04761b7c37788cf12be3ac407d88bea5971b3450292c715ce0d2c37186df0a021bec56b861915c94b1e50286050c2e2b8c9638ae4a5930c4495952c786921b3418888a70c22186c5708ad723423a341e18e45027e0cfa962c12b0a1a12ba961c55b08694b0635486a309a94afe2b881850eae201a95ec5c30be514de2128536a5770d1c75852b986c6208295bc3471ff14ad60299248a5670d2434d52b19022214c2c886710df14a2626e928920d54abe28e8d96a053077403c9028a55b07740c74f5780aa3d5a955c03101da0664063818524d6017a954c429007d4a9e19a825ca54b076425b9240a54701ec16c80baa543100c806529f81da07240c24ff187ee10b47f8529d8b16073c8ab529b81fa454a3a1c0310e854a6624c83b8a52f16f431a51238ab2448a94ac0c900c14a4e391805e88ff03ac23f84baa33b1064319514b8a9a452a78dc1811e3504962b0812523394a46286888ca51f031c0fa8efd00bd4a361e390d2a34b152c27391a4a50f1434943528b8ca61c0c17e868aa51320d43f190c2a50f0f1c2835285878e233a941c5ef244143f601b90fc92970b144a544fd8d8e13f2931c64b24c547362b091cca1e3030c87850278182409a820c54d20810c362ab830ca40b156c90242398caa08e2283c5590a0d38ce3648e329237016448d471580ae1c5246ac70511a91a1e06c86868e1301c438452818396490293fc3f3006a017a93ec77b0e460174002824ca0f301c483c5195808a3aa217dc6af23290bde17d82f7017513f627e86dca4f701441e8527982960c5419045098a1244da93bc2d720a5461e2849186a4eb489491741078d421a8c083527381a6024a938c5bf078a1762398c0c30e61486690c85e0a4df06f44988172a4db1a9c34f833ea4d71d5c38f4bbf88f2127a271c4e3177d047690b811ca2b315348ac42398b8208e42ed526986323ae28dec6cf2379499e2b58ee6a46f090c91b52538622259a90fc66324ba1a3a186c57308650476925865124a604bc802921f090a0c3408e81c4a43f12c43529266823b0f3490f823b246e05bc08e5267890a12c42ef9265890e3912242c3c5090a12c2931c6610c6945963659164a093090c8244c4b989631ac2a68c369897152c2a88c4aa49301f4924526186e20db4553525f8a96165a711c54b0a9a2f2a710ce210dee388a8fbd1f71f2948160c59204a4bb0b4c16b8634a4b7413431a52599196423292bc2d305114956058846ca4a71584925470d81721c32925d24b2091494632885da9f7300ec7dc524f840e49363818f02a49719442de88cb1c1549261cd802aa48f0d4c5e1524594ea09246335243826e002c40b524181d604da8e0c65120cd2cce1d3842689c7138c2758b3291b7236c91791c09b5702c42c14d959b560dfc6ca430d861a3fa2705c5bd0ca2423431c821f2461236e18888da9bbb37741bf8e0aa47f1234083523b831214e2599cb33166a139c59d4ad98c0a2b6291bce45245648da186c30d247648a484a80d70cc21a3291dd23b061948f636692250d5548ee328921b847e438a908d211243548e691586aaa46f046c1904b0b86da2c2a91ac03100bd48ce32482a2a1630e649154f47a4463d1a131c26319c242c46f150b397c60db45ce43e7a44a0cf2186c04d07ce0c34859522f8d9e4592859c3e72452013403b86510d1a1a4c378922f21660e6c3158e550bb604bc722818b18b148be32883e724521a340268077245e08ec2ea92318c72198c144522f8bb61a9c2df85c1064a48b608d802aa4570c4c18a802aa2b71ab48ad5225862e4892914c04d1e75) (ReplayFast.packedGroup 6 0x343c0598441088e342468683e107be170c98c90390ae611ca132c0dd199a038467c80e51a1202f4059826519fa4e349c5825aa71b02f406e8ccd01c233e41328cfd0166096c05e80dd199a038467c8029039601541f283ed25fa1c849bb538b887a10fc6838d0d1f7e4b3a132c1cb04ca43829c4c2e1089207ac03480e6a70f13446864f4d887e3d329c2c3ed017a342406f92ff19994ba6974877aa7073f445c18cfaa703003c12652e99cee4ba2921c7d90faa3bac921537f832e063a9bec1cd0586205a9bbc07305923bda1f3c3e702be4ddc9bcc1571a05057e0af8d0287cf05740aa83e726f234229bdd0011c950f9e0ad8145087a11046838d0f00fa0e849678f950d9a17bc03383e6a6ef33340be833319fa09b466681450652027c685817d066e0cc49bc8d0907fa01948e3871d0bc64dda9bcc1450652027c8678ccd02fa0ccc19b833119fa471c80085e307c6100c6828f3704da1c749bbcee326254dd61d08e4aa6e7340c1998cfc92df0e7c4b75371a5ce017467d802d043a00d4015839f1a094dbe8678cf4a6db1104687536b843a089c192536999fe33ec68082b3051a4da2506c0290452089c9b3822519fe08c406d80df01ba3404159828d141a101c2ee935326d309c45074a0d844a33fc1468d0b1a1233e42c7802907c63efc2d8827114194d9e206904707c54d960658060a6c7034433c845ea6c30ccc681535f9d7a33ea9abcee519ed4d461c98d052673101c47350e980e643a2997c24f0f323b8c0009338a62305ac68152639a1649860b88d0299bf17943ba8cdea477073467c4775800200343ba4f619ec233d23d3c7a7049948061378cfaa2c30f8c8a4c4d1220b1bdc68650cf82b6340a840c481265d2c5e58b8b2b06ea2dfa58bc37106da2c5a48fd31106e2247a823c4c7097e1aaa7fdd26115520dd455b4fbf8996133c75b4f9da42213a67ce836d12e20dc42744f9da426139c594cb2906ea2df27b5c0c703e93d4626986aa9e83050c0bc414982921b3c26a4e1f8ab648ea6bace1f1aea10b46844e1f885e10a46834de181963e7456d4d73a50617bc01483ea9ad700741f24d4981d61c52699c05307ad338e05f8d7299c310a456d87d78fae1f042104adb88522b6a66fc2cf1ed53376941868899a7032c1fe845f1e96017a667cf0f08b530561b3854f22092c661b391609617198495e4981930209b41338ce09303378c1398ce492f325e4669826b199d25e613682751a6525d606c846c92e30db44a4c371162925064a48de1128225246f08cde92cb174460a495386e22c2a4a4c27104e6099c671494184d6337249fc64b24ba198c345493786da28ba48fc36d1631060e077872d0e521cbc77587550ede3b947a8818291cf011c035489991960f3a294c5291ca921ce240919e89fb1e2c14f4017802e435c27e40218042435c1224017a1ae005c01088990f4a21cc9a8489991320db4473491980fa01ec7df490192021374273895292032504270894891fb11dc26e849c91ef4aec3d244fd80f64c6427e48ed91da35aa27ec97109f9239e27e89190c12247a44cc4fd11ee182447e487389fa43346d988731116185c4ba487391ce13f649b88990a1a21cc379886309fa02d403e802300f6217c31c857f07d642040a88e6a913321cc379802310be0f92439c9370046005c43983e3090213ec25590d707a521ce27e8899126e218c4b2896d0ad2226449b84fd1a9224fc480896d10c625942a180b500ee01e42bf8979130a4d5c2298d551b7e332474f81eb03363fec4394979804626044bc83c7234245241f5490190c601dc00f812b120207f41b1887293031914357807d00f6208442993190c96260431b86bd208d3526057846d0806102409584b2926f13f444c896d12a2152c35880b500fa01ec03c90d712f224dc2b28f410afe1bcc2ad885f0c6e21cc49f89810cae191435e86f912024ae442949378046480449b8d490d3e170c1f283eb219e05140a84d4992da48044b2856921ae25e44a880af0046005c03d8d4924c62614238893f07ae114c1da8e1e926f008c00f86a50926352425f83df126d480603e807b00f23b1429f86f30d4a18e249bc93f12a225b40578023002e24dc1e8846d24012266011889907ca0fac9aec35715ad226601186c526b60f8c2828898a6b7145c362889986ae1b8a27ec023113213f41f191e907d54d662ab86f4a6ab193c42f492392460db44804899a6aa2262311c02f0c464c3c40f8726a6af18fc86b8978a17b01dc03d90bc9bc309b413a82731bc14d5603d90d712f217ec3068981263226128b0c54f22c14d4e67d85d11a094d4612292b6a32f02dc05791969a9302dc03e807b1a914d3e0cd81f6a69b008c00b83d2a697129c1ea53498d460c7a9a3c65308694d162a7854b13b94d0e8668014a683084428c533f81d6076409b533d81b211ba99dc72b21ed4ce638e805ca66f1344967533583ae4902999c0cb24fd4cc623386929d870344761532f89aa13dc1f2532d95c6451c345532b89863e52994d20d00553ebe00d8fae812f012404b532786260c7a90dc65524354c9632a85daa4eb49d4015532389122cca990d2150caa425298fc58d03f143762b490dca63b067c01b80c1010a192487b51b381d6072c8d95273808249ca98dc04b1e75420624090809d1f430c23b8e8ea633)))) (q (q (q (ReplayFast.packedGroup 6 0x3a04330857907d5050e0f48d09059e050c1c18ccd0efe0b1c67c806719fa01640e382cd015a1dbc3eb8cf503ce34342c68f4d0cd607ec405c0b101720df41bf830b1a011f5e0338cfd00b207a468482cf0efe071c1668ef71dfe0cb4128800f0e291dfe0f48d09059e019c67e807500e2028c6838cf70742078c0f28cf51a1a4e3425a84b707c61034685438383d23424167806719fa0e0c0388001001633dc0f18cf5227a40521c1c1e91a120b3c0a1806719fa071c13682cd0e690b1e0f48d09059e019c67e81c703be07741638cf4859f032c06783828287178c0f48d0900ce33f41678ccd262233e40a18407081a341468585e50b1e343c3bf806719fa01640e387d7259e12d440f80ad10163a0428d85790ae2343240fc06726ce33f23ebc1e91a12341c6ba83930fae11620a1d31119f2019c67e83e91a9612d468380750286246c67a42cf8bc631f416783e50732207c6824c7d80ce21361668cfc859f019c67e82cf1a1609b49bd800126ad207e0f48d0900ce33f402c81c7006a49fc9ab871d04921d2440b8071001633dc09a81e319e90b3e0338cfd038e1014682826d059e00d46878f570eff01cc39cc07519fe18bc68342c799ee379c166832d0e7107a60338cfd016207a466682c704ce33ec2058b82858f0b1c68081e9199a019c67e80b10efe207c20592e127061a0c687481f83d23334058884d003a1cea3bfc1e9199a498c3bf8c7d03d233340588e4f00d6207c00e884c903f07a466682c71a0231f472e881f1a0a4d4c1fa861d0cd64b8263ec1e908163332163c1e9199a102c163484d8bc63932163c06719fa0b0413581e9199a071c0588e4f00d62e0c6829353003a33ec10b92e118fa296c1fa8d0b1c96057472684b519ea178c974824c84bf16b468741e980ce33f413682c7018e33e40ef81dd19ea33dc19681e91ffe1d4473b80051d961c8c12f85e326250d0e3418472858f4464683807500ce33f41368fed1a1a0d0c0e3936b1e6e3d0c02e8d0519f6001472985e3109a42141638d01209a33fa9b5c07500ce4dac67e537b80ce33f41368fed1a1a1004032936b8e4241c288cc06719fa09b41a181c722320fb42018d05006a0b3c687935726cf0b1c3178cfea6af019c67e8059038e3b4c0388cf703c63d82167c26d059e337a88cc3a100ce33f41368d4b1cf2178c88c8d05006a0fe4030871d1dc63bd467f930d8b8618bc2f951199f2a352c058925508de431432585c311310d0e0338cfd04da02c404f91191a1e3fb468684431a0e0d0c1f68d4b0cc211ba1a1d1191a1e027c1a1916f8e3a01927f6c06719fa071c7f65119813e02ac0338cfd038e111c68681e71ec141fe1968cf486871e0404f806719fa071c1a18d0d1fdb079c8708cf48687027c055806719fa071c2218d071ec2078c67b862f19fe086c1a1422987fe08a2654c6f30d252b8e06680c9070733e49888ccc85270b1488c425f80ba018c06583f91a12089e7298d0483d3077c0ee935719e9019e033936115c5019e0338cf503d2089a033d26100cd08a621f8f56844f33e40f08d0d044e4a0c37b8d0e844f33e40ee8cf7044e02e405a8ca9043a089467d8cff06b6080410281ff1472262c516854f06ce06ac3b387650dda1ebc14989ff22de0aca033ccf515c60ca49888cf9044e071c0bb832f066a0d349b592831a1e019c1688d01019a19cc1bf82f514a61e543468eeb26f612d409d4227844e33d48678382844f41fc9698cff00e602e412c8227045200a400d825f00ae02c41c1931100d633e41f685ef26ce102c6878d0b1a120b2c2208671019e163c7f6930ca0ff0d246814383999a02c405c827304ea33ec6818d011d7a42241998cf503d233e41c1907f06160a9498c539d8cd616b2854c55d09613cc62238441088a34346848d0708124caa571c0b926d6096239cc0710e2907a666681e91a1e2b8c139873919f52b8e0f48d0f1e620ca42f78ae29e6307a46878ccd018e071c8548cfb00663cc402e8cf70e3a1c7c0f287490f6e343409d8135096a12dc0088d0b0bde0fa481692cf0812341468392a91a1142a60f487391a1d40e62f7866883d3333406381e919ee0794882484b90963e0e969807319fd1ce605c85ef211107a60f5813302fe07a403882d10cae333439c8029045208741128fbf19f60fac13985f110963adc2228f831a0d1ce607782d10172333439c8441088a342468390a92071446633982f4a1530e840e380b9002e333475e8329215234140298e530806492491285e9245e0f8a39cc0ef00e2071c05c8738a07333ec01982731e9e3cc27c1c52f207109961658d0f057e34042f782649f030b0c68080e51e3133769698cfe978b075c9bb4067a622037416a825b00ce01ac7c180dd00d60b5412d86cd002e0cbc1a6830b22323e042f78bc5220a343a5e2d0010bd20f7c66e802b0d561c04248857a80cf340c0238d0502e2342c1fa80451ece4d4c1a68067178a0db45c5539b81c23dfa9ccc43d272f0e4c210539588164c1c726539388163422963ccfb26a64b1a9c8c37f03f54e3e16c8cff00e60b5468082dd1a1e015c15e80d1088219d447151619a1e19d422080d10bc60af425a83df22c233d402b81d7271a33f416c8cff211e203432f538d83ae015c1968fb31dee214477f800f04a13ece005800d1f6545861f09160a717) (ReplayFast.packedGroup 6 0x34246668cf9039604d438a8e7700021c8c49a40ad80e61cd467a884d01d2009403381d7015a34040c38cfd05aa0c6438a837b9952343c2f7825a86330b540128f4e84c3379c3be40ad815a33dc0828103004e00940c38cfd1ebe0fac1f284b507da1d7439a8cf503ae213407481390e961d4473b8ef90f461c8c1bd902519f24c44666828104fe00141748060830f1cd467a81d7109a03a4013821b065a061c3c28280830f3bac77f813d1f421a42056c73519ea075c13b80e902fe1d6c0c3851b015a33f41358e70815b01cc426873519ea075c02b817f063202b473b908f101a009c01282611a1e1e0c2f18fc68f071cd467a81d7109a03a4013802507d612d4428875d86520972130c2dd0bde098218cc735004e00943ae8eed0bde0c6491f83ea8ebb343c2228e811a0d1d6e39a8cf503ae09dc0398057109a009c3ac875b0e423bac056875d19fa1e0c16e8d0f088234244be8e531c9a34148118ccc92fb0b7468784411a12009c9c58e4b07c633341f692fe8f071cd467a80e9004e007c0128067017609842f78d0f088234247d293851e8633e41f191091999098613083eb065212d44be475d8eba1e8c3c387591dfe086c196827b04960ba47cc4735909a03a401380fd01fe040467b80710f063dc439a8d0f05ae0b6c16e8d0119fe33f4571835b00b23a0c8728d0d1ea2341c65e84431dc13a0e39a8d0f020203fc80347358f061cd468082d305aa33fc67e8e830eee3fb42f18ef5219e09b46664e8381fa33dc3c187351a020b4c67f835b05aa33f410d884d1df20a0239ac10101fe009c012873519fa3d7c1f5814704b91cd61358ae31ee203f467b8071109a1cd468684471d0633349888cf900b22b8c39e87171ffd3a0e7b8805901fa33dc038884d1dee1c847414f5b8802342a741c027028201941f683e28e6b2b8c42680270032009439a8441088a3a0c6848d070bc613441f192a126ea0fb46828ccd0ce6408c96387250e2e20741798f5b0c391cd602c8ae31ee203f467b8071109a1cf438b8735199a4c44842ccf91fff19cc41e47359ee203f467b8071109a009c26883eb07c6178c1f687349ee303f40e98cf68f073dc408080ff200e1e0a6f3c06704d609b46808f7919991e0e01390e51ee23ffc07e8cf71bce33f401380ff02024464842875b01d234343c18d07197a0d6c67f862d0d56134c1f5478399ee0164317878319fd44668728d0d0886341c7a8c3eb0c563d42872c4d107d542167b88fff01fa33dc0e98de719fa0164038810101fe2134013801f00ce1c8c05680bb21ca3434842843d1a0e134480392cea10b009c07f81011ee21c8c00f8067017634247ae9084a1cb10fc68480e5210b401c1f293851a013ffe00f80671ffd3dc600f80671ee23ffe05e80ba9ee33dc47f6c141004e0faa741c0ff01fa111c2228d0d1a0e3a0c9674f719a1e379c67e805901fa009c00f80671ee21b2c7f684470882343468485811c720f8a7f6cd0f19ee074c038884d015a1d6c3b786f71a1a074c074801f00ce02ec2c185810a361614107818719f20db40fd4f71820203fc2e186aa9bcf4d846f34f5f8bd217c43554ed9804e009477685ef0c560c647af484d9db20c64426802705a20b246878cff0bde18b47afd22f07d53d0e00f80df01753b6642682bd1bcf009412c425f999a0ff42c48de71a020b3c12f92fd00ca33ec136909919f9097e21f82cf0e4e1f7c22f866b0ce2097a6f3cccd07fa162421f82cf25fe35ce7a59362995311042228d091ebe341a4e3c1cb01d2000c6f3937f138d31f60eb872100ae0b3c9bb8cff0e3a002c40b82cd19fa17bc8554c0d83ae015c167891b181a1c743908749027604d425a800b103e35cc6874c0d859e24d61ff805e9237075c02b82cf0002000c019813519f63bac84c85ef1a1e207e22082d11ded206e134929490170fb42c787971a1a10fc9b1479787420fb42c784d70892105c9b184411a1e18ac74087970a5e33ec022880b07d648ac803480b899e465418a86aa8f370b3c2248d071aea10f422c479783d61e5c91d880a8f2f09c411883ed080e34149a986790b1e0b3c224837f107a1e543cb879b10361dbc3ef861d21ca11842f18cf5266e35d2405cccd04de0dfc72c473980ce0b5c00b8f78842f0b0406681cb042e09343bb8ecb0f6e202c686843f126a43a439c480b89864cac8a683e31a0e34141c892a88faf031c02f477f859609f2133c2670742341c1cc8d0507221dfc6848d75087a498468483f1059e4c4467c8d0b0b1e302422c87d90f7200fc67d8e5d1a0219e46068701195216e23bfc26701be4c1a133d31119f20f941f184b5098613446858cf504ce33f42f78d0f002e0b1c1c1877f1a110e0e2208382858f019c15e82c5058d1dfe00b806701be393c5c192a31e323d9c9a993688707072c02b82cf0b1e19c41fd924308bd0b1e7bc8d0084cf4c4467c83e309a233d40e584b507ca178c0a181e9865a3b64989414384ce09ac67d8e5d1a01019e0a18ccd00ce0fb40f48d090162340c0b88d0b11ce0fbc682414380ce07a41ff8d0880cf07a468482cf00ce33f40a1843f1a1a0b1c666826d1fd90b1e0f48d09028610f4683843f1a1a0b1c685840d26550b1e0338cfd03d234240a1843f1a1a079c67a832d03c233e40f28de7087a341c1d084411a1e0b3c2c78f711016)) (q (ReplayFast.packedGroup 6 0x1034685858f08be1f7438b8f191a0209c414682f2858f35ac035426781be4e520a1c017015a099c0a18d0104d609c467e8cfb1a06011410e802b07460e9418d8f5f254e1aaa0a1c267002e0b1c9888cf900ce03747b68f1919fe33f4039821b219e01640a18cf5039a102c1968d0904a20b3c77f881e84cf005c033877719fa099c68080dd1e31099e9888cf90dee34340e6837f04ce3424220867305c2195c684868d112622447614777a20a4c4467c81cd002e0b1c9888cf90eee340457186730ef220f2133c40b04cd1de602c8017015a1e543c88eff205e09347e88d07042a33ec1d0804500551dde00b82c700ce03747b68cff0eee0cb49b747779dea1ddc3e080dd0ef23bd43bb8ef904360db41404779815a019c3bc8cf71d72146c2998d07088a4d44211479790f64c4467c81cb0582016433c8ae3002e0fec7a68d0d04ce101c46f843d1a0e1e5c49ad2df0fb9237e16080591cb521ee9888cf903960b0402c8ae300ea02940068d07074221ec68583fb26c61f649218eff096a3e7c126487b80ea341c05282c115c610347ca8d4b096a178c9c6485185ae3de23d1c0670f460b5440688de8f47214468583fd1a0221ec1f584b509a23efc67a87a30e3a1d2412e832903ae04ea43dc8511a160ff4167802907220e641d08d051a0e10f49108d0f0cea3382428d14d07fe130c68283eb259e00d40118d07109a340413a86791bc12136033880d1e3120967b5937f19ed206e0e683291a022b8c056806706fe206c6818333066a0cbc67a9371138e429240dccff00f233dc1ad887a901b451c0728d091017340c3cdc3290666303467a477d806602f43eb806119f209bc0708d008ef709a45718f488ebb33d40eb8f6083d333340638cf926f233d45718d0105aa33f4196826d05ae343c2f282d319fe3bd4771871d0ef639dc04d81e9026a12d4001806307da0fe488f8d0486e7019c39287170e3a015400b80bb1e320b746808d0f15c609d4817837305251d6e0e790748ea34b7c39247358b164e42246c48d081211aa246c13302e9061e00b8067030e0e0e16b8f5c830f33e46668d01030e019c4128cfd070640d481c438399f233340c380670b0217bc7df825a830f0b744128cfc827b14cc2134139820604147af40ad82721cd467a8383091a33340c3813d02720ca439a8cf500ae00942f78f0d25a6343c6808cff0ce62b8c13a81d7015a423c1b5871725b5123609e85e302720ca439a8cf5004a4c4467c81cb065a33f4246825908164e3c684448d8e6a009c13383e31cf2123493084d4830f061c66680a9027a178c09c83290e6a33d40138025065a33f42f792d304b24e2c9c78e4b1a110dee03480df04ce342421f8d0c830f061c09c8329003e0094033837b016609d41368d010d233c6467e437b84b20dea0c3c187013e02a409e85e30e6a33d442680e9004e01941f683e3096a04dc73b927d19fa17bc6878f311eb5061e09c873519ea061c684843d1a0e1d741c14187804e03a4054873519ea1c743a48137096a0f8c09c80670812342c25b8d0d030e340413a869108ca1602348c7250e2e027c09e813900ce1a4467e85ef2546343c67f829306d602b2348c1390e6a41fa0c3c73519ea007c0338690827b1cd467a80e9004e0fac1f284b5030e34242058ccd027a02a404f81371daa1e0a09ec1871a1204e439a8cf5003e019c09e8d010d23039478c8383865a33f209ec02707ca061c684840b199a1cd467a8ae303ae04f20c3c73519ea075c01383eb0e6a061c66682cf07ca0fb425a8cf5109a03a409b813d1d0e39dc68387230eba01941bdc26d19f9061e01383eb030e34342618d0b07ca0fb425a873519ea2134074801f2622101c67c8d050396163c1c181371a1e1d4c39c87df1a02202c3cd4187859e112401383e507da0fac24684b50e6a33d402b884d01d215940ec843f027a3334988840d19f2342c26a85b112f6490c41f858b0d8e0aac2fe896a827b009c1f283ed07d612d439a8cf5109a03a409b897b1cee0004949413980321a441bd8d09027245d46664139830e3404013869107c6123425a83e50e6a33d40748139098634340ec813d1cee2b8c2f1873519ea213497d8cfd1ebe17bc0818d0f19ee111c83c4139830e340457180270d220f8c68581391cee1c8c20092fe830f0dec68480270d220f941f1801f00ce061c0728f5d1cde3db49c5437b804e1a441f285e307c62134167875b1a1a130c6858267199a1df409c83fd1a021d4473b837b1d961c8c67e805f000a09423bec0270d220f8c3ad8d0d0986342c09c8e7707fa1c8c3d1475b859e009c34883e50bc60f8c24684b50e6a33d442680e903b210fc42880711f6633dc67e81031ebd1a461f686911cee1c8c3be8ccd0eb633f41bd8d010f472b8c97f478388063cdc682475d88823b64687437b804a019c0c382d506f51d6e3be8ccd0d2239dc39187511d960fb4426875d0eb6340404f81868efb1a443a987df07da007c988840b080e103467c8d091a0a342c2c7879b101634040c3873926d91d6e1f6884d04da1d6c030475d84d2206c3adc005049504e639a8cf501d212d409c46918e6a33d407481d702690c6613687750f31061e39a8cf501d2061c16b82d505a6343c67e8cff0bca1a4476587512029061e39a8cf5109a03a400f806701763d747bc80bd01c2) (ReplayFast.packedGroup 6 0x91a125ca9516c20aac123c247102d089e002815701ca342400984c91a16134468681430bc6097a0f4c005002602cc2668d1082bf00140ab8013028633340af8cfd101a1b2c0f48d0b09823adc786815f26e507a60098005028633340ab815f19fa2034365871d01ca342405e80af015a0ff43be927f19f63414784821d067225ba0afc71d02863334136800502ae03946848013017a050c6668fad0992342a0abc0130992342c0a18ccd0802004c2688d0d0992342c0a18ccd1a02055c67e877b0eda1f640af8d09087e16249b1415f8026134468684c91a16340400280bd01c633e40e7873482af004c00280b3028a13342698d108027057c056806702960f9c1948005017a050c66680131a123e940728cf902fa34041998337066233f48e38269058207342f1932e8027342c056806702960f9c1948005017a050c66683fd002634040708cf902fa1e6c19b833119fa471c16681cd0bc60c62016c4e109ce2f62009c14308920014170937901cd0016140800503ae33d2002c28d02ae342401681e9002633f41608143199a09a4056806702960ca4113871d1dc6092c12780050bc64b3c7d18d07049a3412113c28d02ae34240a18ccd03d2004c67e826915c6089c0328d0507da447a146c28103ae076c163428182ae342401681e9002633f41608143199a09a45718067051a33fc03d82811a0a00d41f982271eae1c74392800d1dc61c5c12580bb05b6343c1b8894a85030a3467f807b02ae342401681e9002633f41608143199a09a4571805500ce0e641408ef700ea341c05d82db1a1e0a4c2f191610eea0b3e1f68f948527004c67e85e505550a061468cff00f6055c68481e900ce0a041f280bb07c60b6c8b0428d82ae342401681e9002633f41608143199a09a4571805500e643a477b85e30e42089c682839907ca0a060a18ccd03d2004c67e83ed0ef5089e01a83f326c9055e01681e9002633f41608143199a09a4571805500ce055c00b80bb05b633fc03982811dee43a439085e32046089a0abc1571a0e01d4687802d03d2004c67e82c1028633341348ae300aa1794140902f0f320dc43c882928503019c0eb81db039a33d46868cf909a208a62d0858082af343c01681e9002633f41608143199a09a45718157259e352c1f6875d19be13440ed8d0c82af004c0338eef03d20b8416f8cfd0582050c666826915c602b42f1815707be1d740a586cd2619055e6878f95005a07a4571801319fa0b0425a938d229233d2016c1e9002633f41608143199a09a4571875d0152050c66681e9002633f457180ad00ce0f9c0a584c909a2342c68684010ef61db468181570e6a33e2009c373059e0b7468781e90026342433a844105b233fc03982bd016e2b8c0a18ccd015a019c1f6869119f60874140802d1a1a1e8c2f183df04ae052c67a81d7271d00b60a18ccd00aa02b40ed8229102e00b43ea828c8503050c666827503d1004e16781e9028633341b9827505ba343c33982bd05ba343c16c8cff07da2b8c0a18ccd0e7245bc0398ae30286333402a80670f021ecc40b937d03b6074c67c83771a1a33dc2d0857f0502436c28d801322aa341a39cc2bd05ba343c16c8cff028633345718445088e341c68684031a0a408c38e87250e2e20f417a8cf906fa16847ef81971fb6436c67b4691806609bc030871d0f0225521b9c2cf05b233fc16e8d0f03d22b8c0a18ccd04ea19cc1b9879319f50dee8118d0486e707a416782dd1a1e19cc0a18ccd04ea0b64056821d06e64ad468283f914be4c646a54373843a07a40a18ccd059e0af405b80ad1a0e0dcc8118d0500a60e6401542cf80ce005c05d41e983d23402138c03507e63782133d2d31e120ae2126c44907e635d41c99365042f1c743d9842083d3050c666801703d2178c10b884d19f9085e0f4801700ce17947378d0e83d3005c0a18ccd00ce07a4136869083d3085c687801702863334033824d19fa3db405d8cff03d201cc77a8eff1dc61c740328143199a0fe42008d051a16453479890711a19093600b80671e31085e00b80671cdd050e0a18d0f0e72340412680df1a1219e410b8cfb04e24c4467c893504cd085e10b81431a1e1ce4680824d01be34240598ae3262233e48448cfd00b20b0413390cf19ea072c0348d4b07d2341c25a843d2485099e10b81431a1e1ce4680824d01be342433c8ae304ce01a41f242c7a70e33d2146c02b04cf0e641d08d051a0e0fc456d421784ce33fc0a18d0f0e7234042f78cfd04d617ac2f1824d01be342400b931119f202b48678cf52712340c1468cfb042e342c2c78796851b011410f802b06364002133c1431a1e1ce468085ef19fa09ac16085e3049a2b8c9888cf9219e33d40e5837b21d109360a18d0f0e72340400b931119f2019c05d82bd05ba0b6c67e8cff04d6086c13385e3049a3bfc3ca8f8b107a33ec33c93931705099e9888cf90286343c0e682db19fe01cc39c8d0105ba33f41358059057a2b8c1338d090cf220f43ca87911dfe205c7b7843d087e0cb46838d0d266e33d20a1c017015a050c2f185e519fa099c68482cf088219c41468cfb008a0874844802b01660e441cc83a1058e341468383ed19c10a360a185e519fa178c14680b3141a096a146c1430bc6099c684867108820b3c2f28cfd215633fc1658017262233e403382c707da))) (q (q (ReplayFast.packedGroup 6 0x276e1d588ce938f15748c3426f8e0609ba14dc643053526961a48aab024e3ac22bcc0bb0af2387a151c3690106155471f82a293471b1c99186aa92fb18e4319896f85b619a24a5c0731db924d62d58ec8925f01449a5491b86963fe246fc35509570c7c35186e087a7120484b84ab00a20e641e948db8622236a46bc12302f9230e01d83b925b2021a449c6131491057e0af85f291231384876487b83ce16020f4c4d903d1213620983ce90971c0c82b4825839607da33ec6810cfa1bd240fc81f134a0d7c4d1481f86ca0d844db481b86d20d8c562480d8d6234c2405c445272d1f7680083e28f47035404a479b89320452139c2730ba2018c86383bc8f33110c2c585708f2f0fdc3cad29d1dfa1f5a3c9cfb51d9e3a123c8c0ed0e851e0e2218f168e9b013c02581c284f7086c3a6827a8efb03ec8b8477ba4a647923bcc65321a91dde1b1904b1d691dd611f88c28ebb03dc0c8473981ee07740c847358922123c72246918e02415a260cb111649126e72a8638891b194c46b4467804a006412243e786c640da1bdc64b1d024c521b9c5170d921b8a1a2c66301750ce62dd9168866b4b2c95b432386220d24093832286670d247fc4331809e01140bc432f86220d1218cc311256e0d1c1c5838d213a0cf2181c36706be26ea16fc07d209d0b66377838a85ab0ed471042c78ce20b063398e0885271b3419f428d83ca15f2140d2210c6909be17e838a84db194c237426989f6425a132c3150236428a130c3690c92276a12fc3690c92020c2aa917e849f195c94b424b8e8a0442112c22506e20dd4125424d81de3caa125c6a31e0a2df2113c4dd03d10896366869f044a092c5af8227078e434c5b186171445092e366824a844b1b343658b4f0d3e2d2426e906b106a1f8c1128b3e849718445114227966a047430a8b62844b11dc26e86ad0aa2126c1d583b516be176431e86551e3e2abc1b08b1483d311dc1da85510935061e00c811b18b104c611e81310649057e353869f0679055e21f81db102d050e37881c4815b0b5c341830880cf033c7fa401385aa3c2495d8302800b019c194815719fa004c67a80ad000a050c7848cfb04ca33720a1c15f1a01019e0568187000a0394684815719fa019c0098cf50286333405680ab014e02f4168891b1a1e017438e8c7d21bd019e00280b3015e019c6f38cfc80cf02b400280af0286333403382c31f023404684880b044d061e1618d0082bf0b0c056c013000a02f40a18ccd015a057c0c38fa5049a1d7467e415f849634040a18ccd04d2057c67e4187815a050c125800501ce061c6838cf9002633d4666822519fa07a438e87491dc6093c23384650919093e7ca8d4b096a178c9c08826830f004c67a8143088a110c0c341e999f2089467e801319ea050c666824b000a039c68080bd00ba07a43c180031a0a394c88f85e3096a4bec73b8826844b089400280b326be050c666824b1a02001405e92e70e4a1c5c1278f8b19fd093e3928717049634041128e3d1ffe343a0afc24b1a0202b40a18ccd02be4802125c0ad0152004c67a8005017a02cc0578143199a0394684824d19fa379c8704225815a02a40098cf5000a02f405980af02863334194822504c233f2112c3290152004c67a8005017a050c666824b19f609346848fa501ca33e4680826f1de2206c38b8225049e4a0c687424f800a093468480e51a023e94842424d8286333421f84411a1a343c2f787a284970014059821d0026050c12d85ef1a1e11047988fa502e9061e68781871a19057e10e80050166050c666825b02be09d4680415f800a02cc0338ca90bde343a056c01319ea001405e8143199a075c0568f3d19f902b60098cf502863334002815f1a02038467c80ad1e1233ec425822782863334784827319f5057e0568143199a057c1378269044e33ec10e8cfc82bf001405e8143199a004c67a81d702be438467e415f815a050c666815f006633ec10e8005048f02cc12c415f802633d40eb8143199a015400280bd02be3b4a0f4c143199a00d40f4415f815a004c67a8005016601cc000800d19fe057c67d821f044e07a438e8ee321d63af467e4227800a02cc0a18ccd04d2096467e41e9800a02f40a1805d1999057e056801319ea050c666826f02be33f4196887682bf3e0c056c01319ea075c00280bd02863334056832902ae33f40f4807300ea002c67f8d07044a089c68292b519f6057c68480e5048d057e056807319fe089403a8d07000a4ad467d800b0652004c67a81d7017a050c666815f048f340409a8ed525cd089e0f4800b00020ca40098cf503ae001405e8143199a089c68080e51a120fcc852805e844f07a4005801319ea075c194801319ea437c0a18ccd0e3a408a0f4c329002633d40eb8005017a050c6668055102e3bdc38e87691dd6089c0af81e906f63402113c01319ea075c0028143199a02b40338d091f4a039467c8d011dca0dfc41241e9802633d40eb8143199a001405e80af015a057c6808d03065e0cd40f48cfb006609bc1ff8f5683d308744b7415f8286202c6664157802633d40eb8005017a050c79e8ccc8027004c0a28157002600140a18ccd02be33f440686cb03d1057e002815701c233e400984d11a1a073c0728d09087e1324685858f028633341fe913502be02f402a822704960f7c52c8b35125e) (ReplayFast.packedGroup 6 0xc549568db1033a099c70080c31ea5099e0e18115075a0c8418a92ad1b623ac41458d85055e0a941338df904f637c21d6cd711a8e00dc0e18d8501d604541d68e0101c2004c6f890150e963b3445e810e875b35c46a380371b0a0eb472090451be202e4196893b1b6206740758fa91dc924ee08a901906410eb66a38d71038604546fc83ad117b06746d892ad02060c821d7c5c3208d0eb614780c31ae200dc6c280eb1ea5023e08a804b12fe023a0e1cd711b0a374c08a8eb1064e0eb46a381c31c2622f40b943ad806e067c1d641159ae2065c7588115064e374c49d8d85075e351c01b83ad81820eb21d7c93b075e045445e81769277045449d8d119c9a06f249dc1151ba60c8418a8327075e1aa43518eb102a2465475d815d024a384c49d8db1037e1bc42af838d0dc249cc15482ad1bf238041ad837f170a37445be493b87b624c21d7c327022a374c75881971ae233ac01880c7075a3614725893b02f90eb60e680eb021e3b443a0837f0e920eba08ac115075925fe6b880b301ae03540698e011ba633ac018897f032e3ac419086a90d46344480b8df092ff03546e98d7101a633ac01880d71c0202f470a8d85203636c40768199039225fa70ac0d51ba635c40698ceb0062035c70080bd0162072c6b880eb064240646d8819912ff0dfc76848bd881a3aea3e2c197224d070e89384d70266440a08acd71032e3ac4193832102aa361407581151a8e070c01b828b021e1d043a287490e5a021406183af9c023c241d7411582da384c0aa8d8501d6015c18a8221008a065c03b81af005636c41c89273055237e408a870780e200f48a287410eaa1c1c3e2821b1be11e6e01880c700b90eb667583ad1ae200c419083271d62065c0a88e4b035e05646a38e1312fe343c38f8ecd0f36385470743ad9ae233ac0188eb1032e361407583ad021e36c43a087490eaa1f1478e8df08f8b4b4c7eb8df8875b35c4018819701d6043c3a387230e8a1cb43a0805506420c9c7588079035e351c03780bf1a1e0214043828b0f8a38547008e0f209a3c241d68df9117a37c2725ceb102a235c46d880ed00e200c402a8321062a0c9c1108197021e1d0472580bd017e03246a38e0100960ab4009904d005637c46fc83911179392e6b88031032e36c4076810f0e8e1c8c758815100b60c8418a832700be044c4bf8e130992052c0ac926f01623da270ac053216125fe1fb8e4b00a6383a0e1c321062a0c9c70a81c31cb635c46a3803704421a9c0cb80eb1ce2374c0e280c10396156c3e28ed112fe38041be870c9ce301e40228197048a22fc10390d30f8a0c1470041c39a8e35c40de81c302aa1bcc3788d85032e081c3e28e011d223ca41824e159a8e0c9c0cb8d711ce238540de81551b0939c66a38d71032e0c9c70a8e5b9b0a0554726cfeb0329385672e8e010f8b03ac0618037021e1d043a287490e5a02141478df91c820ebe80a8df082270c9c190831507da044c24a823f1ae20ebc675815d1c2612643e243af86420c9c11e8eb102a20c5408983af1ae11f161e78e0e875f392c709803124560e4418a84c9216224ec1d0814b02b2383c6d88e1103ce374c1d780ed1c2a06643c1810f0e8e1f12725c3f7022b42c470741139ae20a2c1f68e4b19d600c472681150226065c07580ed1b0a406c6d84e4d85160fb47258ceb00621d143a3872d0e4639346e98e5b1a8e02fc0428197033a4ab46d84e5b85160fb47258ceb055a380413a91149c9b1d1c39187450e5a0a2c1f68e4b19d600c4063902700ba351c15682751c01392e75d898f1a8e374c813819f006e4bb43964e3f8de61bbc8f642418caa090411c88be9c7b1a8c35385f2960338f46288649160138f6323864515cd229e3238645114d33d63208840939f15a467a498f81b62e0a2bbc9cf0c0a263a0a4c5770291090612085d89c43199c8104241a0c209042f04e099eee0db41ba89ac9bb702fc7db4dd189ce2dda6e6cdd11b9a19cc6ed4dd18cf219c46e84bc194d618fc53742c9859a0b246f44849891210cc80d8848970f13ec28683e282532f041b68b8682330464094802a982b072460a4de783924aaa3cbc0350f2d37860e5813a9b271afc8c74d7581924bfa398c1d30e6124d620489349a6310a49cc4aaf8a1a2aba1a1c0e50685271e38289c68ef31c0c3bc437386a20dca4bac2a91d4916662cc897490a301f442840ad81ca02b22e3c5c725e5343e05f92e29a1b00bc9874d0b83324a7a684c55920bd1ce60d687389a0f19347f34d058c964c52681c06f25b906560f181949a0303648154cff82de487267ec6b11e3d33ee325923099f3192c9034cf78c86364a67ac54b1d413386325921e99bf15348314c138a8a304a18bc317234d307e3079176983330642b58c1e99bb43bc9204ccd81aa40aa65ec40308d932a606a9110851b14cc1464c7d809e3aa260ac0c1269d30360e892f697b3110c214858d223a47ac4214b63851e4be239ec05703ae1cf246fc6ff11bd1d3e1cc874e84d304ac134494b92960d7227cc1f318290f4e27c83d296bf1b1c27c86dc966b194c80143018e060c0432893308fd33a2c876447f88ee1ae4273854b0daa469441a883310761f8c3f4881511fa430c25d847f0b2200f40e5810f019e1d147c94ae389060492557c129079212ba506c6b120e514862a481810a41)) (q (ReplayFast.packedGroup 6 0x1bc473142c18ac212ca156c69f0d42142c74442a98856208a149c04300d5096633886791c19086e03c91628387070c8f8912d184a186c54e41c3838630b49808aa4838744ac896860d14c106f69918f94802708740228013043601ac05990891ba20114009821d1b12086a0b8c06f00ea34820b5c0711de5056e2978b328027004c0b2816b2282056c099821d24da0c7495992cf244242ac31d416b808a004c10e811702d60f74015416b802601140b88f7d02ca05ac18e80b7217a0a4c75e416b82b604cc6e8801302ca05ac0b0882d1e120e2416041718026101c0b2816b02c2233c8d0823f0dde23e41c7897f234220b4160416b82ce004e6c681c306a6070c009897f06ae484209cc2e905de2c1a082c6af0d6231c2009c1c302e2004a068c43d085611647878088802713a402281051efa0b740ad821d0a6204e400980eb01de359a009c4070026011410e81c302d60c6c7af85f11d0204e41ef92830516178c0ad8707032e06f415682a9069215ec12c8ddd057a10fc6ca870901a2033c6e7470980ae1c2476f8dca8e0f04cc3839127142e23b458d88e31bbe35e46ac8dc30306409a471c67111c52c6e50b88ed1b76386c6eb8d4d0306402a50bc0c5019e34b2471c07505a2110402b88e28be3005c24844e9838605ac022821d09ae04e429885f1037e1584274413980f204e22f8c1c3043a101c18d80130892135c0228f5f250604147be91270be212cc71786f30de201ec05b9197225e0ada2f8c4d70a62070c274c34909d1041636981c3080e0c6c0b588cf047e18f43799273038a17c4259853107be0f747af8a17020a0d247ce4a179d8a1cd2082c9d109260414476881f22b517c60b881c28bd3194c7b94531802611240e1821d080e0c6c0b580450b624a0c2f885e907ba3d7c2988b1b0de61bc42af88cf0d12449c7be92d1142d2c6e203801308920f742f485f1043a4a0c0e1831b02d6011485385b9037e4b4437788cf1efa449c50bc2b700f6354c2139020932f1574259497f82b604cc6e842dd82b604cc6e8801308920874784825905ba1a344bf401383860874203816b008a05c41a4835306ae3c2412c8f33016e0f7c6b88013142e4684231858124222c6c58b8611132d2c6e5888f9d12e215ac6ee4a1783860d241ab8353058125fe4cb8617165d0b06160921112fe185c4cb497f86da0dc430b8a1685832cbc1b683711635004e022821d080e070c1a48259016e35c40ad813307be0b747998f0906ae0d4c0b88069063605ac34685f10bd204e46a980130b0625fc2db84b710720b047144a7fa37a49d24bfca7f0e963b346b280eb228a38144bf8dd49acb35bc4bf8d6894ff4cd46068d648387087402283210622096405b85ec82b7087402281c3029e056c6d8832101fe0c4412c8151155602e41f0814a838708746de81c32226450491083731b1e05840b28d87071235ec53f8d829af735ec6bf4d8f838636362e9914094ff19cc6018a7f180d070e10e80451ba2096405b81c302d6058419085ed87ba48aa0e1c21d080e374478489b7008a096405b83df1ae202e42f6840d081617c42f483dd2456354c0e1858302ee16dc1ab8f9d1b1917b616e85ed1b1e3af26dec40b1b7937463668d8e9b7b0874941868d21323c242f88d8f86223ce26c6cd8f0dee36326d8d1411b13053c2e94d85893200f41de4d7b86fe360a6bbc19722a535c671792c49aa71aac248c491091e00aa6a3c4e714f50e9e1d3925282730f7409c802a802737640098d7694ff18145294a1989ba139c53f49b786a60e224cbd223143120b673283732281004e0f587071b1236f407581990026354c4db8e0706fe03340fa876d0ed63bac3ab882d1fae0ca49698dfe802706640608037132e060c042837f0516004c7034a15954a28541768a5498bf2ffc8f78c06936f0ab40094997833203b406080371da125fe1bf8a4917de185c5f64293a132053c149493b8b7a38844be44a3894639b245ec54d132d083e10780e69073317c64e8c8709b231d23cdcd0b24d61e6a398c4051a951c3e32785cb050a18d2383c1d703a607346bd44d580f6453a1d6c0711e690abe25b8c0c848f032413a8f3f2045086e123806a8387010c994411589121352089c64b0d15030e8bd85530aa22762047ce270ce6381a02ccd71022a070c80d8db101da01c47588327064205441108315011e380477d904d1e12351c6fc8df1006e067410d80590226030c1578ceb075a0e4401580531c1e1c1c0a584c90e86384a383c0b90162077c7fb870c875b03b40388f58855f35c40e18115203636c403880ed1d620c9c1908151011e380477d8d47033a3c246f8904d1bf2086c02c8113062a088435186a9008a39748ca815d201e0e4470988bf0e0e383a061c0c10185044e01b828b047a48ac1c8870f0e5a021481380c3817e33ac0aa8dd2811f0c9c6b881150386406c6d880ed0586074c089808f1a8e00dc0ce80c30e6237e472090451be20b6c02c8e17021e1d043aa902f030a384413dc51b1d01044e1938115038635c4089901b1b62074c17080ed04f633ac0aa8dd307120664066837f136e3b441ad80371bf20aa46a3427b81da00c4064883900be374c38f8ecd021e06746a3826781aa45f20e1c1150386099c06a917d064d099e1938d711a8e00dc0e18d8501d604541d6828b0642) (q (ReplayFast.packedGroup 6 0x15dc27a88c515b2280a27aca570c0a302a12bd271002e1764352869f0acd0526234865124e2005c2dd825701760f8c24084f50291307660e815f047e30740af86510bc2176c90c86a700a2428a60ed24b02bd2e66356861b0c0628444cd88c514d904fe27384dd1871004e0af813f00250a0685582808647005c5cc413f8ca2005c1a48323048608ec09f909121a50c8e1a485db064604fa5ccc8bf20c21762568c3c7235d1a6e3028bac827f005c936813f20c1199600b8bfc869b2e642708b9a84af1b3433282570be500b60168be709ba2f6a16cd20d02f1004e568815f0ca2004c93883e480270d24009425ba2fa0ada009c15f002e004c09f825b20c2090c191425b82be2b44009814523e6434a009c6d302be2b4416c8651069a047493690d30bb6307419d825b002635fc0bd434d8a320c4434d411fa56e4aec08f8e4485b32b440af82d9069a1c0c78592ba85b30d3495b823b05b20cea6c6c0170bc2176c1e6906097fb08ec4d242d9a442426416c4ad182be19448d08e8d259221e493883e290f3014c7d8487395a20d845bf45078a1a2234439850682bf21e40af8bfd0bee184451e836d14a12ff66e1860517fa0db45d94c9586da293a636c4e7192a31b26c1c5f70c2247646b2c4e714f12ade6b2867714b5271e5fe8605149d207e40f89c706c60da455b4d7b805200741224c958c0a29da52dca5b1525057e0af834d0e0609bc64a4d658bee18448ec854d14d932561a392b72576308e1c692cd183f053419d4a5b8c0a3252517cc1f1aca307c6118a5a85b31c0c16c868a93e727cc5174d6786223c42585d3190cc22c2c9458e409a4b152c2a88a68992f02c42c04c338c9619843444131826235ea4dcc367137121e643c834906221b3419e825507ba30ca62dcc5b18c9318653984e114e92afe1b28abe9867005c4d24879862221e436687dc965f0c840a9833e93e7183c51d49c786ce207a43cc3e1002e0cbc12a89a48efb30ac0e245b38d6a150c2b48c608acf31f4258415fa5921b4c981877d0c12159c30886d303862a1443c87050c22182400b834d0a260844836815f0b66267451f8a6f151e0d8c322855508f6271c53d84dd2325271e51f906d133a0d8c3568d67138d21e6369877d0c12317c3088a850386159c356801722a226744f98a7b10f204ac5478a3f0ada30ca4f9c4770c1218448a8899d0aa613741b3919314dd064e07b81928acf1b4c0e189f30efa184430486ad152e2a145978a7b0a1a04ac51f888d1866159c5474c338a1a22345378a8f0c8a360a597cb2f0ef92ffe1b68a3e965f138435c854f0c22182435686d50dba20d42e792b9147d27ce3be86110c1245444ce48d58ad611fa3bec6d326061b4c3be83df03850a8e32482a28efb27cc3be834d11a927ce4f98bfe8ba704242e949f3a60a185c5408dcb0c2e45443be86d30d5a070c6d88705002e0d34108851314d619040af85b3151611ec2b68b2f147516ce2ab85b90b6615d471c415f84ae057c1c449bd8d9a0cf243cc513090621e4283831710e70f0408c415f8d9a0b5c0af477da2a21df2336c56b0d5a19b233bc54d0a9630ca336d2b1104219dc33691b08efb1df464b84a517fe27cc4de831110e527ce2fe8bfd06da3492439c6cd0b8621cc35584831b191df66e7877d192e27cc30b92bb0212283c53b8a3b06c2190c83249f3a68a2ed44f98c6f15fe1ad427383e7189f1924627477d9b9e325c00b8311256e0cd495d93051b6208dc36685c30efa354c6c64dcf97fe372e30b8dc3949e0db451d4bff976a0db45ff4d8d9b86185c51d8a811b1a2a2a6e1cbb5190236346464dbd8622174c1a48845063d325e64b8617152536c64f9861713311df63be919e9837122c8904b3b8be22cea59bc557206517c659b83750be12cde59b8611143530662128632971f30642b4856d18352cee59d8375171d365696991f691a71c144694b7384622c7e084907a8ccf199c05d495392a62c7c4a9837516e5363e0298e2e9b1b060481e4d898692361a611c6051845361e0958eb09b0711ec5974d7f8166397a00dc01b051135ee11b8e2e8d3315840978b33058244dc02986989af3401c1f24d7181ae02526b7d0ad0d2e40da6b4ceaf238a44326b3c5650a41359630885f714b934b601291ca9a43497406b83088a6f124429b802a99433e44355424f84ee093a615c12d2459309e3809180984b11dc5064b8b847e19541054b878e061f4a599c12f20b21aa42564b2f86c6148258dc64f0c69285e2ab869092ff156482848f98e0221a247bc51b084d23b628d818491c704bc16047e989c21fa2433c50d105b3a6c354905890473b546064707839e07da20ec12f083a4c5a36ec553251118ee09588788a630d841b189a889d318f436e44a58e0e18ec74c83150d5213a4095907b06a6129425880530056121480744a58e0e14c40958e990d4e13a483d86f3094a1764122801d170d1c2638488231942184c61548238c0e17ec613470994c22a7c2fc8aa28e0f04ac1a9907b1d321a8c43385310a1a08fc13781c28c7704ac47b453182560d4c75887a5025641ec74c86a9095e014c1a983150d46219c274853100560f1431d81c28dbb18cc31c82db25e118ee029826f048917c65178611171514c65578aab078235c2274c3131d310c6e7ca908c85bb0f1c28586dd0dde) (ReplayFast.packedGroup 6 0x166228805886331c0c01085930d9e0c622c9c59306a60bf46c7c01505f133a667490b099e3428c11f86a7264933b61b48083246530867d88c2108020fd41fd8cec94bb298452e85fd14bd33be2e18a689837192c3494a69a2ca306c015445188a2113c22a8a6e88a32a5c2288a688be317c453049e393c60f3c9a68faf025e20b46c784ac91af0d4c10388d6984333bc1f883f919e12c2e6168c0f08a630824f1c561079d0086252802091bf19846828d952631227611982a28e1311ac4f143d5a1320e2a108c9e31675008601082110e060d4c6e1421180420d4c6e788df06a601145c180af0386341c11d820d87322aaa010c3d500423c1c44e913f0d462c2c384402187aa084408b812706a6192c6ef820d03fe09bc6eb80210689377e92683d49baf18dc03d91251f2249626ead1250c6d0f561ea8dd5227e070a6eac3d51139374e334863487ab0d4c4628dd7268207fc6e9804f022e37545c5823b1a0e0f547e1908d1bbb0b6c1444dd7936e23148268dd7038537662d686369baf16f432688cb1f85375646281c28c6f18d431b807d1f210f9e32183e699df38741ff8cee913b0d549a4889c84230d4c38183210d46446c78181ff042214646e94dc39b86373a6e9ceb11ba51c4606087108523378c69a82911bd1237e1a988de9ba749e40bc447b86c611ea6e8c35313c5373e193804302c201ac6e5c0dd136d0f5695a839b04760f5246fc6ff11be370e4c790b69b67031c0fd4ce980a2014c19348df91be059c19349e393c60ffc1f88ce88adb320c2b68c8e99d7113c62b4b0981c611c2462c6ff06a6399c44e86a3118a0c82375c4770dd628324f1cceb07f2383a4eac54d0a8e15544f149ad8a92151c4ea49ab93562c224d0c9a1135930c6273925e959f3aec6724abf9552139c567835f157d30be61884e1185d2e462a68b9098c308fc6d9908b063e0f0c1e5922a959f31845674d8d96f20d845654c77809e44925bbd22b063d21be4b4903f10dd2bc61748af0958f0bac565441d883a432c1e28aba95730d7c1b28ab884cb2b1c1b08b74848336cc132824093570d9c1af89aa93430d9c1b289a096c731dc4e94a2f817e3632101c55704051c26517870890c702fc5b14507819e2dda242d0cb0909128e4318506873b0e74251417180e205c2082c6ad020909ce02a8ed2806700cc13942618aaa09826d8c0572485060e0e981829b1b00ec7f84d8383aa4afa2bcc4890af11e660e787989acb03349be4067839e019a166c2cd2719351e06a932096ef073c98f4abba46e04b24dcd1391372351a554caa915920d845bb4aa986ca0d7c55d49ad935a0da45544b0996120d8c4d64d47a2722de2692c05107ad326e58b86471ff52ed61a98b8a973309ac70145b99732262c1b489fe84b316e42fe86171421023e12c808e95f728fc3088bb493db27b41b48afa95d32ba41b489dc9903349453a854d14c50e3609183531e0a081c83d8b4b07be0114025926e8647048c1a98f05040e41ec189831504860c8c377838c8b7316e45094521950a1844640447b88f615b42904c6f98de184453d4b4b802e17b235dc6ad0e2620dc87690370d76287a19cc243067127de4fb85fd0c2e266a5a3cb4716962d225a3c4e709c22d1a63bc54313a927de4ce860513ed31ce0098b690c2228a25a8c6b90d762d4262dc17d01ea05ea5a7c12b06492d2e26e8b4e95b30d4c1374873822e0c9235bcad910e51a5e63b8c5a8c0740dc34b86bb0d6e2d2c301919316cd31b63538313062a311e45f90d294a3294451d85f7147929463088605176519de33b8c4693e327c41b48afc938f271c2fb861114a1296e6c186d318da476452d4c6186c22df259fc3c9078248aa553caa7167e15445a44aa78a9a152c59e412d863e0c9c096922a93af30ac9158320917b081c78143cd879a0d941af8aa6879b2c241b08aa8856b1b4c15a86110799154e45e8a690a9e26421e6c3cd1cfe15544ee43cd8aa615444eb420384060f32624c12b252130e60098c359e8e184458b459386a6164a599c1ff02f51956093922a8c07004c8d18b40856b19542a9860284b7096c15a44858ac204bc2428b3324ca12b2614ca5306d628fa60ec013162d302e1048e3f245240725e4ce8d10f246825ccc36306c2261a56cc35f06ca2b02550c6d30c1e2cea17cc70305f20e2a4f9c5f10c36183c4f98a9586ea289250cc01714070f8491542f9871a07fc17c48c582c605a41c6477581ea49b2336c04b009e0712332c205038912c62a7866c82bf482480d4149829231a42a68c348293152c624401382be19340a4815f0666090c11d80130962005c19180271349195653185551325180e2a889908b8319545e445b98c0a2c0a2dac5b50b7217f46b28a948b73351c54b45b58c2e181464d84e718e515de05c80b1060d159e00b8e4489eb02cc23844b189621b4c8988a5f0c0a30a2258c61b0c2a180c5504257943231820a4c15f023f1b3400b8333062240045fe401382be004c89f8d0707861992009c01302be194400b8c1d0aba49c412b811f047204643ba411f80261c040af865102921a2432b8f290d26005c60e92710aba047c74885b50b72159426b8e36879b15d42da425780320f3412b8d8c8293004c0af811d0892194460e92710aba005c0a484f50756176435285c1023212c227ac6ad1732)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28b2439c61102ca21cc44eca4506e22872439c6450c1217dc3078165227e207e40f837118e6286c51384e907be288c8ac8a1e903f1b4c4e38c5f14860f7c2748a4922b2293234cc2eb113919964ea8b628a87193449d42dd8a8626b2101c70504050ab615682dc89631afc258410b8c82042a1c6d151071914ee802866486470c8c0104485890a1a6229bc53b0a6d05ae0e8816a80670fe4019416582ca44fc3698353024e09bc981474d8bd218de639837515f517c61a988d28b6743748c585b2824f008483d8f07024e2d2a2f4c2fd0bd1177632785ae82cb4adc0b245c78b8e18248fc45c7941e185c57f4465941e17dc508420f88ca01a4107453b80f201f429d4165802a1b4c83d812302c9051e0a3833e81a3031406845c58cae467224dc5bd0c9a126a0a2c14502ed094e1298dd28a13155421c449383e62ef21cfc1410da10c963338636862b1c049ac416582ca44fc61a8021062a1844302832500420f7c1ba8b66862b008418a85f7064a0dd41ef8a26864b0f7c5284315952a28ea17ccb950c922b0215ac8a70a11059615a816505f248440ff81051602030c42387e7062a41ec435810914ba0dd45a98b45169a07a45b2431581862edc5ce8ba3172e0ed423b8b1f093d0c4e2ab853885f3129417c416582ca0c5418986a705f2008445f85dc85f3484415ac2b520f6049c0b28021227e2d2c1a982f926050ad60b2913f073e1aa435186a7064a207c15a84928a63237c0e144e98c96198461343258a6213a402c8325263114c645385090c0a2c443248afc8a13283c3248a6a873f44fc0b286a70d461aa40958509073e2cec298861b0c1e2de2298cf9509d10e7e3548b0a864b4b4c986416590e605920b4c1d919b905960b28f07242105965a78325073e049c2e2913f056a3c1c093913f0a624c649698d050cc2192c2f8837b063e18dc212816902ca171c6928417230625047a345f191be14c640f80590927130467e8708891f3954846439f864a1b441cf81271942123c1f5439f969e0e7c19286d12606049c7c88492873f0c94368812b073d124e35584931a5a24cc29841fd8e9a07f402585f0942b0a1424d4139827228521cfc64d0b7a0e7a5cfc64f04212ca63288f72827304e4603813916512e2e08b812700550a76175829c8e9b1d3462c41878ab6062c0c34b799476283c5358a9315020d848ac4b33a3c2324a573ca7d18e2183463a49d995ce276454e4b2985d62b5258cc249174d2c463028c4c961f190431f8bd293170d7c1b3898a93b319045e047ab85d21eaa2f6ca41177618345db45478bda27ac2a389d88bdb15542a48c4486730ce42f6430185fa194c010823f0602170481585e084bb09748a09326961b45e46384b0b967e4b12573c6451781284e11d8ae093af275c509864914dd2b9612b8a99150e136453e4ae1a0c2311a502c2eb0545119e2338dd4935326a45738641160d275e3218641140925c60fe8971236d177e4eb89cb06c62e121cfc39f0bbd1dde2a48776957327e42aa8c5494bb320c638886d19310ace1598c5694332bac61b808313bd275e1b3835f137d13e622984f8935319243218c5682330f1408c439f873e441a31bc63700f63e4460c802a869b0d3426e84e7173d263e2298b1892e301342f849018aa22e6a46bc6450dd920664b88b288c8f191c56a864711ad0c260728308901b00a44804309a4ba0c223d2c5c31c42411431c46258c4a0dd41b88b748c4b2c341b68b20816f3e4405b807b0c6d17c60fe809301623ae2245c48b2321125e2f887a519450bde417880d215a206424b40b79f2218b431280b705ed24062e4853084cb2ae413244c189820dd45888b7891af0d9c4d4481b874225f23d2c63f0c8a315a384d21306da0dc4587450f9c562c2a256c50f095a1bc4370464786d20d944e545f18c8218fc62845938a9e30f2298c64b19f618ca263c0b901620c22228c90112a225b426c895a871f41346ec43198512374a183cc1f07110bde334863685670ed463a405980b2190c320863f15c1016602c8c4f15fd0166322864715c900861a9802100b20114035898f1b9501666e7802180b20d4c01082070246235c264817284b704b411b823d13ad016643580588423217c67741ff8a62206c4df405980b24b24010405980423a5c18c835303fe016419087a519d21c24905405980b207fc18c825b063a352c15982110b5a4232159c35300420f94011900105ee131c2698b3284b70d4c18f87a50d4e070c67485dc83ff016418c835300421b2c12d832706423c2435385f305ae07fc0bc817d02a24e6a0ffc2d706a60084264817301c207fc18393550175096e02c83190042096c2dd82b3009e0c7411d823f215e29a2159c25b094a00847b383e124f5096e2528b3b079e0c642358dd0842335ec1f24059863211ac1a9825b064e08448a0920300b22972108c35304b60c8419384a50632008410882431431084623583cf0421096e18c835303862e2c00a8319094a096c1a981270566450490181c3063a045c235802120c229748238c2085670d4c18f87a50d4e48ac0e183990bb9096e252831908d60d4c0108117024e0acc18e845100f602bc00a825b047e1bbc59d838f02c63082228c5c5224229a4723821d240617c425f8c208567049c18f831308a22aac03d807705660052228c3e10041) (ReplayFast.packedGroup 6 0x8412083008a3f1abc34c41ab8ad2147c2e28f62812f2ee404b837516dd025e8a892b7012e08fc9818097068e09ba04bd2b704624aec0848aa3068e2ae462a8bb913f20d8c5828097010632bc5028ca50e06020c32486ed05461d9c1708eb3035500b60169318899f27648ad435986b246b2262c85f0ccd12b60108952890f1c8468743cd8ad61d846c943a991ee06121cfc393085a1e0c8ed8086873b01cc7f0434d8ce2116a1a2c76b0eae1db477580ef181a061425a83378a3615ea198c51d1b050c860169250831b04ac0c684ac862b1bf463d4211a27e341c029864d0476280c10842ff86ae361a0a2c50502890be636385050dc50b6e0108bc706da2e3216ac6c52235099618886cd0b760d2c7fc86df0476090c4af86ef1aa617641ce910c845b1bec3454129804204a210ec55f0d2106363548ea282332bdc1748a8e804b19441d484270ca20464012868d0c56176c330821d045a063432883a902320094346862b0cc201f432885db21a6014c3e986fb0de21cd491c8539099e1b42116c65102320094346862b0bb601f41d48bfc831b0464012868d0ca20ea431585db031a01f45fe418d840a046401287d30de21bec0c6811d0d1a19441d486610c56176c869853503fa1b4446590db09f621220c6c119004a1a3432883a90c56176c10290db170e01f41169205031a0d1411f918900d23d1c7fd8e0912f2020c312422d8ca239142ed4025a27e4134012852d0cfa4a5a012c6510b7a176c2de8119045a1a0432883a918664354465867d0a56434c029807d04ca009491c8c6d05aa2e2c08342d581ea0c8419b8357073d099603e8e44845b19442de925a840b046432887010d1218ac86983151ca9046613286511a0e0e6c2de913f1caa22642418119224639e40fec6ab1ce6040c95a41199a0e44fc029807d073616f40fe82050b02056c08c84c524710816380893f206904666838e550ca216f41328899111a341c32885bd04ca226429482051a0e01f42de86510c6a08b408c42658806341a112c0c700c907f6683852903fa081633f886883fb02e489f85bd0ca218d411f904482df101c46741138ac222348f382c1090e25c2022c2ff043500b642a91250096013c022904d1c82044c3818143005a05bc67f92031e8d00b608986fb10aa4494378804f003207f48cc8105209a087c14482db0d1a112438087030096050c0f58205044a45b426883df06620d241329211005a0dd41e6426585f20d32112c855224a081408986f1009e00640fe9199209a087c14482db0d1a112438087030096050c0f586fb1c82007451f826522a20c8471e82250b2e4842132c1130de22154892804f003207f4102801d00a628fc37d9199020a413410f828905b61a3422487010e06012c0a181eb06920894908802d157e1adc55482d504c900b640c8b17005a17dc1ef891e805b326c1b6802d1d2a0dd4553459786da271a112ce41069a08941ef82f98d660be455b859685f3229c17c45978b2e180a359cb810bee2dfa301cac10bee2b0a2cbc3651f3a180a112d2cf044a4c321a6cb8506e22c72112c6b3044a0d3436a883b102a30c45c88596947f341467383ea90ab081403d821f1a0e22fc70581871ca9081610287010225081642a82050cc60b4c346420582261bc408e91250cda01ec102485582261bc408e91251d9219b2089c21f0512413433181128a873f0c2a190448f4732fc3d18cac897311dc35e856b09b2364c25c885494471ac48c64a1f846628aa50dc20920390a0650a91eb2239094e8558253050124de01089371485285621e84291085275601a805f2666031c6e449ad817202c418549ab85060ae246dc8db141229241768a8491b7236c5638bec933f02c480c499b816611b246dc2ef15e1051e758804f0476051c46d498b94aa0db452046cf85d20a8a285c50b1d59051e2df86cf244a051c01549418c9a47f210ec21d0501237e13792cc8d833c2c19d46a58c9e10944be4665933e0d8c520463f8c960d1434442f78d5e0bda287c6af0c7e1b0432c850e8b271afc2b58e8e8a1f15ac7b143c98a1e32746758c2c85bb275416e413f827e30ba16ec66505ba164a092c64f235e2b8c09283c90d4a2854717481f874e341240dc55117b51d362e188de8cab1194927802108ca1b4c2e6838d260514de2ad92050a6d183e1ee881a8be3060460945e99e0e195483d45c78f663e122a9c375147d11962e6846510e618242fb8611143a29b4537852106e22912290c66126321c0c325904d0d15119632286090bee183c3088465103e488c4d5446588ca21cc2a98237047a129436980210c22182400b85c720d620d43f18ad9260629ec2e18b4b044e29a429045c78da6296c5728b4b173d154e30885b90042129430884650aa6184432286d322b6296c1ef8ae48a631984945446588ca18242fb860f0c2229bc52b84e914d9119632284650c1217dc3078611103e1b4c2e385c30a6213a462f83671339171e4e38367133511964398231004218243a686090c2217dc232899d0d5a171c15182e10be1119601087050d5a118c2f48c33183611944cd82e1054509de20c82770c7121ce199887302ca44fc58b493b8c2e28ea251c3df14b5127e1da849e862f120c18b84a290e70ccc43948d38b8648f2439c87311a618444c548d382ca21cc308898d06c6)) (q (ReplayFast.packedGroup 6 0x2146f880bd0162034c06d8d351b8e163c2658ded085e15040cb819f033635b46cb84bf0eba171e6f7851b087a171c88e454181a634d40428df1099637b421780e71be6036c6e3858f031e02f47dc872f0e661dbc3ef845901523ed2265c0dd1bd601840c780851be20e6420383e507c6132c80386790d1a0b6a297c14f1b010ebe3ae8d96869b365c170d2ef1bdd09c60c780d301ae33946f58d7501a603546e380d71bd61c9438b8271240620f2138c0d71bd602140f6c6791be1056e1bf8d6507122412073c061010a37c48a68ded01ce34d406980d701aa33949018deb1b8e408c33c875081cf01848a68ded0986063c0428df1017a10bc0738deb01ba33940f682711bee056c9678def273a2b6a138c4410699056e6f680851be210bc030818f017a401c0ad8def087a11642c28c9681cf01848a68ded010a37c4217807f0986063c1708679075e103467280e7240610842ce8e6904e211046f78df7259e14bc80343af87d21f7416d85eb0d1901860428df1016202cc6fa843f00c216346e380db1ef603846728d351bd60ebc210c18f010a37c405e84210cf23ba21d7c061016202cc0428df11bea16346e38f7b1a6a16246f9842b085e37bc6f6902d075e1cc2243c4870f0908d60a68d8083db1f6407dc18f090d029e38e8d0e80c337d403080fb1bde029c69a80d703d9029e6fa806101f637bc0538ce501ba07b60f68dea814f03ec6f781ed1bd6038405341ed858a0afc11a8df6814f03ec6f780a7010a37c421f818f017a371c0f6871d0e461c9c402876f0fbe116422f842f1d0237b428d8571096a1974967902d1bee401c6f98535253a066c6cb41ed831e343a07dc0851be210fc0c780fb0fb21c841618deb01ae03740f68d34884309d468640fb831e02146f880bd08b210ac69a80d726c637aa030c0851be237d421f80091a6a034c06b80d51bd601846728dc7010a37c40c780bd00d301543ec87d50e42019c000805e80c3063c04293631be100260428df11bea10fc0c780bd00de00246c0805703b2205c39f87d5101e1164217842b1bda37bc740851b0ae212d425b902d1be500260428df11bea10fc0c780bd016602bc0048dc701b64e6c6728deb005e01a46b9806080d31504672400980de02146f88df5087e03ec25a86030f66019c00480691bde10ac210406980aa33940348f948c07063c0428df1017a1c743ea8459085e10ac6f68def1f2a101c9718ce481f737d40e7806f010a37c421f818f017a180c40b91d70faa146c22c842b01f5180e0f5818f010a01546728069125624b426485b0831f02146f8818f07f637ca1f8cd6d052f12fc6f7418f810a37c41ff83f119ca37b406e80d301b640b48a68deb1a6a371c25a84c91bea19e42c681cf1b02015c16180851be210fc03780bd0e32475c215851b01f73a046f740e5833e3b6c94040e382ba3602042c0e501b2037c6f58d3519ca021413a8dda810b02146fb80df19ca038c6e380d91a6a03946f58449017a03ec1f681cd080237cc14b8d6d031e14ae253839924f5063e1fc8dec81f7038c6e381cd0e3e1cac06f8ce501c6371c06c8d3501ca37ac05980fb1ada067c87e902710c619dc6f140fb831e03ea25fc1970336365c07b910a85c7338c14782358c5e37a20c7c2350e3e1cac0428df701be33940718dc701b234d40728deb016218bc6f48863032e066c6cb8c5b031d03ee38f872b01be339406c8d3501ca37ac6f780fb0806480c6f6842d203e4324878828b051e17346f18c771bd103ee0428df705c6009c07c80fb1af10b8e6f782350e461dbc38f872b01be33940718dc701b234d40728deb016209d4171858508d230548ab8db305b6365c0cb82ed0322407c80992e51bd90b8e6f980851bee037c07182e31be6371c0bd8a5909a2162c6fa42e387d204a42f586e314b213845304235846a37bc1718602846b02f422480e51bd6036469a80e31b8e037c67280851bee135c0e682971ada10240a98d810e3e1dcc38e8749005e02bc1d08f951a9639e425a84bf200e480c09b80f9001e31f411a8de285c7038c6e380bd01be339438e80550eb603941618dea852f1c8c3b7871f0e561c7402a8cc5033e409c87b931d03ee07d443182970a9a0b8c6f4862f1dce1d6c6f74085810a37cc29586039bea166c2618c968a57038c6e381cf01b234d406f8ce5088e03946f5852b1bda01546b08721204507b66878ce4810b14ac6f680e51bd60b1406f8ce500aa036469a802f00de038c6e380bd07ee1f5c38e80851bea111c0e78816810b02f407280df01b234d40718dc70a5637b4672802f07ee1f5c0f6871f0e5637ac05986031b2e066c43180850cef37a414590448c071c740728deb01be339402a80d91a6a01bc0718dc71aca1114178c9111bdd07b639287170e3e1cac3908deb058a339402a82631bc643f48788f87052a35b4216819703360bc46f78d9703da03dc6b09153088e37d22a0c2751bd514ae20183991cf2394c32b92bc8a531f543b480c90b1e07ec1779128834b1bec0864149829214ac4e891510a522a9a0a4c5410292320430b81a48a8306942a091c10cee17160098654834b312c0d289d08b2f0d5445c453d892214f4015452986d614a2295ce2310362f42294c52912022e4a294c54b1721126e320898e8603126c68340979772025c1b68c048483) (ReplayFast.packedGroup 6 0x37c425b83ef0251063e0b18dc682b701440958fb082af239c0bd40dda6661c9c3ef87230fea13b450a84b501b903ee000829281f3053c67240e5981a1ce46cb40e1829a371a06ecf951bdd036e1f9816719c9035e2058ce481ab41e46c040bd82c2371a058c2d71efd02160628ccf010d0186220843f1bee49dc6fa4039885e230a004c42b08b1000600082711a6900060008df50072371c0e780851be2163421f818f017a018422c87db0ede07dc06a8d6d0072371c00480b1032e066c1d74061810a37c421780611bd903560428df1000237d401c8dc70b1a10fc0c780bd006e067c0698ded00c247740434061801202146f8842b014d00e603080b101663dec0708d351bd609fc01c872d016202cc7bd8d3501b6339400480851be2402c1548ded014f39546f74039816202cc7bd8d3501b603ec672400980c2002401c8d97014e34d40ce8d6d0336371c07080db00021aa429c86f10626448c351814d063a058c1318df325821b8457240a78002018435480390a7e365c00480af01aa371c0cc8d6d00921094915403980c200240cb899e801300e469a80091b8e03846f580db19ca063c053883081a710bc8ee8fb8801300046fa81cf010a37c42c680391a6a02f40fb80011bea02146f8858d087e063c05e87710fbe116437b842b1bee37bc31782c9001100e60428df1000237d421f818f017a034c06b80d519ca37ac6e380550b1a0e241bf82c30a0e1da40ad81570b6e2452000c18f010a37c40eb8dc7039a00e46f680f919ca275401a871f0e5600047dc8288800300046d581f91a6a075c6e380dd1b2e06646b6804900c200e46f680f9031e021467289d50e3a1ecc6f880af0a3644746f783a12455037601c8ded031e02140eb80f919ca275438e87b301ba01846f880b1020606448a980e483f300e46f6818f010a075c07c8ce513aa1c743d980dd1b8e01846f880b1033608ac6cb8def0206064407fc51b223903e606e81d71b8e018405880d31a6a03e407f40dd807237b40eb8dc7039a063c0428df1017a065c15f80dd01a637ac69a842f1f721cbc3b7838906fe07e45de858f081a37ca15fc197007237b40eb8dc7039a063c0428df119ca00d47f98289a51e34d406b837f1bd503fe01c8ded03ae371c0e680851be202f406e80d31bd634d47dc872f0ede3dd201cc039229a37ca01cc0ff19ca034c69a806103ae371c0588039032e03e60cd90191b2d00e607f8ce501f20e6401c40f9810a37c40eb8dc7039a163c07f8ce501a634d406e8deb014e3f3201cc0d31a6a018435186a9015e00e401b8de31ada03e48ca40ff83ae016c07f914d02f508ae0cf8540841f379c6cb40ff80c2000405880ff0622052a0ebc20f1bda02bc05990531bd602c47bd8d3501b6339403086a30d52063c0428df11a1e1c743c081d7085637bc1cd813d1b2e029c418819d1ada03e4028802b18fa08ac6f189551bd109fe1458295051e378c6f482210511083e05880b31ef634d40428df1085e02bc8298deb01b633940ebc18f014e338a072c51b04fd029e03086a30d5202cc107400180c202146f884b5000237b40538ce526661c7439187270e921ecc3b787df098613446f98d81181a365c99a81d7020635b40728dc7052f1ce428d853304ff44746f740e58b1e455c50a819722a637ba053c0011bda12d403080851be202f405880d301b634d46e384c309a237cc6c0858f039603946b680a70e5a1cbc775876f181a20946cb81972031029e0428df11f72065c0cd83b31b2d000625a80851be2000405580a9087a37bc8a684d11be6360419d80a7031e037406d84070712254a053c0610d461aa40c780851be202c405980af19ca029c6e38f7b20a634d46f59203005e19e456e820f85160a3c9788de8814f33940428df10b1e029c38e87230e921dbc4138c0d22ae03a46bb8d96814f33940c78d0f044a34d406b9202800302cc05780011a6a083c6e380db20a637ac16180a703ae13446c040a799ca0154037818f017a205c053420f83d609fc67280dd0712083c2618df2841f09fc67280dd1bd60dfc16181cd000234d40c780851be2163c03787111226083c481427f839a000469a806f096a063c0428df1017a015401784c31be6163c07387d70e3a1c8c3a488170ede0dbc60a91570276365c0cb901b1b0100060c780851be202f406980d701aa33946f58dc706fe07342618df31cb20004073c58f1eca1f5a000c00100aa07346b2852880c3132c67280611a6a03546e380851be2035c6f5818f240619e43a88d7480c309fc057806101660a5c6e390531bd6132c67280e71be6063c0428df11a1e338c393828f0fbe37a47938df70c5e108421e8dee84ff02bc03080b3052e371c8298deb099633940378055031e02146f880bd085610bc6f78ded073604f46cb827f1bee11041628d0f0e3a074c40b427f80c202146f8842b1bde10bc6f6839b027a365c05780b3052e371c8298deb099633940c7862f1bd20afc147835b090e09fa14bc4cb19ca00bc0738df300c2063c0428df10b1e1f5c38f87230e4e1cac3b787df182a365c1f88ded052e10ac1704297831e02146f880bd016243dc04384591ada10f414b43f1899633940738df3005e063c3eb87270fbe1c7c39580851be2163c03080b1085e3ee450a90f707e1150625f8d6c8997039c6f98061031e))) (q (q (ReplayFast.packedGroup 6 0x77c6fa8dc7253a065c7ec40ab813e34d40008fd9007e053c004809f1a6a33946f68197036e371c3cb815b1be9027e00b803f029e002406d8ce51bda37bc1c9800307da28bc68780bf085a1c7467190d10f660a2c2e685d11bc6013c0a691251b8e37a40cd828f1016365c6f58df703c60e0a01fc09f007e37ca04fc0030812036a01fcd810006036c26b803f096a12dc6fa840b22da05ea01fc00301b6102c26b8d811bde00246f680db07da339401a803f00ce1c743a48c0d1b2e40440bd406799ca018c687920313023bec69a403f801237b401a80db07da065c5178d35036e06cc6e38d9710461f5a004c0030806036a001cdf1007e37cc004858f1b8e053400b8d8101b637c40698ded001200fc6f9858f1b8e027c0018df5024e019a04fc3ed0156027c220843d089611340308df71bde37ac203920319ca35d4392871705c60bcc75f8d348013000c6fa80d31bda37c406d8001001205346c080ff088210f46fb8def080e01f416f80611bd6480c33c8663152d03fe0018df5001203fc093c4b522d903fe0048067800637d40f080d31bda37c406d8001080e339400b80cb01760af483c90111b2d00260698ded01b6101c6f88dc7019e000c6fa80d31bda00fc06d83ed19ca048c0938d351a1e01940bd872703ce1f7c25f8def087a0022032c0cf1a1e1c7c391872b0ede3e3c60a834c800700fc6f98df101b60fb40338197000636040a78ce5019601946e381cf253a3ef43b687211a1e4bf469a80e79bc601a67ea920280cb08d4001c067032e37c421f803f1be6162406d83ed03b212dc0738ce500ca1d2403481371b8e000c3ca40e781a637b420380da80cf37c421f803f1be6162406d80671b8e05346c08069031e019625b83ed00c901a625b81d90e92201415785711b2e146c39c4065819610fc2c4871d0faa1fc4032845f0c2e13c2033c03f01a637b406d806703d6101c0bd4067839e37c4067803f1be616240698ded01b60fb4000814f19ca0154034883f0cd640ac69a806f005e343c073871d06fa09c40334069839e033c3ec87db00d21c843b78d0f00ca4bf46d98d3505ca378c77d8dea81a700fc6f98df101b60fb407f8df50b1210fc0dd8dc701a636040a78ce526661e5c39381970fbe03cc42140d3839e033c21f8589096e034c6cb80ef055e3c4c3a981970fbe03cc22c40d381a603cc22c87d91b623bac1bc813a81a7065c0d980d31a6906ee6f880ff1bea10fc01f8df30b1205346c084b7037607646cb87390a3615c40b0880919ca1c8499941bb81fe37d401f8df31be205346c082af1cee1c8c999818f82c2339207fc0ff1b8e058401f80ff1b8e05346c08df119ca4ccc38e87490f660a5c6cb8c0d096a075a07fc0ff1b02079c0adc4d10b0103fe6f8803f1be6163c06780db07da056c07980ff1b2e03dc0f291530b8e064207fc15b01fe37c401f8df30b1e30540b1cd35024f00047ec40ff9be2056c07980db01fe339401f8df30b1e033c1f6876d0ed61dc4775872b0fbe11642308441087a19ac6fb8def074219e46f5885103ca26b42bb8d970516303480584b51a6a0fac77d812682b7072c6f8803f1be6065c7da876b0e563ee469a81b3068a365a07fc133007e07ac07dc05b02f500fe6f880db07da135c281816302ce054c6e38ce51b0210146f693330e3a1c943d9871701fe37d407d8d97007e37ac9018679107903fe99987270fbe1c8c3b780cf0b1a10fc4128843032e03ca07dc28d03ca37bc07f857c807f4ccc38f87b70e3a1d2400b8035039601540678cc500e203bc6068ee50d8603ec0338817088210f46fb8def20120e84195815b0e160854015804f0242378c079803e82b70e541cb869c81f74ccc38e87491dca00d4000836f05924bac0cb819b1a6a0a9c8d540f3800210bc072cfd91a69036e072818f01ca059c672815b1bda036c07d83f901e503ee0ad8ded00023f6469a842f01f637c2079c0db0042302424989cc81b703940b38ce501e6056c6f68197042637c406d8ff31a69036e06d819703d600040d981bb1b2e08ac03881c905b6059c067800119ca015401a9333251e1c74391837d0ede07dc226881704e30af4173830b1bd508ae24684348427000423641c38e423cda07dc001085a49544cd8eef1bdd03ce072815b1bda04ac28c816302ce371c67280f30cd603ec072815b1bda000406d81f881f700d4063800100be1c9c3ef81f9098620fc6fa40f382b637b4072812b02ce339401a81631b8e031c0a98d810a3212d426b8149021203ec02f871d0e3e1d243db8de1104e004407981c30b9a0ef424e846b0fce37c441d8e31079103ee072815b1bda000406d84731be1039609580e51be6136c010832f09ca0dc427140e58002039407d829303af45b4913858081f703943698df302b637b400084b5216a1bec37f84731be20fbc07d8ce526661c7439187490fea13c42c784d11b8e36040f08c0d042606b46cb40e58da600046fa81d7216a1b1c37d80e5022b0a4c67240e59bea37cc072858908d637c2072cdf31bea12d40ad8ded006a0fdc1158dc709e205343f88d81022a1d24072422b8b161fdc3eb41d79be6056c6f6822b1b8e075c7cb83e8845705840a68ce51b020fdc25b812883af056c6f680011f2a37bc0eb8ce507ee2e3c28d8bd903f311b46f841d782b637b40a78e491b02) (ReplayFast.packedGroup 6 0x39f44c989df0c22341c4ee402f800635b4000819f1fca34d2001c003007636040178ded009237cc0a78ce507ee0142001c001007e000c7ec8d350e461dbc01d8d810b0a05346e38c152036365a01dc117005e37b40248df3000200ec1f683f7022900ee099804f1b2e074405580d119ca010c6e3802f1bda00fc0018585000201ac2058df101e6033c7ec8d350076066c7e740d1809203ea055c02f1bda00fc0018001015637d42d08df101e6058467280d101c902ae0278d97009237cc1578e770e46063c028c03f0155013e808804f009204cc00180010b6205ec021873a809f01e40998057005e37b4024803f000207948a9875d017637bc28d82bd00ea013c6e3817b0396010c035840b1be210f406791ce809f00bc6f680030b0a16840b08df10502339201ac0350fad00be01784a90de601441cc804f07ae159c10540ab9a1e058a017c02f01563392017c02f1be2100c028800300021d3c47c846e805f036c69a802f009e0e640248df3000616141fe8d0f0e4e1f7c068842b1bde01f474080e119a619ac07786711bed03be224858500024d8c6f582d70176039e10189ac81c3000421f84411bea37dc2b985750cce0faa068c0491be60ff468787270fbe1c8c3b780bf007e000c2c28459087e110421e8df51bee37bc8a9807d05c6365c6f58c1500c2371a055c0510002101c035404f807e000402780e4813f239c672404f81ea360407b8d9703a201c402b801f073201246f98001009e0fb4203840319ca37c405f8d0f01561c740cd87491b8e0abc6068df5096a078480480bb1bee0af47ee404f81ea360407b8d9703a203a40248df3000616147aa81371dd639dc3b68723182a371c0b08ce50802343a024c04f01ce0344001816719ca036c69a802f017e16140248df10b5616942cd8dc71bea073c0708def08860e4c21680ef1b2e027c6d980f903861f0a07cc37d1bde00fc20f851b0eba0dfc6f58fe3098d027e05f809e81df066c1cf40e18006013c0774049809e059c6728049087e10f46fa932b1bdd034606d8d3502ce339414580e11be203441f6840519c610bc6f640d181a237bc00180ef89fe3e52068c0e11be20a2c001816719ca036c69a802f0b0a10f4068804907da039e2958dec81c30004001840904da16a206dc001007e3f62027c5130005012601f80030b0a03cc9998f4b108500fe0018585032e00fc69a81b70366371c6cb81c9009e37b40248df1019e07dc3b687212666339406d81671be5036e001803f1a6a013c6f680491be206dc6e381b31b2e07242c28197019e07dc3b887df0ed20fbc07080db1d0211642148dee81c3013c6f680491be200fc69a81b71b8e06cc6cb81c9000616140cb80cf03ee1db4390933319ca1dac3ab851b25ea14ba06dc441087a37dc6f7862f01af3f6c6f44049809e37b401f8d35036e371c0d98d970392000c0cb858500923394063809f03ed012601f8d350092000c000840b0126445c237404f807e34d4024800101ae013a069ce4f19c9013e000804f014f4ce4672404f807e34d40db8dc70366365c0e480030b0a065c6f880cf03ee1db4390805b009e089497e80e6809f0e646f883ed07fa37cc253927a807f000c0cb8585007e37b40278ce5014e371c0698d9700f2036c6f8806507da0ff41cc8df3157624ba032c0bf1a1e01943918df50ede1c1a06dc03f1bda014400080d788061d3c08e846e81a7029c03f80030abe45ca053c04f007e37b40cb8003035a365c0538234817b37c467283fd099237ca053c1d1017a16842d58df51be60abc3a5875725ea146c28e80a6817b33946f880ab83a200bc1ff80091a1e10ac38e8def0eaa4bd428d8e54809f02f40278003007e37b4000816703d616c4203900d02ad013e01f8ded0002059c208814f02c2055a01fc03f017e030405e8ce4807f000c01f8df3009e36040b381970b0a33947f98df10b56371c412809f83861db2027c0ab007f00fc6c0804f01f2365c001858507ee343c391876f182a0382027c1ad1b8e00ec0cb80030b0a013c043872f0ede07340fb404f885e10b46f8804f1bdd00fe26b803b032e000c2c2803f096a12dc6fa809f035a371c412876b0e56021c21682f0813f365c07781d1000600ec0cb8585013e021c394872f0eaa1dbc0c288250a363e246e3409f826610bc2168df11bde4dd42d0817a807f00ec0cb803f0e5e3ee40438df1085a37bc740851b009e365c0e8824c809f3a040cb8003000224440d68df51b8e285c3cb80d708dd00fe0cb80030b0a39dc3b78c0d104a365c0d68dc68013343c05f8fee8007048c0008fd90006036c06b811700b6000c000809f24062604238804f007e01f400480031fd21a0c34283a1108a119a04fcd35000600fc0048ded01b60fb409581090002027c02780d30b9a03fc671828b224a09146f48223051e37ac238864b0d0618d207fc07d076a264c0418a0707422112069c3ed1a1e1c7c3db80bf1bda00ec03e844902920004069843108e219ac7f4862313322a4c53b84e7102630c40d1906481a70fb486883bf0722391454984091be613642738a8115ae2a7a04fc3ed1a6a00046f185d108e221cc3358622807f00fc04f80ab82a637ca04fc0091bda00fc0a78ce5006a036c1f6809f1a6a02ac3eb8067036e371a055c09f1a6a000401f814f19ca1c8c3b780ab03ce)) (q (ReplayFast.packedGroup 6 0xe4231864b113216f41e740398002011a008cce50006000401c8e55111a0044023c40308dd00e62c28df3000635b40188ded132e0fdc24c805f0e461fd427684f3096a0e841f184631a0e185c637401188c6192c44c83cf0baa2602004c0031ada37c40428011007203b46cb8079008e014c0718ce5001237ac90183ff0cf23a9c4ce8a5f0516403c1e18aba8013038c0018d6d007203ac6c0801100120fb405e911e8013038c6728011008e014c0018d6d007203b46cb807901d6360400380e91be2031401b80010012343c21587211bde0e6c924813d043e37d46f4843f00ca371c0588df703b60e72023c08500fe00046f1804705160a4414a91fb1bd5011e6f880031ada00dc00880ff008e00e40758d81000201ac0aa84131b8e37cc2c781cd1f9903fe04280ff19ca000c6b6803901d636040768d971be201fc41883fd1be60564688901a807300440018d6d006e00e404f80e319ca3c9468740ff851601fc000812723f60a42071c0a70021021e1cd9100807300e400880031ada00dc6f88df31bde10ac0438ce5014f000499c408787fa002201ccdf1018a000c6b68037007233940438def1d8e3e3a043c153002100e60088df1018a000c6b68047082605b46e3815d1b0200e46f7839b014e03fc04340a7806e43e48d94087810a37c406285850b1a37d41468d97010e113c22982da810f000c6b680370306021a01cc0c5006e10ac7638086802337c40018d6d006e37b47f98fb919ca1cb43a2801107de00e2008cdf11bda3ee439687451fe633940018d6d006e004401ccdf3021e000c6b680eb01c500467dc872d0e8a031424c8e85002200e2042cdf1018a000c6b68037029e37cc0428ded07de12647dc80390e5a00441254085829e37cc3358df1000635b401b80a71bde10ac21e83fb0109029e1cc814f1be619ac6f880031ada00dc0538df50b1210fc6698ce51d02011c20390fe814f027c1cc8001014e03ee6878e81027a03ea0adc1551b01053e6f8814f02b6000c6b68037081a130c2648df51b0204ec075874b0e563b347dc81111bda12540238fb082b7053c3358df1018a000c6b68037081a3e546f7842b087a021c39487330f661f7c22e815b02da45346e3858d1be9056e2c2840d1f2a37bc6f88ded223a146c2bd8df50b1a055e0b68dc6829f37c40018d6d006e33947f98ded029e00242158def02a703fc0a940fb9b2e146c07d4153880a3e520a7cdf107fe339209dc0031ada12d4264933f1b01049e6728de31bd6098c8fa4115800240ac03e839b04b6425207fc405073612d40018d6d013e4cac2648df51b0207649208e770e46343c07f8ce480cb000c6b6819f0b1a019207fc04721b1027e1f68001022a03fc04f411587da00046fa812711ce0452093c3ed073639e46a58f950006000474081bd0a3614b42e181fd024e37c4237846d1d1a43141e74127896a000c6b68001089210fc0938d8102d2115c2c6844f022e371c69a81af2055049e1f68003099202f484b804707a1045e03780031ada000407581d912f6490415e874b04361cac87b8dc6822b339407f83ed1a963e542e18e81224610cc1e786f3119503fe1f68f9500024cac6f983fd1be23954299830d08d903ee0018d6d033a03b438e875503a6061207bcd8101ee1d1407381cb000635b4075819f01f237b42168e8521e637cc2c28415042503e625a92e481ef000c6b6819f01820004396876d21ee20942168585197a37b2073c0031ada03ac0cf80371f524a02072c0031ada06640768df301ca3a1467280e71bd903ce0018d6d01da07243ac827b030903be16b80e11bd5039e1cd804708224402072c0031ada07247da8df101ca031c94e87911bea4a846f640e583d6000c26b817681c303347ba40dd8dee37da01fc30d06260fac35085f2805f00040179339005e0e6401f83e2815710ac1e8804d1a6900fe6f88ce50196000c6b680310b0a00041f6840500be1c743918727002e1d243b787df0156036c220803f1f45036e00b800108be4d8c068c6711bd639bc6fb40ab9be616140018d6d009237d42d892a503be3602024c0031ada079c0f081e51b02371c6cb8199104900be2c28df1000635b46f6802f0092071c0558ce52666032c391876f01a210fc6fa859d03ca371c6cb819903ed03466f88ce526661c9c3ef8585007637bc06583f308be4d8c3358deb01ce3a02055c1c71bda16146f880031ada10347ca8def085205b46e3815d019e43cc6c08d35224e065c412876b0f8234c2024c02f1bda16146f880490b3a37d421f804300a305b4672404380020fcc99980cb00761c9c6f787df00fa4b3c021845e809300bc6f685851be2371c028804919c901462068f9501c637b46f88def085210f403a80cf0b0a000c6b6800100ae072c8798d3500ee449c0cb8fa7009f0af405d4049807637bc2898f9480774ccc7a58a14805f000c6b68ded007a37c46f9849907de00bc6c080eb0092371c2d881cb0f2606646cb81e50075012610080171bda37cc0018d6d093239f46f880011a0e0124380863e809300045738c6f2606010e338803f8cce37da017c02f02aa37b46f88df307de000c6b684990b0a339420b80dc805f37b46f88df307de000c6b68499007a16c40f3802f0abe06fc01dc5830a3614cc6fd8dee805f371c6f68df3000635b424c817d005e) (q (ReplayFast.packedGroup 6 0x11b2043c197205501fe203805c80d70b440e6802f1be600446f78075000635b41d58499006a33940358057000e36040438d3500fe025421491271be20b042058926812b00446f78393000635b401e83b90f6a1eec3d98747083e044428d8197033245ac6cb4087885a3f02035c0111bde01d40178df3039a0b4401a8ce5000635b4035807f1a6a03042168085a6761cda03fc3ed1d7501ae0088def00ea00bc6f981cd05a200d467280031ada12641d58df500d6033c06080cd1be234d46f580410562102c72e85991bc61784259896480fb00446f78393000635b46c285d11faa378a035c0111bde01d40e682d1006a33941c980031ada126401e8ef70e6e40bc3a287b91df21da41dc842d1a6a01048939273032e0a2c0708e851bd6003c82e877f1bd100d602a83f7018e3b0401a406581da365a030cdf300060fb41f78ded00bb40340bb402f805e37d2028d05d1bd100260018d6d033e0022025c7c1066e4472023c017000219e4068402f83d600446f78001229a37b41c980471be210f4214802f081a339410b9332805f00040018047098645341f183a3009642a4017404b89860f8c00e8003000201ac43d8172808f166c204846c802301446e380111a6a000c6b6819f008e0022021c05700aa360401bc15d19c900460088037098600dc0288dc70022000c6b682cf1d023e54488851b081a365c6f38ce4806f01446e380471be2033c0018d6d000237d421f81cf0b1a01740fb81fb032e06641be91270122365c672801d084e37c401b8ded26661c74025800312fe00bc02181e30676206202ec0371bda00443b687690e42012c9998ce5081a3e52029d127222e49ca028c011126a00dc6f680011be2014c672805501964ccc38e805105be086c6fa8d97087e0eb416882c90c5e37da028c07d002237c40288053259e3e540ac8d810bc600dc6f68ce526661c9440e87170e420fcc065805509ae0af42868513029201746f592030cf20bd412386210c3a0d9400985cf0d75017605c800100c23db45e28de880a705b40084051806e37b4008804b0e3a4ccc028404b80221d24261813b1be9011e0238010806f004408a81531a69004600180371a6a0044020804b1bda101c043404b80ba065c1d080531b2e012c6fa81d5000635b40768df31d0a1d043aa83a880bb00dc69a8011008200040484011809637d401b8d350832004403f805c8097000c6b680531b2e03b401b8d351be600040328ded009602540499273032e00746728e850f22109c3a0809b0a363eea025c0031ada01946f6803d00a6365c01b8d351be600041458085003a0104025842719ca378c28d83f71bce371c16f82bd050637a410c827d0f0a1c84999805f00bb01746f8408580ca37b40018d6d00a6365c07680371a6a37cc0008091032e3a143a0809f1b8e06e4042409f800635b46f980531b2e03b4742874501e502160cb8d97000600040df82df0506035a032c037022a34d2029c0bd00ca37c401b8d351be610640018d6d0b1201fc042809f035e371c0e783a1019e07dc3b68eeb254a36040f180fd00fa000402980ba813f00dc69a841900ca37c4893807e810b00dc69a841900ca37c43e2807f99ca032c0084065806e34d420c8001122237d4740852d00ca065c893913b19ca004406480c71bd6371c32783870b4e4572032ce810a6a00dc69a89111bea37cc0328e1f03ba449c6808dc719ca1e5c6f640659d0214b4001888d000200dc69a89111bea37cc20c8d6d1dde0194893913b1a0245f467280111bda21cc064849913be37ac327909b268e420a032ce81006e34d44888df500fa10640d792051b8e073c1d0805319ca031c0084053857a0104939802b05160a0c10a870f1bd209f48ff80ee806f37cc0018d6d00fe00dc0298dc70182067c0428df500ca365c2998e551bda126404f8d812366161486d409fa536407486d406580a6371c0018d6d033e00246f980ed039203cc3a28e8501ca37b43b58e550eae23b2029c41900a601946fa8ce51be6000c04f8d97016200240cb929b02f102c62d090da813f0e8405f80031ada06743c880fb013e37b2029c00100a6029c6f68df3000635b46f88009085e06746cb81551b0202c405ec9111be902c6062843f096e045a042c41900ca000c6b68001033e0024029c40b00a5019667280bf0021014e740805308dd01766f980031ada0004740888d00ba100c2058ded1a0e339424c80c91bd63f546f189810ba229da02ece81267a014e50b846c808f00042048f9509fe11b2008cdf31bde01f40018d6d19ca00c402a8001002237c41fe8589087e017c38e87230e921fd49528d81008e37b424c84ed096a3a0428d888d007202ec15e856f005e251c40b40478022395428d803f99ca37cc6f883fd000635b4018805f0e3a1d249528d8100721c9c3ef8589087e036a01cc0031ada077c0f1820f1b8d00466f980031ada33940188001002211b41f6805f0e3a1c8c3a487bf0fea4a946c08cbd000211b41f684711be6000c6b68ded1fd21264740888d02fa19ac03e80011efe0af43318df7088e197c2f192cf096a296c27740118b0a15946f9807d000635b467280310002004402e871d0e461d243fa92a51b0200e46f683f7093213b427984b51d020e84967851b0b86004c4988d97007e1e6c33382011b8d00e60018e55111a) (ReplayFast.packedGroup 6 0x10f406583ff00be04a439387df007236040ef900d0992036c6fa85891be500e60178ce507fe000c6b680310196017c38e8749026649040ec8df5229a05e2017c0a7007237cc0178df1002237bc0018d6d1bda00f41c983ef085212641dc87b500831ecc6984039800e055a017c0071b8e05b472780071b8e056c0018d6d1be637b424c80111bde0e4c01e840b000e371c00083f51d7634d421683b90f6a1d2495280099bea16842364007800e00bc6f8858d019e002469a80411bda0004024902b032e00e42b281eb002237bc0018d6d073202ac24a85611a1206fc0ca8d81236600c45674049805e002469a8039009201545674049800e00bc6f8858d019e00446f78443039e01d40248fa7032e00bc0048d35008237b4000902a809300bc0048d35008237b4026803900ee01246c0804f1bee0b140288dea809f0e6472883e30d96179c266923880930af401780071be2163406781cf000201246f580530cd6013c775876d1dae07ea027c0031ada01046f68039009d014601780091a6a01046f6804d05960142029c0031ada03ac01780071be2163406780111bde110c0e7845d0fb21f6c775876f026a0dbc0fd4049800635b40208ded0072001c0178df10b1a033c0088def0886012422e87d91dd6013e94084b5223d012601781ec808300e401780091a6a001c6f8858d002237bc01d8ace8073001c0178df10b1a033c0088def0886000c6b683ed007237b401e8393085200ec22c8ce50fb210343dc92991be500e61f6802f001234d40038df10b1a073c0018d6d0002101c6728087008100be01c8409005d010e01b846d08de3044048403784da3cea017c037005e37b40088def000e110c0e78075008634d4027804919ca01540e18ef6809f031c5674043807200dc0178ded002237bc0038443039e01d40018d6d018210b40218084809300e40088def1d7634d40ae80f6807300446f7802f1bda001c0018d6d1be600e46cb804f0a360654024404f802237bc03a802f1bda001c22181cf006e37cc01a8ce5081637cc0018d6d002237bc003802f1bda00e46cb80750886073c01b803519ca0e4c000804900a61e6440387c1083e10b4027405383c6159400884b512620f8c1f483a312ce057c934404f88da11bc0298d34807303b40cc851d1d0a43d468540378002013c25a803719ca102c9844037857a001c01b805b07da000c6b68001081237cc95280171b0200e405d405b805e37b41fc805b009e12d415e8003000e07ac00083e3004602ec0b98039802237bc0f192af0071013e04e802f1bda013c6c0805d19ca018403584c907f204a2035c1eb000605f2030c0031ada00bc6f6803d000e0fb402f87230fea10246f9858b1bf90176205804f1b020b0c6f582bd000635b402e80ed1b2e01e40f18f5c80bb0b240278d81058637ac03d805d05a237da02ec0111bde001c22180031ada0e0c1a181e30b0a365c0cc8330809f000c6b69281006e33940738f011a6900de73b8723013a00bc79b8dec805f07ac001802f1c9e05ca017c02f1c9e33942008df309924b92017c02f1be601846cb807900ba078c01b80111bde001c0018d6d0002015401880c700be1c74027875a80bb000c6b68d8100d6339401880c700be1c743a4805c80d700bc6f9840f002237bc07b8d351a0203e409484fb09fe213408e846a80c300bc6f98007002237bc0018d6d0a3a379c6858ce50eb23bac0ae8d8100bb03e4940402f805e001c0e780031ada162c069804180621f5c77e9156805f000c6b68197033e340469a400783d600446f780031ada37d40178007087a37c4020805d19ca00c43eb871d0e9201846f68403201a0e646c08f55250101860f58df5005e00446f78007087a37c42228df7008237cc0018d6d00ba339401887d70e461dbc38f87b70e3a1e04054800109320e4c1dc842d083634d46f380771b2e079426a80bb070637a40778deb032e25548be8de280bb07ac6fa802f002237bc003843d1be201046f980031ada102c02e8ded093201240f384d11f8a0f8c73280271d26305c009814a8093000c86040419be6000c1f6805d07ea37b2003c02f1bea07ac003804100c237c2020c02f1be6001c2008ce50082393c6f64041805e37cc1fa800780d637dc0e6802f1be637d40088def00ea000c6b68001000e339401880c70fae026c38f872305860b24395876f1bd6135404f804903ca34d42c78d97054e37c40cc8791245237b2003c06b1bee00bc6fa81eb00060004056800700820b2403e84d4800f00bc6f98df503d600446f780031ada015c0038d81016237c403f8ded093210a404a40b180ae36042688df3000635b4950840b07c637b47498499124d02b66fa802f03d6000c06780c1019a37c469a8deb00ee0e0c03ec1e702ed01060358df7039a00bc6f980111bde01d40008737102e1cac3b4809f1a6a010479081cd002237bc03a87370e56205c3b4809f1a6a3bdc3dc8fa701c23ed42c28deb1be20d0c208807d1bd9027e0e680031ada067c004902701c207d41458deb06fa02b204dc055016101ae04d8d350012000c0358ded005e37d40f592a102ed026e0358ded005e37d40f58001013e0fb40308df1013648a204fc2d1039a00446f78075000635b404f8ce500aa00c406380b19d821f5a04fc06b1bda00bc6fa81eb000601fa04dc26d0b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x204442985910df219bc1ba803e81931f8c98590c30c7a276a05fc363013a0db40108bd6817b0d8c04e893d0a9e15ac335858518a2125c357850f017a0dd423d809710222d14622803f186e0c5c60783c9017d031e1b1854f0cb2459c28788530ff63c6c04e84b9018e31146289287186d031e32c854f06c6143c8b3885309721fec78d91bb018e0db45e540c7855a312461f40c5818a0db40108bbc818b17fc1b6802117a902fe26f8590817b1abc7cd40bb846e0aea05cc23f123500ce1a58032816f2f843068a468163184452340ad805233e2017d1a1080a00ba031c0630aa628a2031c063154a0d3c5ff8a5280c7004c5148c2900c6008432a804d1539018e058819714f6018c54b80ad150a15ac1be847e816328a444a846506e22a745298353227e08ec0588020815b22540568a5300420d4c9648655153a44fc11d80b184862aac1e18d06815b0dc40098a2880c3198403040ab86a20512054c64f1355029e2a8849e812b0d9404a409f8a8a2efa04ec4e10961025632190548123090c50940878b8602da042c38d0041018e4358a5300c638cc0098aa480ff0d5c20e407d86ae12aa017c65123420f8c1e2802e80f7009468240618b861bec3258c3300c21a2a03cc03d00ef097c13b826080d70f0c46740678c86211a032c64b0b7a0c8485c830080c70dc45144061a4ba460a02eca3900ba0182023c369008d017602e8b7d0b2e2eb41aa8a39069e2c5412e803a80c32ec4030869a80bb252402e80131761017602e834b00c646b45d5834b0d9212845d785f51759018e51c805d06961b242508baf11e64d74132860117590176033806500d6018c02e8bac80d72ebc5c48619147101a61ab8bc280cf2ec45c4861b147101965d58b890c2628e2031cb890c0e28e2030cbb100c22eac82d913f0c9a1e9430b8025175d01863088bb080bf0d5c0c6405d8df63e5c8d0840507320f8c5af8bc880b7195c18d405386da301a020c041156901462de928c809f219c439404d878e341a025cddd091d012635888208087412402140478aaa1924389404380861944380869308d216f42ec8b290d22157c2ab855d205639541e885c11019010e10285bd0ca218e4826913e8083287c5b54009801244fa01fc6bf0ad611dc26c86b104f2309493388471ec6073406787ef08820b446a484ba807b0eac683403b8492000201cc083195900de36491b480671b2437183110d922cba018c25d000100be467887921c5007e00f8c69005e31ac30b8a74805f29d400f8c69005e2f6c300859718cd007e0178bdb003e319401885c518d500c600f8c6514ea00bc5ed85970bf6319a00fc02f17b61c0c3288031069e2d242cb9245265a007a018c0311d1a00bc2908bda806329d4635860518cd00be1b68b9a803f1ba41aa8036802344fc00b814680130f6c722400786a6009c00f8ade800731d43008a7c800300040018d6d002237bc0038dc7005e3394018800907da00cc6f68403073237c4065801700be1c7c7668039085634d484a8ccd032e06e40268ca91b2e03b4088849507ae00f411c8df50a7a00ea01ec0331bda00242018df1002237bc01c842b1a6a01340038dc71952365c0178ce5019600dc28e803e8077001c6e38039006637b400484031be200446f7842b1a6a33341cc804d005e33941f680031ada00c4065805f0e3e3b340cb8ca91b2e03b4088849507ae351c39387df002e10f401b8df3000207842d180bb01b639ec15e84d901a900e60178ce500120fb40018d6d006200cc6f684031be2032c02f87270fbe00446f7843d006e37cc0038dc708b2116c2c48df503c2011a019c0371be600241f680031ada00bc6728031002237bc1c984990066378c01c871f1a1e018c0348d348073000c6b680371be612640178ce5002237bc1c9800900620fb40198de3000e371c00087b71d9a0ee42168d3522fa065c0d780651d0900de004802f19ca00446f78409080a37c46f6933300821c72004c02f19ca00246f683f9007237d401b80091bda00bc67280071b8e00ec09d8e770e464ccc49a8df0807700dc0048ded005e001c6e380111bde000c6b680011be6427c24c817909a600ec2168d35007a10a40fc403d862a082460b826710e500ee01b8003001235b46f68df3093200bc0bc81411e8200446f780391bea110c1c98ce50062001c6e383b90f6a1ef43d98727083e1e0c687851b1b2e443c69a4039806e00bc00184d1098605e201bc0071b8e00e46f8803b006e37d40f08228807700e46f880091bda00bc67280071b8e0fdc0274037807237c41f1801d000635b40178ce50062001c6e38001007648d468780c91a6a37ac01b868700cd00ee0088def088600ec1f18027001237b41c980071b8e1c743d9841f0f06146c6cb81dd032208245c7403b807237c41f1801d001237b40088def000210b40218d34807300446f780091bda00bc672933300761c7438f85850f66012c88e85691be900261cc8f55005e33940038dc7000200e46f8803d1b02012469a80090802013e49a8df28013000c6b680eb005e33940038dc70002343c38e8749026e07640044049809a010a01ec017000635b40178ce50062001c6e380111bde01d400081df201a3dfc6fa82bd0886076c01e83831bd6480c0648272807b03746fa4039800635b40178ce50062001c6e380111bde) (ReplayFast.packedGroup 6 0x21c1108e7313461b2436c86d7126205da071c36d11e9019e1d0806d01a2436c37d86ef011a038c8e880670a6e109a033c08b00ce1c3c0c484c50b59038e0d781b5011a0a141538631005638ec08186ab0d921b1436c8e2d1bca3d1a070c91501bf0db402e40dd923a036e1b688fa81ab241c069c36d11d103460da8e24819f4b5c01d80d50a2a048c907863d032e01c40398485019e034406e927301b6034c3148da11b3a0fdc66b40db8abe036c0d78f9725aa35ac79d40dd8246286a06dc55f035e4cf496a40d181a20f3a06ac123241e14446058123241e157c06a82090389035e04c800b00de01cc6688d3f0e8634ea06ac511032e0264005807100e649cc06a81af01a618a46af8da11b3a1d0c66b40d58a22157c96a806d1e764c6c00e83570259034e04c800b00e201d46dd8cd91ac61d0c6db40d18dfa175c1ab93490dbd033e0378073120a228c49b8929124a0d9417484fd1445033647080cb86e222da04ac09523be43ea01dc03b10b6032c43880cd116a225c49e80cf0c9619344c1851f12ed033e06688b5007624f432480cb10e215541b4807100ea40cc59b855d12c6253c81886b11c85033601d85dd0c9e253c06687a111fe032c438803b0e0a01c4037807306c60d7418788dd166e0d1c7fc92bb03260e2c77d82a51a35033601d870500e201d4400903126b2258a065c03b01a241a2064c37511fd00ee46288ff00ea01c4064803b118a258c252894f20621ff43f2837511ba4aec964810910da256201dc96b06aa165c1a7825d110e0aac01d88cc8193231406488710ab625ac03a806f004224f42a6884b1306337c3e880cb12ee2b444a786b1019a22d401a88fe819b034c01040cb819221c42ad884b1306183444b40c992d6032445a80cb004224f40678983019a25dc069cc6101a30d1c47f837511b9033603a806f19be1f3c2a786af0199033e06488b50196153c03a806f0ef209044a78977020a0ed428487cf019b20bc1b188fe819724f4322905b12ed03260648649127903261b4854f00e201bc03984a5129e1ac437687670f1e06a45b982a0818f43347e940c5817e173455040bf819202fc0628655018e2c841ba8b74818f19540639212817f02fc23240c58caa03148f180c988ca032405fc0cb017e1192065d0cb024903260628611019204fc53290ed106a1f8c30881490d5a032c1af88210b9e430c53140cb8c2228c2064c61102921ab432280c9018e007c448883510420d7c51940c994e619140a483b5146a0d7c6b7836b168d031e35c822709ba41da062c5f707be03141b88611144d03162fb86550c2228b41ba83df165902fe097850d022502f69698e3d238502d618892b7068e4b341a0409b8c1218440314081983a016e0098464808b011471a83d2808b12049628481155e36241e082690aba156425480670102011473a84f700b502060a081510055011627b83df008a09a42ac864f078239ac02b8e81050619a4319404584d215642ae83c11b120f7c02280b5123215fc34f8151210101161e082690ab2019c2548481155e13dc015814100b60f042408aaf04d21564033802b02820f7c254855d0de2129474e84f71afe39d472b90811836011408340678c9e172c142805680b7101c0ba4057884e18e202ac4d91c3100d61b08066801f0d8c2a7856b0d7e1614335809d00b6190422980bd0cb6197402a810b08f64ae4420884706ea3a7c26c837706da1fac3ce87650fa207c48208057017e11ac007817f033605ac25e8cdf08ea11f420c84230a7e1f1c39f8943121a258428588c8801f15ac2a7805b0c82114c2c286bf06c602f432d865d00aa042c1ba8e9f06ee21043ce88470fa207c4820866b0eca015c05f92b90fd6136426b847b032e003c66f843b035210641d58035072604246a484bd018a108c23a901b0f8e12bc29f89430e7d003e2b5854f00b61904229858506c602f432d865d00aa042c1ba8e9f06ee21043ce88470fa207c4820866b09be1d9402b80bf032e0204041809b001e031480d8e4919b503167248cd4817f0d8c0cb80bf0106066c6df901b1b16003e39e87150f0e003c078827d06b902fe21d8d55006a449c6794057896a421c64b858106c607940f380bf1afa015c6a487150352003c0788083129502fe0cb8199033605ac6ae8fd91a2901561b1805b0c82114c05e865d0cb6161425a866b00aa421c05f81f10b0207940f38375197605ac65c40bf896a161402a805b0cd6421c229916d198101561b1805b0c82114c05e865b0b0a15ac3358cc900aa2c2466140558b0a07bc23583ed08e2420c06f80d9198e329c65980551a1e1c846b040bd813a19ac2a7856b0d7e12d42c28d931ec60f3442b88590d5e137c38d88150cf6165405e8ccb199213d433484710bc6037c6538d7504ea187c39240bd832e421c64b858103ca32ec0cc819b196e3f64658405b817a0db402d40bd817a02fc06380c506ea0d645a185171d59031605f80bd06e6189205fc3630a9e03141b680be818b03142cb80bc817f2f4c5de8b0f0d5e115426f926680b702f42a784b5017e03245de845509be016c1e640c98b2e031205fc0bd018e02fc8dd836d17a902fe05e80bf01920db41ac8906817f0ab41ba836d167a0d3c5e540bd86c6027449e80bd017e031c04b80c9009a30da064c3630a9e15ac35f84d90192)) (q (ReplayFast.packedGroup 6 0x211c3b387f90fa2069c2918437087238940f5856508920ec42ae85b71251011601d807100ea01bc48b80450c8a40c41da80990ffd028e2a4800b0dfa00ec038807500de149c3ff87cf1c4a1574051891720862422051c36d06e238cc45b404580161bf401d890912161574022408f810e00ec047836306ce2382047c54f0116002c01d807100ea01bc047890f20fa200c3b381a902124434033408f8076022c81f80e50ebd022e047803b01462474045800510ca241c82086410f921f3c3ce88e10a9e01c4039836306ba1a5441740a38076001404788650c9e002c37d90d51212241c47083630142485c48b40a180ea01bc32283b5144602663e78508811f022c04383670a9e40fc3b3836d11d2025447a836d011e485c47d40958d5e235a047c08b010e40fc1b687630f9e01d40378cdf11d10236357915e8117193c005803b011a022c48a408d8c9e002c1b6805d01171bf49ac4087800a00ec430836d10c90186069803b120d002e47f803b06da2482002c0050016454446e400b8192001601d80cf00c20d2c030800500e201d40378d45001636ba030c06100cd00160028067000a01861b680cc80370db444f40058036001486d86c900da01c4037910d02360d2c188891b1a3e24cc72289748037001486d807100e6018400d806781162382030c00521b60db4065807100e6006e1a88d9a801b4104452400b83664432002c00b000a06cc00d910d00190016002801b010e003200dc3711e59003645d836d116d001600580050c5e39043148631001a006c8c280e100c206bc690808d00ce4b3c28080dd058e3734047858f1c5102368fb8d4a80c300143178629001a006c8c2806f1ab6355406e8675060a350200dc00d0c6218a4002862f003601840378d5b000a037418486731a81019e36285f280c31bec34580ad24ad003637b86310c520014317800b01c200340da81af0036023437a8d2100c216342c58e270db6385a030cdcd01b90036005800d01c218bc03780611aae16242828d5880c3002c006806f000a0384314862f00c2026469740618c5e01bc2c58d590a0211ac0308d4a801b01bc00280e10c5218bc0338cb5012a11240508d2f0b0e028c0068061259d028e2b588ab19ee242a050c0050c5203840338095013306c4814843509e90256317806f1aae16242c68d591a5e06c40ee86f5086a0eec36b800d2126495c6a14067800a038431886290c5e39040da81af0036023437a8d21001a37342c6858b1c4e1b5c98692ce801b15ac4ab400b801618bc005800500e201bc3148631001a349c6e2801b1b7e02346908dad0cea037200dc63107b23cec37d893f003500360058629000a3904033800d05a6460a006c00d045a0f62006c00d014a028c038806f1a3234a468e8fc90bca09ac3d34067801618c4314800500e201bc0338d231b82023406e8d210ce636a2046c6fb0d1e33847914067801618c43148005011a0384038806f0b1a019c06e868f19c23c8c7488d16811b1bec07080dd00cf163422988a5120e01bc0398094801701c40398da3001601cc03886f71b49002e03880731b46340c002862b00161bec1ec8d9f0df61bbc681807100e634846cc867901b9002e681807100e6189c90a8d9101c216342c58d9f1b42036428b846c800b01d4054806f00ce001405d8d50800b001403380a9011a002c25a807500de05c40ca8d1300e634f404c896f23a618b41f2848b0a0a4b0204cc099014a01d403785e30bde0b3469b400b80ce01bc03a80a902e200140ca8d13011a353c07584b71a9a002c28b83e8801701bc03a800d0016028405185e30bde34dc1968ffd04a102ee04686f71a9d02a60028e80811b0014033808d03ca3a040b8408d800a15fa043c06f00e60d4469c40058ab64d1c033808d01be00140e080db01a601c403784531612348a002c07501a2019c03780871a5640440548004810f156c9a381eb00ce034405d808681a3436c00240bb8ab6071403a806f00da01cc69e8285185617241f086a4815314cc037807500e6019c0768d3c800b021c24486c70316062406a855b268e019c0cb806d00de339c21280bb0af203a40548283118e465463e8d33000a141406b4087810e325c05dc0b30316019c03680ef24121094327855b268e14ec090853701760a1438785ad01a20ae2077c0670ab601b403a806f00e614d469e82850922048429d40eb92160db4477408780da019c2ad9347010e00740c4812101d203bc0758b1a81df170c1f540ed8ab603ae141853a81d3193c03a806f00e613140748d3d0c5a25f2074c64f0c5e16b415b40878c9e062c0c4808701d200ac05d82850e1e49742628dd281d3193c0c58087031200a419286a481ab120c8e640d18d8a31f2033c0670ca64b0c37d8b350292038407287e101a224e448788f1128a0d7c35888410c8a416c4ae40d18df60344470890906ea11e46b488ba81a30db41b888e911d622dc4e786c91d562392033c06701c20f6406e808d01a2114c06940d180e201d40398db91b3e0a9c3178da90ce63702046c8e122a2022e1ba88ba80cf034437786fb00ce03540c4818b01160234043863309aa18e206ac0d10df601d403780e101ca1f2406e8cdf01a90396072890f01cf0db447840e58ff201c403a907c80cf019c06890db0df61bbc0d781b3011a3a0490285350a6e) (ReplayFast.packedGroup 6 0x6623286050c36322c0508019015902c6009905b08ca2a2c3028c8b0c2e0dec64640ada27e08c42de864d20b61ab486983ab06f602b44ca8a0b00ee299a056c6ad0c0a2bd44f38bf50d9e3102028c30301620d8c51b8b7b015a2ea41a780510b2e2c6458940ad81620d8c51b80ad0c222e92058c303015a26544e289e5016218444f540b1932a0d3c0288597135e09244f340ada0b602b44d38363157902b61b08369137500663818018808b18f406392b7046e0d1c95d833504de0114056825306760c1c07a838e815b1dd47c84045a5760cd495b85c30d9a01146b38639029a41344db40ab865211941948b1681531a5c58640a586ea362459840a384661b3a046d0bf0f620232050c01b095900fe82d801b00421d3401f4099805213645f7409586420c02045c239047e33c42ed85bf171500fe045803f0d5a19442de8d07075644fc118811d012a263450080771489025668383ab227e08c430286ad0b7a04743288ad3011f272403b8bd4811700fc68383ab227e08c400d808b06e2006c35a811d008626843028b3913662acc5b084eb0f55022e35685bd023a19441b889fd131201dc50e403f80364844017c6fb1f1a00bc37283e8804b0094705402f805e3e5a01ac03517d60db45d04035918a025c01a85c518fd00d601a8c790086321404b8617150500d6252803518fe025c2c286ad18ba0524273905b15de41ac41b8ba106c21c4c3248c3a806b025c2c28034805300fc0148bdc807f484c01f811f17bd00a601480b6807f00a45f08601148d00a601f8be300522f7c3028a46807f00a45ef8a4710560184591402980520b545f1804301622f72014c2d500522f74746823123420eac5f1905b159216ec32886ad005a270403b8bca805300d45f14005800a00fa00ec01d1a0d008e1ee8e44803b1b347fc84070786005c1e5922512be16ec2028e4502020b6200dc01b074a00741888023005229fc01383a30ef60fa200dc34922660f941f183112142006c19e405f80be2ddc11b8aaa80bf08f4837404780be04ac4594019808e21a2003c019000d021e0488243000d01f608686ef21c501d630985f9151901ce08c8bf680e3322c8f48c8880df46fc8dc8acc80db08dc12a8285045d019e3628eaa80c30924018c357006101461aa8597006100ee5108375146d006e2668f5e801b1ac47e5400b870a1df2002c00500260034065800a801b0db4005c00b000a171401d800d003600141bd82ab0c0a222201dc00d00760184005400d800a004c002800d00760144031860505562364718861b1a0e0b6c1e3894d09ba0f7c4ab405180de010c00d800d000a01d4442888720d640ec275888100a224da01dc00b000a003401d80130c2e1b542fe82ab000a1954036802111120844026888309ba220201dc6b50009006e00580210076006c033806f800a002c0b286050a420aaa033c0050d5a01b4039888910fe416c89f809110ea08c40c3825f10b9006e002800d003600ec005802100ce01bc4b988d90c9a38c459b8969009a139c4a640678076002c010806d111244fc2de864d0476090c1a9806680df185c00240678c1e2aaa01dc06f00150036005800d0076019c037c5c50009019e00288f506ea004c4684061800a25cc00d8654808f010c02885628077001441a88370026416c3fd879f0f120014356807100ea00ec47d889f0e061944021805d20fa23c485c8861008e23a201dd13f046200ec1ba889a807701c4037807306c20d74150830f0c922302006c00b0036001432a800d11a20dd447a400da0b6001432a803b1162003445688a500ea01c441a87fb206222a43e590410b5e22ba006c8350f96003201dc0050caa20d43e5878900ea01bc039864300c208c401d82a111120da442e8941110e337c43f406182ca0012022c6cd241a0e9c015400d966e0034457403b80de01cc14e401b80260012005c00b123a001430b887c8017006c380800b10ca157c82b40358026031200dc0050036245c062800b22a2219200dc00b10ca01b42de913f20b6047411d824306422b840c383008017002c450800520b621f43088916801700140cb88730462241c356807304bd001601d800500ce021c01d8045000a22841b4800b00e201bc7198351122a153c01a81a7035207ac08480ab12162384007801a806b001401d800b05fe24243588765010e38cc48a854f06a2011445088e1006a006e292891c800b011400d8061000a0dc443b4061810e0d9c038806f00e60ba4030808b053e1b9c0d387650f5e3c52030c06104620014043800b03e6023c03e836b00b901f60058061046201f2047c8cd00fb1bf428a807c81171e2c3d68f1480c3021c174836700de01cc14c878d0eca40fc002800b06ae0dc43e688cc800b01140058005007601c436480610cd60bb4182834b0622369c80d833e80c30184118891b00150186043836700160014037807300c2018c17482990f1a1d94719886e80c320ac0054045811e011401d80e0808b002c01d804500c202e40334061808a021c030836d00161bf4712855d11d50186030854906ce010c01d807100ea1ac481887f906da23a467a80dc80c3022c0734045810e022c022895d0076022c487836700161bf4712855d127202844a2404580161bf404380610146011407183670a9201c403a806f0d5e191405080951082))) (q (q (ReplayFast.packedGroup 6 0xfc03280630bfa0f7c51e4065a0b60192030c04500ee416c039807b06be0d845038a0111aa2824030806500c5018601f85fd07be018203dc02520b601cc2c2814913ae456c12b90d7042216d203bd05b00e616140a489930b72261c273803d0c922642022c05b032e01142dc836320b628ea022c0730b0a052402d8045147628cc82d84e722b627fc03ac6491461011603985850292016c03a806300ee139c03d915b06da293c15a8045152901ee03a8063004b44fc82d802480ef016c3568a770ca244fc82d8231140e02b4531407580e601dc03a803f013a0f7c53940758cd601cc2c2814909ce133c03984e70cd616140a48075007b00f46b7407780e616140a4805b0bfa2a6c53c80610d6a139c1f340758c82016c535905b13ad01ce02d801300e601d45278371144901d6009807320b601d4500837113f901d6683913f046216f4326905b007e1ab41d5804b113a01dc4c68371131101ce01f800700e644fc11d90d7117e341a039c05b10d62a4a038c243227d01be4b388d280b7026c02d9151043a031202bcafb0c1224ea025c3c30b7a435c326823b1c8a061c025805680d3009489f4061a0b62842024c61b014218442518696806b1294040403188ca02ac595400f976e003c9648030801f1fb4600804916d64aec1a3800f0ada00645db915113ea064c0c08db510d615ea007c061001e01245b5400f8fda300495d8347256e01a4007870507aa1b02007c7ed18024aec95b8347190600d400789f480d31fb460092b7068e0c4401a89f500d22cdc4de864f259901a63f68c01256e0d1c95d8c83001f2edc64c800f19461c0c46f86c080c301249648b6a80930dd45db4035806a2eda01cc12f11c620b48f3811313c62cfc0984035a2a200c61ba8b6a801b0034033802f00c22fa2006c00d17d200e45f6400d801a26e40188067047e01a2018cd8d001b019c0068bed009200345f6806700620b5401a4031949209242f183290062019a024c82b164900360068be900731834524400d809220a45e68067005e00344e1913f047e46240378acb060a236c01c406f80ce00bc5f68a49046208fc5028aca801b019c0178bed14921904326920f00fe2f9c0148453001a44fc3c78231047e2b2c46d829b049e19ea024c067005e2fb45e686410c9a01bc4e1920f00fe00a40a4804880df019c0178bed0c824c2c023802880cf2fbc01f8a4900de2b2c0338be9227e08c4356864d0b7a185c6838605179a2fb41d5803500ee00b44e1406f807e416c0338be880c301840338bef10561302033c0130c1217dc05f8bed09d200d2030c8930141015640f8dbc807f006c01f40518c9a16f4037403f93e6028430d8615007e018a01dc70305fa194c2d98037a172006601d8019006e3d1201dc02100764d7401d805123d2006428886e917ea1bf47578a4b00c22c9a028c019007615ec0288be517e215ac02383570a2e01540144051a37600ea00cc01922a202ea01dc07500ce00dc028828b003201c401d807280a30144046807520b62e92028c36d00ea0144033807117e6292c03d860517e9023603a8071003200ec579407580e2014401b864b003230440624071806e01c45108067016101c60288617006e0324033c06700a200dc32a40658e060192033c06720b616f43268d07227e00841e1806f80ae012c143904480cf0064033924f1919019e545861700a300645d4837522a22d7201dc5bd012900de8a8801980ea00648dd8019008e014401b8071018e006403a80b723d200ec046814901721abc1b88acd2392019c03782a3179d02e65108aad164e2d5417482fb03e60e02046c08d16ad02de063803b016e01ce0398bf2816f02dc05c80b7018e0dc42fd8b58816f02dc063c01906e601d2038c019007626544f289c506e226bc415860d13d100de00c8075007600dc54589e5187e01c45ab808d00c2322a046c59706e22fca038ca8b069e20ac5f98c8d05de02342f191d500e2135c27c408d905632345458601191500de01b808d018e018c2fd8c90818f18342fa8a8c817317ec5fa408d803201d404683571cc1023600c9347008e158a01bc01905aa006403a91e905ba165c028803713a6299c5e78c43187a07cc0464037803201d48f486af018e032c4ca80631512126c26b80370171032e00c80c70c1a006403a837106e62d6a063c597149618345fb4019807600646478a91018e2fe406585fb012e14c459940cb8032311401d8c8f152227ac57c85fb0a3e025c1bd8c92818f00641b68ba880eb028400c80750076323c3098a9080eb0d5c05080c70196182c03181a500e9033630980a08197028430980c7807600845f9801b00e70dc45ab406f80de01ca01dd05b003200ec06380cb15f227ac5488c93009a0bac63186b1188a0a8c118913e8197031c01d91bb01960dcc06440cb818e032c525860126b62fd2065c0c706da0dc41b98b12818f008400d803b018e03265ad837117ed031e01080a1018e186452540c78036028430c80b881770dc479740b986e2288205bca2101630dc4525403b803200bc01d801b004246a201dc019005e013402185630ca22ea41b6906717f1006600c8873046202c4356801308ca00ec30b8c8d15ee310c4f4864d015900ee009803a803321cc11880b10d5a004c232864b06f6006454589951416299c056c5bd00f1) (ReplayFast.packedGroup 6 0x25c35e864d0b7a21043fc80a9128201c405f831903560064059803701c62aec049800a808b193401080a921c6233c11d80448087018c0068021004a01a40438551001e032c11982f7260621ac1ef8838807b4adc028400d801a00f40298060807b02e4075803d0086013a01ec0eb016e0034034805501a2026c02d803d00ce08fc036c60d001d019e1ba833300fd016e01e80730186180404b805b046208cc007805d8c9a438a02dc6b10dda1e3c676808c80ab003405d801b01b20d241b68601012e007406a402b862201bc0368cee803f00c42a88048800b0dd4002400d803e0154007800d0136012c2fd809706e200ac02d400d81764544006836d009d003600f8055020a003405d80d100d202dc05c847b0302211c3f3876510821fe400d8055001e0a2c23c85d30be21ddc04f80a70352283406083b701121cb43f980a0801b003405c40558ca6022a006c0e9003e03c41b6800c80574d5402a400d876a173400f85510056025402e801b01ce0f7c00680990b2501761ba807e80571c0407090e6805317ec04b401f81b203ac00f800f020a00a4015808d00e6013c1da85fb01ca0982015c0eb0056010e1b6804c805701a407580cf016e007c08280d9001e03bc376878f06da020c4474029812201dc01480a30055007e07580cf01b201a4021806700ee00a401580dd003e0ba402e81f30f4635c43868caf228632aa033c0eb01b201a40638043019e02f403f8095000a0d240088066818f010c06786b101de017605b88210f520db478a804d03e6017205ec329017501a606380bd00d20322063c0db15b22ed406340db81ea03cc035408b81b6022a07ac0e901e71914078d05b001d03be1b6806481db180490d809681d7454405d40e986da0232028c05106ea0182041c065010601aa073c097001e17ec01e8ad92605039620c8d05012d02861f680a08033109400c40e38ab60062070c5570031034e2a586ea800b152c00240bf9c16150a05bc0d3017e18ec05b40df81360dc402d401380720dd4025400f8026003a052c01301490266009809881bb004c50c40538026014a020c0130081036e00989228007004c00140978026025a06cc0131315035e009866481ab004c2f640d38026151a068c0130bbd033e00986468197004c15940c9802626a2063c013092d031600981fe8187004c09c40bf8026030a05ec013160102ee00992108173004c85940b7802627ba058c01312d902b6009895a8157004c4a840a980262612050c01309e102760098c868137004c5c2409580262fea048c013186d023e0098b44811b004c5eb40878026315a040c01313f501fe0098b3080f7004c54c407780262baa03ac013160d01ce0098ad480e3004c64e406b80262e5a032c013158901860098bba80b7004c58e405980262e7202bc013156901460098b70809f004c4e5404d802626fa025c013148101260098a70807f004c543403d8026295201cc013145500d600989b48063004c53e402b8026277a012cc750027004c82d802500b6454458b802b0da600c4381930280630094018805b22a22c5a018c8bd0049004e01c8013006a00e4015805b00620dd45d94039804a44fc01f804b1a0d00d6015803900b618145b3402580260092013c23b134a009c0488d7a805b4adc95d87031845009601c8605004a00b489f90d7007e021c0158039006a185c6294035806a00b489f82310b7a19343568079005627da01ac02d20b600ac12c4025805a416c01580390062009401a8617160500d60128035005a00ac018913f04621ab401e837113920a8c5ea403d805600e430b8b6c804b00940164035806200b489f823120b616f4326802b00721ab401a90d30756012401e8ab280930ba4047403d86e22b4a01ac03516060bbc569403585d20bac60140318c0a00e2016c0390c0a016c0158b67015600b401c8ad9193d00b602d802d233600ac01c860515fa31344f8864922b600d4024402d807221ac018402b8056004c4f9802d09d20142018c8730462016c35680ab00622ac45a086cf136100b6015801313e60f7c015801313e600f4027804d005600b402b403d809a016c01580130da60524054906b106a1f8c032802d00b201841be915b007a0134015801300ca00b402c803b00c3016c36980a902922d44030402d8a4200b404040658056016c00986d3015205245a8887300ca4c6433080bc80cb0594026802b00b60164030c6b7206d015e01580518072185c31b404d809a0144015853106ea015a028c05b0056004c02685310072185c5b4404d987200ae326803f227e416c03588cf00a2416c01f807121ae1934035913f047600ac0c3922b023e33bc46783ab250a001c38484c10dba3822022c007117d00f602d89ed15d201141b4803d15d9011602d88d513c100f62a7856b0fd2068447e403b917a3c1410392470de21aa4351866d1f5500e601c803b009a00fa01cc03b006a00fc02d888b0a1a00e201dc0730b0a016c0a48045007a266451d8a7700e6139c35a86d51066213c02d806100ca456c15a803b1929019603986b50daa20cc427805b06be0d84527803b141d018602d8a6b00e61ad436a883b102a00fc031914b0bfa15ac54d83df150100f603985850292416c0308a3313fe139c03280750079019603080731466416c4ff804500ee0d9451688d5146a)) (q (ReplayFast.packedGroup 4 0x4b342fa89bd012d001e00580190012001c082801500ae00d401c8041140a023a00ac3750025001e00f8097001a002c010801506720d4c0038023063d007e004860100260dd401c4019801a0d4c9238207024622f40a18fd50711004e00680130646002c01d800c80270164358800b00120134025806500d6147c3008a05001e025c118805c801700640098019009200c4004801f0016003403492b7257608fc084800f259200fc23b85f5014e025c3f38847010a035a00cc0090032486c0364019812e006400785f5001100665da800c80170024358810501da00c2004c00d00161c0c0348025003200240138327021200a4018807b15ca034c01f4029801a008456c92b7002a0c7c636800f00520f742f440278016009400c800d15b2363c0068ad9005a00340108ad900124aec0848027001a1c0c03480ab0162114406980ac8013003401080070056002400893428057003456c80b51b1d002e005802b01020d8c030402ba2a20142012c3530019002e01280870aa21ac4054800d00d2211c3f3800b003201c40288037001e07a4981809d066a00aa01bc0510016003411f92b6803321ac006400b801a002c118803c8017003401e8025010e1ac403a80430c9a16f400580790101002e03a8043048608ec0068025010e15443588069008a) (q (ReplayFast.packedGroup 3 0x1c017800121760c1402f8399211500067a3800104ba480a000c003008e1c24003802f1e8e002440c800518c22b5c0058517060a130412e84d917320002005c003021a1bbc0b740079e8e2c5c0668003000e46b448f40098f9a000a002c0050006002400586a30d4e1b7c3778327170602bc67485d9003600847a380cd162d002e75180028013000c17c81671cca0fa2003cb170bf63d1a002c3570007001c1b68003000a362406f4007800a000c052809a800b1294001c007001a00841a3800f003a025c009800b00320314004866b00d218040018011007e0014435807a801f003400392b706220d1c0058009001e) (ReplayFast.packedGroup 1 0xc1ab8003118a000c0198003000e0004086807d0b761bbc11d8243002e08342ec40018006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31549 : (runProg 6 (evenMask 217) (s31549,get4 s31549 0) p31549).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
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
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 27] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 54] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h31 h52 h63 h64 h76 h84 h90 h93 h94 h99 h102 h103 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u95 := (R u31 Z1553 31)
  have u35 := (R u99 Z1765 99)
  have u116 := (R u52 Z2666 52)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s31549 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3739,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z791 76),(R Z5060 u84 84),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u52 Z1838 52),Z5641,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u52 Z2673 52),(R Z7692 u28 28),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z265,(R Z4151 u84 84),Z265,Z265⟩,⟨(R Z1049 u53 53),(R Z5159 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u121 Z2112 121),Z5804,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z2913⟩,⟨⟨(R u65 Z428 65),(R Z4416 u93 93),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1228,Z5301,Z1228,Z1228⟩,⟨Z2276,Z6890,Z2276,Z2276⟩,(R u126 Z3304 126)⟩,⟨⟨Z609,Z4704,Z609,Z609⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5516 u93 93),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2452 u103 103) u127 127),(R Z7217 u28 28),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3818,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),(R Z5094 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1894 u53 53),Z5691,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u52 Z2691 52),Z7812,(R u52 Z2691 52),(R u52 Z2691 52)⟩⟩,⟨⟨(R u7 Z308 7),Z4203,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1101,(R Z5184 u84 84),Z1101,Z1101⟩,⟨Z2162,Z5855,Z2162,Z2162⟩,(R u121 Z2956 121)⟩,⟨⟨(R u76 Z477 76),Z4463,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5432 u102 102),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R Z2318 u61 61),Z6926,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3353⟩,⟨⟨Z664,Z4922,Z664,Z664⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5554 u93 93),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨Z2489,Z7339,Z2489,Z2489⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3873,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z909,(R (R Z5113 u84 84) u93 93),Z909,Z909⟩,⟨(R u7 Z1987 7),(R Z5727 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u62 Z2786 62)⟩,⟨⟨(R u7 Z336 7),(R Z4327 u102 102),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R Z5229 u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2219,Z6329,Z2219,Z2219⟩,(R u57 Z3032 57)⟩,⟨⟨(R u76 Z523 76),Z4556,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1391,(R Z5458 u102 102),Z1391,Z1391⟩,⟨Z2348,Z6989,Z2348,Z2348⟩,Z3412⟩,⟨⟨(R Z702 u94 94),Z4981,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1740,Z5589,Z1740,Z1740⟩,⟨(R u121 Z2542 121),Z7391,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3663⟩⟩,⟨⟨⟨Z164,(R Z4067 u93 93),Z164,Z164⟩,⟨(R Z969 u67 67),(R Z5136 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z2056,Z5759,Z2056,Z2056⟩,(R u117 Z2852 117)⟩,⟨⟨(R u71 Z368 71),(R Z4371 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1182,(R Z5262 u102 102),Z1182,Z1182⟩,⟨Z2248,(R Z6796 u28 28),Z2248,Z2248⟩,(R Z3120 u122 122)⟩,⟨⟨(R u76 Z583 76),Z4641,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u62 Z1509 62),Z5489,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2393 126),(R Z7058 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3454⟩,⟨⟨(R u71 Z740 71),Z5023,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u99 Z1805 99),Z5614,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R (R Z2612 u116 116) u122 122),Z7490,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3753,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u76 Z797 76),(R Z5064 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u99 Z1849 99),(R Z5656 u102 102),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R u52 Z2677 52),Z7724,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z270,(R Z4167 u84 84),Z270,Z270⟩,⟨(R Z1070 u93 93),(R Z5165 u84 84),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 Z2121 121),Z5817,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R Z2925 u116 116)⟩,⟨⟨Z440,Z4431,Z440,Z440⟩,⟨Z1232,(R Z5418 u93 93),Z1232,Z1232⟩,⟨(R u76 Z2281 76),Z6896,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3318⟩,⟨⟨Z629,(R Z4906 u84 84),Z629,Z629⟩,⟨(R (R Z1653 u94 94) u95 95),(R Z5525 u93 93),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨Z2459,Z7283,Z2459,Z2459⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3827,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z853 65),(R Z5099 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,Z5699,Z1925,Z1925⟩,⟨(R u117 Z2755 117),Z7847,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u7 Z315 7),Z4215,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1108,Z5209,Z1108,Z1108⟩,⟨Z2180,Z6029,Z2180,Z2180⟩,(R u121 Z2963 121)⟩,⟨⟨(R u76 Z481 76),Z4475,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1341,Z5436,Z1341,Z1341⟩,⟨Z2323,Z6931,Z2323,Z2323⟩,Z3372⟩,⟨⟨Z677,Z4935,Z677,Z677⟩,⟨(R u65 Z1704 65),(R Z5564 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2497,Z7348,Z2497,Z2497⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3877,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z926,(R Z5118 u84 84),Z926,Z926⟩,⟨Z2030,(R Z5735 u102 102),Z2030,Z2030⟩,(R u62 Z2792 62)⟩,⟨⟨(R u7 Z340 7),Z4337,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u31 (R u7 Z1143 7) 31),Z5237,(R u31 (R u7 Z1143 7) 31),(R u31 (R u7 Z1143 7) 31)⟩,⟨(R u99 Z2224 99),Z6677,(R u99 Z2224 99),(R u99 Z2224 99)⟩,(R u121 Z3048 121)⟩,⟨⟨Z538,Z4564,Z538,Z538⟩,⟨(R u90 (R u76 Z1423 76) 90),Z5466,(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨(R u62 Z2358 62),(R Z6997 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3422⟩,⟨⟨(R u7 Z707 7),Z4986,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1753,Z5596,Z1753,Z1753⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7418,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3671⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4084,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z976,(R (R Z5141 u84 84) u102 102),Z976,Z976⟩,⟨Z2076,Z5771,Z2076,Z2076⟩,(R (R Z2876 u103 103) u127 127)⟩,⟨⟨Z387,(R (R Z4379 u93 93) u102 102),Z387,Z387⟩,⟨Z1193,Z5271,Z1193,Z1193⟩,⟨Z2256,(R Z6840 u28 28),Z2256,Z2256⟩,(R u62 Z3192 62)⟩,⟨⟨(R u76 Z588 76),Z4663,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u62 Z1520 62),Z5496,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u63 Z2404 63),Z7077,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3469⟩,⟨⟨(R Z754 u95 95),Z5033,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R (R u99 (R Z1816 u67 67) 99) u103 103),Z5619,(R (R u99 (R Z1816 u67 67) 99) u103 103),(R (R u99 (R Z1816 u67 67) 99) u103 103)⟩,⟨(R u99 Z2655 99),(R Z7568 u28 28),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3759,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z803 76),(R Z5068 u84 84),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1857,Z5663,Z1857,Z1857⟩,⟨(R u52 Z2681 52),(R Z7754 u28 28),(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4177 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1082,(R Z5170 u84 84),Z1082,Z1082⟩,⟨(R u121 Z2128 121),Z5829,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z2929 u116 116)⟩,⟨⟨(R Z462 u12 12),Z4440,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R Z5422 u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2285,Z6901,Z2285,Z2285⟩,Z3322⟩,⟨⟨Z647,(R (R Z4910 u84 84) u102 102),Z647,Z647⟩,⟨Z1659,(R (R Z5532 u93 93) u102 102),Z1659,Z1659⟩,⟨(R Z2475 u64 64),Z7295,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3854,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z864,(R (R (R Z5104 u84 84) u93 93) u102 102),Z864,Z864⟩,⟨Z1943,(R Z5710 u102 102),Z1943,Z1943⟩,(R u117 Z2764 117)⟩,⟨⟨(R u71 Z320 71),Z4231,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1118,Z5216,Z1118,Z1118⟩,⟨(R Z2187 u122 122),Z6081,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u90 Z486 90),Z4495,(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1370,Z5441,Z1370,Z1370⟩,⟨Z2334,Z6955,Z2334,Z2334⟩,Z3378⟩,⟨⟨Z682,Z4960,Z682,Z682⟩,⟨Z1724,(R Z5570 u93 93),Z1724,Z1724⟩,⟨Z2502,(R Z7357 u28 28),Z2502,Z2502⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z943,(R Z5122 u84 84),Z943,Z943⟩,⟨Z2042,(R Z5741 u102 102),Z2042,Z2042⟩,(R u126 Z2809 126)⟩,⟨⟨(R u7 Z344 7),Z4347,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u31 (R u7 Z1149 7) 31),Z5241,(R u31 (R u7 Z1149 7) 31),(R u31 (R u7 Z1149 7) 31)⟩,⟨(R u99 Z2233 99),Z6719,(R u99 Z2233 99),(R u99 Z2233 99)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u76 Z575 76),Z4584,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1430 76),Z5475,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u62 Z2365 62),Z7026,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3428⟩,⟨⟨(R u7 Z716 7),(R Z5002 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1760 u102 102),(R Z5601 u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u52 Z2576 52),Z7443,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3677⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4115,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u52 Z983 52),(R (R Z5146 u84 84) u102 102),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R (R Z2080 u102 102) u103 103),Z5777,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,(R u52 Z2884 52)⟩,⟨⟨(R u1 Z401 1),(R Z4391 u93 93),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1203,Z5282,Z1203,Z1203⟩,⟨(R Z2267 u12 12),Z6874,(R Z2267 u12 12),(R Z2267 u12 12)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u76 Z592 76),Z4676,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u63 (R u31 Z1560 31) 63),Z5506,(R u63 (R u31 Z1560 31) 63),(R u63 (R u31 Z1560 31) 63)⟩,⟨Z2423,(R Z7132 u28 28),Z2423,Z2423⟩,Z3475⟩,⟨⟨Z773,Z5042,Z773,Z773⟩,⟨(R u52 Z1830 52),Z5625,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u99 Z2659 99),(R Z7592 u28 28),(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3780,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z817 1),(R Z5089 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1871,Z5672,Z1871,Z1871⟩,⟨(R u52 Z2685 52),(R Z7763 u28 28),(R u52 Z2685 52),(R u52 Z2685 52)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4184 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1097,(R Z5176 u84 84),Z1097,Z1097⟩,⟨Z2151,Z5841,Z2151,Z2151⟩,(R u57 Z2945 57)⟩,⟨⟨(R u76 Z470 76),Z4448,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1277 121),(R Z5426 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2289,Z6919,Z2289,Z2289⟩,Z3328⟩,⟨⟨Z653,(R Z4915 u84 84),Z653,Z653⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5542 u93 93),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2482,Z7332,Z2482,Z2482⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3861,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z897,(R (R Z5108 u84 84) u93 93),Z897,Z897⟩,⟨Z1949,(R Z5718 u102 102),Z1949,Z1949⟩,(R (R u117 Z2770 117) u125 125)⟩,⟨⟨(R u71 Z330 71),(R Z4316 u93 93),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1127 u94 94),(R (R Z5224 u93 93) u102 102),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2210 u35 35),Z6213,(R Z2210 u35 35),(R Z2210 u35 35)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z517 u12 12),(R Z4523 u102 102),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1381,Z5449,Z1381,Z1381⟩,⟨(R Z2344 u125 125),(R Z6972 u28 28),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3385⟩,⟨⟨Z693,(R Z4970 u93 93),Z693,Z693⟩,⟨Z1734,(R Z5579 u93 93),Z1734,Z1734⟩,⟨Z2506,Z7383,Z2506,Z2506⟩,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3885,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z964 u67 67) u84 84),(R Z5131 u84 84),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z2052,Z5754,Z2052,Z2052⟩,(R u63 Z2830 63)⟩,⟨⟨(R u71 Z364 71),Z4359,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),Z5253,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2243,Z6773,Z2243,Z2243⟩,Z3104⟩,⟨⟨(R u76 Z579 76),Z4615,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u76 Z1439 76),Z5483,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 Z2380 126),Z7033,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3445⟩,⟨⟨(R u7 Z723 7),(R Z5010 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1764 u102 102),Z5608,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R (R Z2607 u116 116) u122 122),Z7479,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3691⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4132 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1028,(R Z5152 u84 84),Z1028,Z1028⟩,⟨(R u57 Z2089 57),Z5797,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u52 Z2897 52)⟩,⟨⟨(R u65 Z421 65),(R Z4403 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1217,Z5290,Z1217,Z1217⟩,⟨Z2271,Z6886,Z2271,Z2271⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨(R u76 Z596 76),Z4688,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u63 (R u31 Z1571 31) 63),(R Z5512 u93 93),(R u63 (R u31 Z1571 31) 63),(R u63 (R u31 Z1571 31) 63)⟩,⟨Z2440,Z7169,Z2440,Z2440⟩,Z3501⟩,⟨⟨Z782,Z5049,Z782,Z782⟩,⟨(R u52 Z1834 52),Z5630,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u52 Z2669 52),(R Z7647 u28 28),(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3741,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z794,(R Z5061 u84 84),Z794,Z794⟩,⟨(R u99 Z1845 99),Z5644,(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u52 Z2674 52),(R Z7693 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z267,(R Z4155 u84 84),Z267,Z267⟩,⟨(R u117 Z1053 117),(R Z5160 u84 84),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u121 Z2115 121),Z5805,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2914⟩,⟨⟨(R u65 Z430 65),Z4421,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1229 u84 84),Z5304,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2277 76),(R Z6891 u28 28),(R u76 Z2277 76),(R u76 Z2277 76)⟩,(R u126 Z3305 126)⟩,⟨⟨Z620,Z4723,Z620,Z620⟩,⟨Z1649,(R Z5518 u93 93),Z1649,Z1649⟩,⟨(R (R Z2453 u103 103) u127 127),(R Z7238 u28 28),(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),(R Z5095 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1897 u53 53),Z5693,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u52 Z2692 52),Z7814,(R u52 Z2692 52),(R u52 Z2692 52)⟩⟩,⟨⟨(R u7 Z309 7),Z4207,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1102,(R Z5185 u84 84),Z1102,Z1102⟩,⟨Z2171,Z5860,Z2171,Z2171⟩,(R u121 Z2957 121)⟩,⟨⟨(R u90 (R u76 Z478 76) 90),Z4464,(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R (R u90 Z1338 90) u122 122),Z5433,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R Z2319 u61 61),Z6927,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3355⟩,⟨⟨Z666,(R Z4923 u93 93),Z666,Z666⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5557 u93 93),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨Z2490,Z7340,Z2490,Z2490⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3874,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z910 90),(R Z5115 u84 84),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1992 7),(R Z5729 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u62 Z2787 62)⟩,⟨⟨(R u7 Z337 7),(R Z4328 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u31 (R u7 Z1137 7) 31),(R Z5230 u93 93),(R u31 (R u7 Z1137 7) 31),(R u31 (R u7 Z1137 7) 31)⟩,⟨(R u99 Z2220 99),Z6337,(R u99 Z2220 99),(R u99 Z2220 99)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z526 76),Z4557,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R Z1392 u95 95),(R Z5459 u102 102),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u62 Z2351 62),Z6991,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3413⟩,⟨⟨(R Z703 u94 94),Z4982,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1741,Z5591,Z1741,Z1741⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7394,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3665⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4068 u93 93),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z971,(R (R Z5138 u84 84) u102 102),Z971,Z971⟩,⟨Z2073,Z5766,Z2073,Z2073⟩,(R u117 Z2855 117)⟩,⟨⟨(R u71 Z369 71),(R Z4372 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1184,(R Z5263 u102 102),Z1184,Z1184⟩,⟨Z2250,Z6807,Z2250,Z2250⟩,(R (R Z3121 u116 116) u122 122)⟩,⟨⟨(R u76 Z585 76),Z4643,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u62 Z1510 62),Z5491,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2396 u102 102),Z7062,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3455⟩,⟨⟨(R u71 Z742 71),Z5029,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R u99 (R Z1813 u67 67) 99) u103 103),Z5615,(R (R u99 (R Z1813 u67 67) 99) u103 103),(R (R u99 (R Z1813 u67 67) 99) u103 103)⟩,⟨Z2613,(R Z7491 u28 28),Z2613,Z2613⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3754,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z800,(R Z5065 u84 84),Z800,Z800⟩,⟨(R u99 Z1851 99),(R Z5658 u102 102),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u52 Z2678 52),Z7727,(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨Z287,(R Z4168 u84 84),Z287,Z287⟩,⟨Z1076,(R Z5166 u84 84),Z1076,Z1076⟩,⟨(R u121 Z2123 121),Z5823,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R Z2926 u116 116)⟩,⟨⟨Z447,Z4435,Z447,Z447⟩,⟨(R Z1233 u84 84),(R Z5419 u93 93),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2282,Z6897,Z2282,Z2282⟩,Z3319⟩,⟨⟨Z632,(R (R Z4907 u84 84) u93 93),Z632,Z632⟩,⟨(R (R Z1654 u94 94) u95 95),(R Z5526 u93 93),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,⟨Z2461,Z7284,Z2461,Z2461⟩,Z3531⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3829,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u65 Z854 65),(R Z5100 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,Z5700,Z1928,Z1928⟩,(R u117 Z2757 117)⟩,⟨⟨(R u7 Z316 7),Z4219,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1112,(R Z5211 u102 102),Z1112,Z1112⟩,⟨(R Z2183 u122 122),Z6041,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),Z4477,(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u31 Z1353 31),Z5437,(R u31 Z1353 31),(R u31 Z1353 31)⟩,⟨Z2326,Z6940,Z2326,Z2326⟩,Z3373⟩,⟨⟨Z678,(R Z4952 u93 93),Z678,Z678⟩,⟨Z1712,(R Z5566 u93 93),Z1712,Z1712⟩,⟨Z2498,Z7349,Z2498,Z2498⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3878,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z938,(R Z5119 u84 84),Z938,Z938⟩,⟨Z2032,(R Z5736 u102 102),Z2032,Z2032⟩,(R u126 (R u117 Z2800 117) 126)⟩,⟨⟨(R u7 Z341 7),Z4340,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),Z5238,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u99 Z2226 99),Z6705,(R u99 Z2226 99),(R u99 Z2226 99)⟩,(R u121 Z3058 121)⟩,⟨⟨(R Z545 u67 67),Z4571,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u90 Z1424 90),Z5468,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u62 Z2360 62),Z7012,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3424⟩,⟨⟨(R u7 Z710 7),Z4989,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1754,(R Z5598 u102 102),Z1754,Z1754⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7430,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3672⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z4096,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R u52 Z977 52),(R (R Z5142 u84 84) u102 102),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R (R Z2077 u102 102) u103 103),Z5772,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,Z2878⟩,⟨⟨(R u1 Z389 1),(R Z4383 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1195,Z5275,Z1195,Z1195⟩,⟨Z2259,(R Z6843 u28 28),Z2259,Z2259⟩,(R u62 Z3193 62)⟩,⟨⟨(R u76 Z589 76),Z4667,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u31 Z1554 31),Z5497,(R u31 Z1554 31),(R u31 Z1554 31)⟩,⟨(R u63 Z2407 63),Z7078,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3470⟩,⟨⟨Z758,Z5034,Z758,Z758⟩,⟨(R (R u99 (R Z1817 u67 67) 99) u103 103),Z5620,(R (R u99 (R Z1817 u67 67) 99) u103 103),(R (R u99 (R Z1817 u67 67) 99) u103 103)⟩,⟨(R u99 Z2656 99),(R Z7578 u28 28),(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3760,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z808,(R Z5070 u84 84),Z808,Z808⟩,⟨Z1859,Z5665,Z1859,Z1859⟩,⟨(R u52 Z2682 52),(R Z7759 u28 28),(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4179 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1083,(R Z5172 u84 84),Z1083,Z1083⟩,⟨Z2131,Z5835,Z2131,Z2131⟩,(R Z2930 u116 116)⟩,⟨⟨(R (R Z464 u12 12) u26 26),Z4441,(R (R Z464 u12 12) u26 26),(R (R Z464 u12 12) u26 26)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z5423 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u76 Z2286 76),Z6911,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3323⟩,⟨⟨(R Z650 u93 93),(R Z4911 u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1666 1),(R (R Z5535 u93 93) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2477 u64 64),(R Z7297 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3858,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z877,(R (R Z5105 u84 84) u93 93),Z877,Z877⟩,⟨Z1945,(R Z5711 u102 102),Z1945,Z1945⟩,(R (R u117 Z2766 117) u125 125)⟩,⟨⟨(R u71 Z321 71),Z4235,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1123 u94 94),Z5217,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2188 u122 122),Z6089,(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3018⟩,⟨⟨Z493,Z4496,Z493,Z493⟩,⟨Z1375,Z5444,Z1375,Z1375⟩,⟨Z2336,Z6960,Z2336,Z2336⟩,Z3380⟩,⟨⟨Z683,Z4961,Z683,Z683⟩,⟨Z1726,(R Z5572 u93 93),Z1726,Z1726⟩,⟨Z2503,(R Z7358 u28 28),Z2503,Z2503⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z954,(R Z5124 u84 84),Z954,Z954⟩,⟨Z2044,(R Z5744 u102 102),Z2044,Z2044⟩,(R u126 Z2813 126)⟩,⟨⟨(R u71 Z361 71),Z4348,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),Z5242,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u99 Z2235 99),Z6720,(R u99 Z2235 99),(R u99 Z2235 99)⟩,Z3071⟩,⟨⟨(R u76 Z576 76),Z4596,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),Z5479,(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨(R u62 Z2367 62),Z7027,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3430⟩,⟨⟨(R u31 (R u7 Z719 7) 31),(R Z5004 u102 102),(R u31 (R u7 Z719 7) 31),(R u31 (R u7 Z719 7) 31)⟩,⟨(R Z1761 u102 102),(R Z5602 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2585,(R Z7448 u28 28),Z2585,Z2585⟩,Z3679⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4116,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u52 Z986 52),(R Z5148 u84 84),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R Z2081 u103 103),Z5780,(R Z2081 u103 103),(R Z2081 u103 103)⟩,(R u52 Z2885 52)⟩,⟨⟨(R u1 Z402 1),(R Z4396 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1205,Z5286,Z1205,Z1205⟩,⟨(R Z2268 u12 12),Z6875,(R Z2268 u12 12),(R Z2268 u12 12)⟩,(R u126 Z3207 126)⟩,⟨⟨(R u76 Z593 76),Z4683,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u63 (R u31 Z1563 31) 63),(R Z5509 u93 93),(R u63 (R u31 Z1563 31) 63),(R u63 (R u31 Z1563 31) 63)⟩,⟨Z2428,(R Z7133 u28 28),Z2428,Z2428⟩,Z3489⟩,⟨⟨Z774,Z5044,Z774,Z774⟩,⟨Z1831,Z5626,Z1831,Z1831⟩,⟨(R Z2661 u116 116),(R Z7593 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3727⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z823 1),(R Z5090 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1873,Z5673,Z1873,Z1873⟩,⟨(R u52 Z2686 52),Z7804,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u7 Z304 7),Z4195,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1098,(R Z5178 u84 84),Z1098,Z1098⟩,⟨Z2157,Z5844,Z2157,Z2157⟩,(R u57 Z2947 57)⟩,⟨⟨(R u90 Z472 90),Z4451,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u90 Z1316 90),(R Z5428 u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2295,Z6920,Z2295,Z2295⟩,Z3335⟩,⟨⟨Z654,(R Z4916 u84 84),Z654,Z654⟩,⟨(R u65 Z1692 65),(R Z5544 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2485,(R Z7333 u28 28),Z2485,Z2485⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3863,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z899 90),(R (R Z5109 u84 84) u93 93),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1950,(R Z5720 u102 102),Z1950,Z1950⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u103 103),Z4319,(R (R u71 (R Z333 u67 67) 71) u103 103),(R (R u71 (R Z333 u67 67) 71) u103 103)⟩,⟨(R Z1128 u94 94),(R Z5225 u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2212,Z6273,Z2212,Z2212⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z518 u12 12),(R Z4535 u102 102),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1388 u95 95),Z5452,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2345 u125 125),Z6974,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3386⟩,⟨⟨Z696,(R Z4971 u93 93),Z696,Z696⟩,⟨Z1735,(R Z5584 u93 93),Z1735,Z1735⟩,⟨(R u121 Z2535 121),Z7384,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3637⟩⟩,⟨⟨⟨Z141,Z3914,Z141,Z141⟩,⟨(R (R Z966 u67 67) u84 84),(R Z5132 u84 84),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2053,Z5755,Z2053,Z2053⟩,(R u63 Z2833 63)⟩,⟨⟨(R u71 Z365 71),Z4360,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1171 71),(R Z5258 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2244,Z6776,Z2244,Z2244⟩,Z3116⟩,⟨⟨(R u76 Z580 76),Z4616,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u31 Z1461 31),Z5485,(R u31 Z1461 31),(R u31 Z1461 31)⟩,⟨(R u126 Z2384 126),Z7035,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3446⟩,⟨⟨(R u31 (R u7 Z725 7) 31),Z5014,(R u31 (R u7 Z725 7) 31),(R u31 (R u7 Z725 7) 31)⟩,⟨(R u99 Z1793 99),Z5610,(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨(R (R Z2608 u116 116) u122 122),Z7482,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3692⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4136 u84 84) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1044,(R Z5154 u84 84),Z1044,Z1044⟩,⟨(R u57 Z2095 57),Z5799,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R Z2902 u64 64)⟩,⟨⟨(R u65 Z422 65),(R Z4411 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1222,Z5292,Z1222,Z1222⟩,⟨(R u76 Z2272 76),Z6887,(R u76 Z2272 76),(R u76 Z2272 76)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u76 Z597 76),Z4699,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u31 Z1574 31),(R Z5513 u93 93),(R u31 Z1574 31),(R u31 Z1574 31)⟩,⟨(R (R Z2448 u103 103) u127 127),Z7173,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3503⟩,⟨⟨(R Z783 u12 12),Z5054,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u52 Z1835 52),Z5636,(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R u52 Z2670 52),(R Z7648 u28 28),(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3750,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z795 76),(R (R Z5062 u84 84) u102 102),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u99 Z1846 99),Z5645,(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u52 Z2675 52),Z7707,(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨Z268,(R Z4159 u84 84),Z268,Z268⟩,⟨(R u117 Z1056 117),(R Z5162 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u121 Z2117 121),Z5808,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z2920⟩,⟨⟨(R u65 Z431 65),Z4423,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1230 u84 84),Z5305,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R u76 Z2278 76),Z6893,(R u76 Z2278 76),(R u76 Z2278 76)⟩,(R u126 Z3306 126)⟩,⟨⟨Z621,Z4724,Z621,Z621⟩,⟨Z1651,(R Z5519 u93 93),Z1651,Z1651⟩,⟨Z2454,(R Z7252 u28 28),Z2454,Z2454⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),(R Z5096 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1914 117),Z5695,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2746 117),Z7833,(R u117 Z2746 117),(R u117 Z2746 117)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4211 u102 102),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1103,(R Z5190 u84 84),Z1103,Z1103⟩,⟨Z2173,Z5866,Z2173,Z2173⟩,(R u121 Z2961 121)⟩,⟨⟨(R u76 Z479 76),(R Z4471 u102 102),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z5434,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R Z2320 u61 61),Z6928,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3357⟩,⟨⟨Z675,Z4924,Z675,Z675⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5560 u93 93),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2491,Z7342,Z2491,Z2491⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3875,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z913 u84 84),(R (R Z5116 u84 84) u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5730 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u62 Z2789 62)⟩,⟨⟨(R u7 Z338 7),Z4332,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R Z5233 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2221,(R Z6409 u28 28),Z2221,Z2221⟩,(R u121 Z3046 121)⟩,⟨⟨(R u76 Z529 76),Z4559,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1393 u95 95),(R Z5462 u102 102),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u62 Z2354 62),(R Z6995 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3415⟩,⟨⟨(R Z704 u94 94),Z4983,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1746,Z5592,Z1746,Z1746⟩,⟨(R u121 Z2547 121),Z7396,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3666⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4071,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z973,(R (R Z5139 u84 84) u102 102),Z973,Z973⟩,⟨Z2074,Z5768,Z2074,Z2074⟩,Z2858⟩,⟨⟨(R u71 Z370 71),(R Z4375 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1187,(R Z5265 u102 102),Z1187,Z1187⟩,⟨Z2253,(R Z6808 u28 28),Z2253,Z2253⟩,(R (R Z3123 u116 116) u122 122)⟩,⟨⟨(R u76 Z586 76),Z4644,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u62 Z1515 62),Z5492,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2401,Z7063,Z2401,Z2401⟩,Z3456⟩,⟨⟨(R u71 Z746 71),Z5030,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u103 103),Z5617,(R (R u99 (R Z1814 u67 67) 99) u103 103),(R (R u99 (R Z1814 u67 67) 99) u103 103)⟩,⟨(R u52 Z2620 52),(R Z7512 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z801 76),(R Z5066 u84 84),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R u99 Z1853 99),(R Z5660 u102 102),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u52 Z2679 52),Z7729,(R u52 Z2679 52),(R u52 Z2679 52)⟩⟩,⟨⟨Z290,(R Z4171 u84 84),Z290,Z290⟩,⟨Z1077,(R Z5167 u84 84),Z1077,Z1077⟩,⟨(R u121 Z2125 121),Z5825,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R Z2927 u116 116)⟩,⟨⟨Z458,Z4437,Z458,Z458⟩,⟨(R Z1234 u84 84),(R (R Z5420 u93 93) u102 102),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u76 Z2283 76),Z6898,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3320⟩,⟨⟨Z638,(R Z4908 u84 84),Z638,Z638⟩,⟨(R (R Z1655 u94 94) u95 95),(R Z5529 u93 93),(R (R Z1655 u94 94) u95 95),(R (R Z1655 u94 94) u95 95)⟩,⟨Z2463,Z7287,Z2463,Z2463⟩,Z3533⟩⟩,⟨⟨⟨Z35,Z3830,Z35,Z35⟩,⟨(R u65 Z856 65),(R (R Z5102 u84 84) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,Z5705,Z1931,Z1931⟩,(R u117 Z2758 117)⟩,⟨⟨(R u7 Z317 7),Z4223,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1114,Z5214,Z1114,Z1114⟩,⟨(R Z2185 u122 122),Z6057,(R Z2185 u122 122),(R Z2185 u122 122)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u90 Z483 90),Z4485,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u31 Z1358 31),Z5438,(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2330,Z6942,Z2330,Z2330⟩,Z3375⟩,⟨⟨Z679,Z4953,Z679,Z679⟩,⟨Z1713,(R Z5567 u93 93),Z1713,Z1713⟩,⟨Z2500,Z7350,Z2500,Z2500⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z940,(R Z5120 u84 84),Z940,Z940⟩,⟨Z2038,(R Z5738 u102 102),Z2038,Z2038⟩,(R u126 (R u117 Z2803 117) 126)⟩,⟨⟨(R u7 Z342 7),Z4343,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u31 (R u7 Z1146 7) 31),Z5239,(R u31 (R u7 Z1146 7) 31),(R u31 (R u7 Z1146 7) 31)⟩,⟨(R u99 Z2230 99),Z6713,(R u99 Z2230 99),(R u99 Z2230 99)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z573 76),Z4579,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1426 76),Z5471,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 Z2362 62),Z7023,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3425⟩,⟨⟨(R u31 (R u7 Z713 7) 31),(R Z4991 u102 102),(R u31 (R u7 Z713 7) 31),(R u31 (R u7 Z713 7) 31)⟩,⟨Z1758,(R Z5599 u102 102),Z1758,Z1758⟩,⟨Z2560,Z7439,Z2560,Z2560⟩,Z3674⟩⟩,⟨⟨⟨Z194,Z4103,Z194,Z194⟩,⟨(R u52 Z980 52),(R (R Z5143 u84 84) u102 102),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨(R (R Z2078 u102 102) u103 103),Z5774,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,(R u52 Z2879 52)⟩,⟨⟨(R u1 Z392 1),(R Z4384 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1197,Z5279,Z1197,Z1197⟩,⟨(R Z2264 u12 12),Z6858,(R Z2264 u12 12),(R Z2264 u12 12)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩,⟨⟨(R u76 Z590 76),Z4668,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u63 (R u31 Z1557 31) 63),Z5500,(R u63 (R u31 Z1557 31) 63),(R u63 (R u31 Z1557 31) 63)⟩,⟨(R u63 Z2413 63),(R Z7097 u28 28),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3471⟩,⟨⟨Z761,Z5036,Z761,Z761⟩,⟨Z1818,Z5622,Z1818,Z1818⟩,⟨Z2657,(R Z7589 u28 28),Z2657,Z2657⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R Z5071 u84 84),Z811,Z811⟩,⟨Z1862,Z5666,Z1862,Z1862⟩,⟨(R u52 Z2683 52),(R Z7760 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4180 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1088,(R Z5173 u84 84),Z1088,Z1088⟩,⟨Z2136,Z5838,Z2136,Z2136⟩,(R u57 Z2937 57)⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z4443,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R Z5424 u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u76 Z2287 76),Z6912,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3324⟩,⟨⟨(R Z651 u93 93),(R Z4913 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1668 1),(R (R Z5536 u93 93) u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2478 u64 64),Z7303,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3859,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z885 u26 26),(R (R Z5106 u84 84) u93 93),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1946,(R Z5714 u102 102),Z1946,Z1946⟩,(R (R u117 Z2767 117) u125 125)⟩,⟨⟨(R u71 Z324 71),Z4247,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1124 u94 94),Z5220,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2189,Z6097,Z2189,Z2189⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R Z514 u12 12),Z4504,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1376,Z5447,Z1376,Z1376⟩,⟨Z2339,(R Z6961 u28 28),Z2339,Z2339⟩,Z3382⟩,⟨⟨Z687,Z4964,Z687,Z687⟩,⟨Z1729,(R Z5574 u93 93),Z1729,Z1729⟩,⟨Z2504,(R Z7359 u28 28),Z2504,Z2504⟩,Z3632⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3883,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,(R Z5125 u84 84),Z958,Z958⟩,⟨Z2047,(R Z5745 u102 102),Z2047,Z2047⟩,(R u126 Z2816 126)⟩,⟨⟨(R u71 Z362 71),Z4351,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),Z5245,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2238,Z6761,Z2238,Z2238⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u76 Z577 76),Z4603,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u90 Z1433 90),Z5481,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u62 Z2368 62),Z7028,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3441⟩,⟨⟨(R u7 Z720 7),(R Z5005 u102 102),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1762,(R Z5603 u102 102),Z1762,Z1762⟩,⟨Z2596,Z7463,Z2596,Z2596⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4123 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u52 Z989 52),(R Z5150 u84 84),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2083,Z5786,Z2083,Z2083⟩,Z2888⟩,⟨⟨(R u65 Z415 65),(R Z4399 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1207,Z5287,Z1207,Z1207⟩,⟨Z2269,Z6884,Z2269,Z2269⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨(R u76 Z594 76),Z4684,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u63 (R u31 Z1566 31) 63),(R (R Z5510 u93 93) u102 102),(R u63 (R u31 Z1566 31) 63),(R u63 (R u31 Z1566 31) 63)⟩,⟨Z2431,Z7158,Z2431,Z2431⟩,Z3498⟩,⟨⟨(R Z779 u12 12),Z5045,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u52 Z1832 52),Z5627,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u52 Z2667 52),(R Z7594 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R (R Z5091 u84 84) u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1876,Z5678,Z1876,Z1876⟩,⟨(R u52 Z2689 52),Z7808,(R u52 Z2689 52),(R u52 Z2689 52)⟩⟩,⟨⟨(R u7 Z305 7),Z4196,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1099,(R Z5180 u84 84),Z1099,Z1099⟩,⟨Z2159,Z5850,Z2159,Z2159⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨Z473,Z4459,Z473,Z473⟩,⟨(R u90 Z1322 90),(R Z5429 u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2310,Z6921,Z2310,Z2310⟩,Z3351⟩,⟨⟨Z657,(R Z4918 u84 84),Z657,Z657⟩,⟨(R u65 Z1694 65),(R Z5549 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2487,Z7335,Z2487,Z2487⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z907 90),(R (R Z5110 u84 84) u93 93),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R u7 Z1981 7),(R Z5725 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2772⟩,⟨⟨Z334,Z4320,Z334,Z334⟩,⟨Z1129,(R Z5227 u93 93),Z1129,Z1129⟩,⟨(R Z2215 u35 35),Z6281,(R Z2215 u35 35),(R Z2215 u35 35)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z519,(R Z4547 u102 102),Z519,Z519⟩,⟨(R Z1389 u95 95),(R Z5454 u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2346 u125 125),Z6976,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3388⟩,⟨⟨(R Z699 u94 94),(R Z4973 u93 93),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1736,(R Z5587 u102 102),Z1736,Z1736⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7388,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3641⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4051 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z5133 u84 84),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2054,Z5756,Z2054,Z2054⟩,(R u63 Z2834 63)⟩,⟨⟨(R u71 Z366 71),Z4363,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),(R Z5259 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2245,Z6793,Z2245,Z2245⟩,(R (R Z3118 u116 116) u122 122)⟩,⟨⟨(R u76 Z581 76),Z4627,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R Z1472 u61 61),Z5486,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u126 Z2386 126),Z7048,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3447⟩,⟨⟨(R u71 Z733 71),Z5015,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u99 Z1794 99),Z5611,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7483,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3694⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4139 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1046 u53 53),(R Z5155 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u57 Z2097 57),Z5800,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z2908⟩,⟨⟨(R u65 Z424 65),(R Z4412 u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1223,Z5298,Z1223,Z1223⟩,⟨Z2274,Z6888,Z2274,Z2274⟩,(R u126 Z3302 126)⟩,⟨⟨(R u76 Z598 76),Z4700,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1606,(R Z5514 u93 93),Z1606,Z1606⟩,⟨(R Z2449 u103 103),Z7183,(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3505⟩,⟨⟨(R u76 Z785 76),(R Z5058 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1836,Z5638,Z1836,Z1836⟩,⟨(R u52 Z2671 52),Z7663,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3752,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u76 Z796 76),(R Z5063 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u99 Z1848 99),Z5650,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u52 Z2676 52),Z7723,(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨Z269,(R Z4163 u84 84),Z269,Z269⟩,⟨(R u117 Z1062 117),(R Z5163 u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2119 121),Z5814,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z2924⟩,⟨⟨Z436,(R Z4427 u102 102),Z436,Z436⟩,⟨(R Z1231 u84 84),Z5310,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2280,Z6895,Z2280,Z2280⟩,Z3317⟩,⟨⟨Z625,(R Z4904 u84 84),Z625,Z625⟩,⟨Z1652,(R Z5523 u93 93),Z1652,Z1652⟩,⟨Z2458,(R Z7256 u28 28),Z2458,Z2458⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z851 65),(R Z5097 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1919 u102 102) u103 103),Z5696,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u117 Z2748 117),Z7845,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4212 u102 102),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1105,(R Z5208 u93 93),Z1105,Z1105⟩,⟨Z2177,Z6017,Z2177,Z2177⟩,(R u121 Z2962 121)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4473,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5435,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2321 u61 61),Z6929,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3359⟩,⟨⟨Z676,Z4929,Z676,Z676⟩,⟨(R u65 Z1703 65),(R Z5561 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2495,(R Z7343 u28 28),Z2495,Z2495⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3876,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z922,(R Z5117 u84 84),Z922,Z922⟩,⟨(R u7 Z1997 7),(R Z5732 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 Z2790 62)⟩,⟨⟨(R u7 Z339 7),Z4336,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R Z5236 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u99 Z2223 99),Z6521,(R u99 Z2223 99),(R u99 Z2223 99)⟩,(R u121 Z3047 121)⟩,⟨⟨Z535,Z4563,Z535,Z535⟩,⟨(R u90 Z1421 90),Z5464,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u62 Z2356 62),(R Z6996 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3417⟩,⟨⟨Z705,Z4985,Z705,Z705⟩,⟨Z1752,Z5595,Z1752,Z1752⟩,⟨(R u121 Z2548 121),(R Z7413 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3670⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4080 u102 102),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u52 Z974 52),(R (R Z5140 u84 84) u102 102),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z2075,Z5769,Z2075,Z2075⟩,(R u117 Z2864 117)⟩,⟨⟨Z386,(R Z4376 u93 93),Z386,Z386⟩,⟨Z1191,(R Z5266 u102 102),Z1191,Z1191⟩,⟨Z2254,(R Z6829 u28 28),Z2254,Z2254⟩,(R u62 Z3191 62)⟩,⟨⟨(R u76 Z587 76),Z4655,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 Z1516 62),Z5494,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2402,Z7064,Z2402,Z2402⟩,Z3458⟩,⟨⟨(R u71 Z749 71),Z5031,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5618,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u99 Z2651 99),Z7553,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3757,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z802 76),(R Z5067 u84 84),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1855,(R Z5661 u102 102),Z1855,Z1855⟩,⟨(R u52 Z2680 52),(R Z7743 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨Z294,(R Z4172 u84 84),Z294,Z294⟩,⟨Z1079,(R Z5169 u84 84),Z1079,Z1079⟩,⟨(R u121 Z2126 121),Z5826,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z2928⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z4439,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨(R u57 Z1248 57),(R Z5421 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2284 76),Z6900,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3321⟩,⟨⟨(R Z646 u93 93),(R Z4909 u84 84),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R Z1658 u94 94),(R Z5530 u93 93),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2472,Z7289,Z2472,Z2472⟩,Z3534⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3840,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z859,(R (R Z5103 u84 84) u93 93),Z859,Z859⟩,⟨Z1937,(R Z5708 u102 102),Z1937,Z1937⟩,(R u117 Z2761 117)⟩,⟨⟨(R u71 Z318 71),Z4227,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1115,Z5215,Z1115,Z1115⟩,⟨(R Z2186 u122 122),(R Z6061 u28 28),(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u90 Z485 90),Z4487,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1369,Z5440,Z1369,Z1369⟩,⟨Z2332,Z6945,Z2332,Z2332⟩,Z3376⟩,⟨⟨Z680,Z4958,Z680,Z680⟩,⟨Z1723,(R Z5569 u93 93),Z1723,Z1723⟩,⟨Z2501,(R Z7356 u28 28),Z2501,Z2501⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z942,(R Z5121 u84 84),Z942,Z942⟩,⟨Z2041,(R Z5740 u102 102),Z2041,Z2041⟩,(R u126 (R u117 Z2807 117) 126)⟩,⟨⟨(R u7 Z343 7),Z4344,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),Z5240,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u99 Z2232 99),Z6718,(R u99 Z2232 99),(R u99 Z2232 99)⟩,(R u121 Z3060 121)⟩,⟨⟨(R u76 Z574 76),Z4583,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1427,Z5474,Z1427,Z1427⟩,⟨(R u62 Z2364 62),Z7024,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3427⟩,⟨⟨(R u7 Z714 7),Z4997,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1759 u102 102),(R Z5600 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u52 Z2572 52),Z7440,(R u52 Z2572 52),(R u52 Z2572 52)⟩,Z3675⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4111,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z982,(R (R Z5145 u84 84) u102 102),Z982,Z982⟩,⟨(R (R Z2079 u102 102) u103 103),Z5776,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,Z2881⟩,⟨⟨(R u1 Z398 1),(R Z4387 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1200,Z5280,Z1200,Z1200⟩,⟨(R Z2266 u12 12),Z6859,(R Z2266 u12 12),(R Z2266 u12 12)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u76 Z591 76),Z4675,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u31 Z1558 31),Z5501,(R u31 Z1558 31),(R u31 Z1558 31)⟩,⟨(R u63 Z2420 63),Z7123,(R u63 Z2420 63),(R u63 Z2420 63)⟩,Z3472⟩,⟨⟨Z762,Z5040,Z762,Z762⟩,⟨Z1829,Z5623,Z1829,Z1829⟩,⟨(R u99 Z2658 99),(R Z7591 u28 28),(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3763,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z814 1),(R (R Z5088 u84 84) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1870 u116 116),Z5670,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 Z2684 52),(R Z7762 u28 28),(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4183 u84 84),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1090,(R Z5175 u84 84),Z1090,Z1090⟩,⟨Z2145,Z5840,Z2145,Z2145⟩,(R u57 Z2940 57)⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4447,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R u121 Z1276 121),(R Z5425 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2288 76),Z6917,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3326⟩,⟨⟨Z652,(R Z4914 u84 84),Z652,Z652⟩,⟨(R u1 Z1669 1),(R (R Z5540 u93 93) u102 102),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2480 u64 64),(R Z7322 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3548⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3860,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z895 90),(R (R Z5107 u84 84) u93 93),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1948,(R Z5715 u102 102),Z1948,Z1948⟩,(R (R u117 Z2769 117) u125 125)⟩,⟨⟨(R u71 Z325 71),(R Z4315 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1126 u94 94),(R Z5222 u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2196,Z6149,Z2196,Z2196⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z515 u12 12),Z4508,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1377,Z5448,Z1377,Z1377⟩,⟨(R Z2342 u125 125),Z6965,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3384⟩,⟨⟨Z689,(R Z4966 u93 93),Z689,Z689⟩,⟨Z1732,(R Z5575 u93 93),Z1732,Z1732⟩,⟨Z2505,Z7371,Z2505,Z2505⟩,Z3633⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3884,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z961,(R (R Z5127 u84 84) u102 102),Z961,Z961⟩,⟨Z2048,(R Z5750 u102 102),Z2048,Z2048⟩,Z2825⟩,⟨⟨(R u71 Z363 71),Z4352,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R Z5247 u102 102),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2242,Z6767,Z2242,Z2242⟩,Z3103⟩,⟨⟨(R u76 Z578 76),Z4611,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),Z5482,(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨(R u126 Z2377 126),Z7030,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3443⟩,⟨⟨(R u31 (R u7 Z722 7) 31),(R Z5006 u102 102),(R u31 (R u7 Z722 7) 31),(R u31 (R u7 Z722 7) 31)⟩,⟨(R Z1763 u102 102),(R Z5606 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2605,Z7475,Z2605,Z2605⟩,Z3690⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4131 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1023,(R Z5151 u84 84),Z1023,Z1023⟩,⟨(R u57 Z2086 57),Z5796,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u52 Z2890 52)⟩,⟨⟨(R u65 Z418 65),(R Z4400 u93 93),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1210,Z5289,Z1210,Z1210⟩,⟨Z2270,Z6885,Z2270,Z2270⟩,(R u63 (R u31 Z3231 31) 63)⟩,⟨⟨(R u76 Z595 76),Z4687,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u63 (R u31 Z1569 31) 63),(R Z5511 u93 93),(R u63 (R u31 Z1569 31) 63),(R u63 (R u31 Z1569 31) 63)⟩,⟨Z2434,Z7163,Z2434,Z2434⟩,Z3500⟩,⟨⟨(R Z780 u12 12),Z5048,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1833,Z5629,Z1833,Z1833⟩,⟨(R u52 Z2668 52),(R Z7596 u28 28),(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3800,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),(R Z5093 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z5680,Z1893,Z1893⟩,⟨(R u52 Z2690 52),Z7809,(R u52 Z2690 52),(R u52 Z2690 52)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4199 u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1100,(R Z5181 u84 84),Z1100,Z1100⟩,⟨Z2161,Z5854,Z2161,Z2161⟩,(R u121 Z2955 121)⟩,⟨⟨(R u90 Z476 90),Z4460,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5431,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R Z2316 u61 61),(R Z6922 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3352⟩,⟨⟨Z663,(R Z4919 u84 84),Z663,Z663⟩,⟨(R u65 Z1695 65),(R Z5552 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2488,Z7338,Z2488,Z2488⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z908 90),(R (R Z5112 u84 84) u93 93),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u7 Z1986 7),(R Z5726 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u62 Z2783 62)⟩,⟨⟨(R u7 Z335 7),Z4324,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),(R Z5228 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u99 Z2217 99),Z6305,(R u99 Z2217 99),(R u99 Z2217 99)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u76 Z522 76),(R Z4548 u102 102),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1390 u95 95),(R Z5457 u102 102),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2347 u125 125),Z6978,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3390⟩,⟨⟨(R Z701 u94 94),(R Z4977 u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1738,Z5588,Z1738,Z1738⟩,⟨(R u121 Z2541 121),Z7389,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3661⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4064,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z968 u67 67) u84 84),(R Z5135 u84 84),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨Z2055,Z5758,Z2055,Z2055⟩,(R Z2848 u53 53)⟩,⟨⟨(R u71 Z367 71),Z4364,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1177 u95 95),(R Z5261 u102 102),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2247,Z6795,Z2247,Z2247⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u76 Z582 76),Z4631,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u62 Z1504 62),Z5488,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2390 126),Z7056,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3451⟩,⟨⟨(R u71 Z736 71),Z5019,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u99 Z1799 99),Z5612,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R Z2611 u122 122),Z7485,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3696⟩⟩,⟨⟨⟨Z247,(R (R Z4147 u84 84) u102 102),Z247,Z247⟩,⟨(R Z1047 u53 53),(R Z5158 u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u57 Z2099 57),Z5802,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z2912⟩,⟨⟨(R u65 Z427 65),(R Z4415 u93 93),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1224,Z5300,Z1224,Z1224⟩,⟨(R u76 Z2275 76),Z6889,(R u76 Z2275 76),(R u76 Z2275 76)⟩,(R u126 Z3303 126)⟩,⟨⟨Z599,Z4703,Z599,Z599⟩,⟨(R u31 Z1614 31),(R Z5515 u93 93),(R u31 Z1614 31),(R u31 Z1614 31)⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z7192 u28 28),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z3506⟩,⟨⟨(R u76 Z790 76),(R (R Z5059 u84 84) u93 93),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u52 Z1837 52),Z5640,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2672 52),Z7678,(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31549 ok31549)
