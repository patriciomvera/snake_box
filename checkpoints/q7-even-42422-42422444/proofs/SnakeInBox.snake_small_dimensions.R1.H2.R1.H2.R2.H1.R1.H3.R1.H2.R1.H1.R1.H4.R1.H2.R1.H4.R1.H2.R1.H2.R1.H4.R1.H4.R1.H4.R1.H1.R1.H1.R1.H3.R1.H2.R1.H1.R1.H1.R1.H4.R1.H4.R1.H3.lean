import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s33054 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13690437643) (lf 90117) (lf 90117)) (node (lf 12148056197) (lf 1008906383632629814) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874249) (lf 112163071967296) (lf 57729796874249) (lf 57729796874249)) (node (lf 16712016103) (lf 720652912099065868) (lf 16712016103) (lf 16712016103))) (node (node (lf 774698310208405636) (lf 864793387331960843) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228243495) (lf 7822239241346715402292) (lf 4228243495) (lf 4228243495)) (node (lf 123709085573325) (lf 117661435412566) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986667575) (lf 738672808166719510) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801122309) (lf 125358956036107) (lf 46732801122309) (lf 46732801122309)) (node (lf 9076653868811560468630) (lf 1117018063994028084) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865737) (lf 1103463281693196296) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211543) (lf 8560145030894435418160) (lf 3211543) (lf 3211543))) (node (node (lf 2214846487) (lf 1008911876090232860) (lf 2214846487) (lf 2214846487)) (node (lf 12953559201) (lf 9150620988537844842550) (lf 12953559201) (lf 12953559201)) (node (lf 53332287299617) (lf 5682272789415183171592) (lf 53332287299617) (lf 53332287299617)) (lf 3457353))) (node (node (node (lf 873787397950750852) (lf 98967589650443) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 15503515811) (lf 963875884916981824) (lf 15503515811) (lf 15503515811)) (node (lf 1486230763019452426) (lf 1026943873228472384) (lf 1486230763019452426) (lf 1486230763019452426)) (node (lf 1957999) (lf 7674521155976508391444) (lf 1957999) (lf 1957999))) (node (node (lf 1695883) (lf 954868683447631936) (lf 1695883) (lf 1695883)) (node (lf 1369129474381430800) (lf 9150422829054728552500) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14430150867) (lf 9150548947436481200212) (lf 14430150867) (lf 14430150867)) (node (lf 17249018089) (lf 7453205266386399789082) (lf 17249018089) (lf 17249018089))) (node (node (lf 118209782210711) (lf 1117019159478976523) (lf 118209782210711) (lf 118209782210711)) (node (lf 1414162721943142426) (lf 7379562420672666271798) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610379350171) (lf 1103472078591655956) (lf 122610379350171) (lf 122610379350171)) (node (lf 3490077) (lf 1071961172301512766) (lf 3490077) (lf 3490077))) (node (node (lf 12819095703) (lf 136353133035548) (lf 12819095703) (lf 12819095703)) (node (lf 1613893) (lf 8265042167208377647162) (lf 1613893) (lf 1613893)) (node (lf 1153045214430625952) (lf 720650713075810312) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3424599))) (node (node (node (lf 11074117765) (lf 123156846174304) (lf 11074117765) (lf 11074117765)) (node (lf 15637815433) (lf 15302492332) (lf 15637815433) (lf 15637815433)) (node (lf 121510062301381) (lf 8043735289215570313288) (lf 121510062301381) (lf 121510062301381)) (node (lf 7047094321) (lf 7453250299084138692628) (lf 7047094321) (lf 7047094321))) (node (node (lf 10805715085) (lf 1117002668079775816) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 8486403092794760036404) (lf 12550856883) (lf 12550856883)) (node (lf 121510330785989) (lf 9150566962934502342742) (lf 121510330785989) (lf 121510330785989)) (node (lf 17249018049) (lf 7674638256163890004000) (lf 17249018049) (lf 17249018049))) (node (node (lf 1261056276323024916) (lf 981883680853491740) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 35738356244535) (lf 9150485880549023481910) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034775) (lf 1103489671851704356) (lf 53332690034775) (lf 53332690034775)) (lf 3211569)) (node (node (lf 105563922088080) (lf 1117012562409111580) (lf 105563922088080) (lf 105563922088080)) (node (lf 117111747289221) (lf 9150539925943575281722) (lf 117111747289221) (lf 117111747289221)) (node (lf 1099005867797004484) (lf 8560145008904202862600) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3359079))) (node (node (node (lf 106507) (lf 1035926877187244043) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 125358956707930) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 1035953272043389000) (lf 14027448523) (lf 14027448523)) (node (lf 1728691) (lf 8560226080294565445652) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 125358553333771) (lf 12013707411) (lf 12013707411)) (node (lf 12685058197) (lf 954862085505450036) (lf 12685058197) (lf 12685058197)) (node (lf 14967038103) (lf 1117018066544164954) (lf 14967038103) (lf 14967038103)) (node (lf 3227913) (lf 8781695102167609573408) (lf 3227913) (lf 3227913))) (node (node (lf 837756402512576650) (lf 100064014286876) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 7084410014100092207262) (lf 954863185017077814) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123710025195727) (lf 134704133767248) (lf 123710025195727) (lf 123710025195727)) (lf 3522875)) (node (node (lf 12013854883) (lf 112162267037748) (lf 12013854883) (lf 12013854883)) (node (lf 15503909059) (lf 9150620990736868098106) (lf 15503909059) (lf 15503909059)) (node (lf 15504007335) (lf 6272559594774731063308) (lf 15504007335) (lf 15504007335)) (lf 3506553)))) (node (node (node (node (lf 286739) (lf 119852807454727) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 864793394579767354) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399365) (lf 1026937276158607424) (lf 14027399365) (lf 14027399365)) (node (lf 15638241481) (lf 747674509863337996) (lf 15638241481) (lf 15638241481))) (node (node (lf 918828891447050372) (lf 963872580610506763) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879702695) (lf 1026920782678638644) (lf 11879702695) (lf 11879702695)) (node (lf 123709085556881) (lf 119860458668122) (lf 123709085556881) (lf 123709085556881)) (node (lf 16577781975) (lf 8560081966206000955414) (lf 16577781975) (lf 16577781975))) (node (node (lf 116558232961156) (lf 119855223881739) (lf 116558232961156) (lf 116558232961156)) (node (lf 1581239) (lf 1116991672091082804) (lf 1581239) (lf 1581239)) (node (lf 6510288969) (lf 1103489669972656136) (lf 6510288969) (lf 6510288969)) (node (lf 3326231) (lf 936845485422542896) (lf 3326231) (lf 3326231))) (node (node (lf 4228112411) (lf 112163608395804) (lf 4228112411) (lf 4228112411)) (node (lf 9445602264933595480224) (lf 918839889582620730) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1585320401054597152) (lf 7010438362724686807048) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3342667))) (node (node (node (lf 2483101701) (lf 102266124582923) (lf 2483101701) (lf 2483101701)) (node (lf 127005875298467) (lf 1116998272247857216) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893214411) (lf 1035953271506518080) (lf 13893214411) (lf 13893214411)) (node (lf 16040911055) (lf 7010456383720266088468) (lf 16040911055) (lf 16040911055))) (node (node (lf 927837191354318986) (lf 1008911876090232839) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 106114751766673) (lf 7822284277342989189172) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698602707) (lf 9150566961834990714964) (lf 14698602707) (lf 14698602707)) (node (lf 2105533) (lf 855768597501820954) (lf 2105533) (lf 2105533))) (node (node (lf 117659959279767) (lf 98967589650460) (lf 117659959279767) (lf 117659959279767)) (node (lf 855787295844221098) (lf 8043645207327418089526) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 999920078253867210) (lf 134700107235348) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3178789) (lf 8560226106682844512324) (lf 3178789) (lf 3178789))) (node (node (lf 1318945) (lf 1008922871206674460) (lf 1318945) (lf 1318945)) (node (lf 117111478853827) (lf 900822188511789114) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504023779) (lf 7231862342004387381256) (lf 15504023779) (lf 15504023779)) (lf 3440987))) (node (node (node (lf 13221798021) (lf 136350985707640) (lf 13221798021) (lf 13221798021)) (node (lf 10994520702000933650442) (lf 981901278542774356) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 990906280989769924) (lf 954873080621727816) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 811059) (lf 792714904183635988) (lf 811059) (lf 811059))) (node (node (lf 11879456905) (lf 117661435084811) (lf 11879456905) (lf 11879456905)) (node (lf 12550824083) (lf 981896881033134132) (lf 12550824083) (lf 12550824083)) (node (lf 1098999269653364884) (lf 1008923972731666518) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3187075) (lf 7674701306558673305632) (lf 3187075) (lf 3187075))) (node (node (lf 32437673631771) (lf 1116991671687872540) (lf 32437673631771) (lf 32437673631771)) (node (lf 69823350956079) (lf 981896881167351862) (lf 69823350956079) (lf 69823350956079)) (node (lf 69825498701911) (lf 134701315194918) (lf 69825498701911) (lf 69825498701911)) (lf 3391797)) (node (node (lf 1008911880453079184) (lf 1117015860944044060) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7822338331541218279556) (lf 9150548933142830039098) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1892455) (lf 8191237149027105013768) (lf 1892455) (lf 1892455)) (lf 3309935))) (node (node (node (lf 1155211) (lf 98965375664180) (lf 1155211) (lf 1155211)) (node (lf 846773498580123812) (lf 1117015864433901664) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1695947) (lf 1035937873914544200) (lf 1695947) (lf 1695947)) (node (lf 2007253) (lf 1071938082557329428) (lf 2007253) (lf 2007253))) (node (node (lf 14161207443) (lf 1117009265149542484) (lf 14161207443) (lf 14161207443)) (node (lf 34638307581975) (lf 9150548929844295155764) (lf 34638307581975) (lf 34638307581975)) (node (lf 48934106603593) (lf 1117012562812010586) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195149) (lf 936838888352776228) (lf 3195149) (lf 3195149))) (node (node (lf 8043618172539877081226) (lf 954865381221548060) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 864796144030826654) (lf 9150548930943806783542) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 122610245099727) (lf 1103509466953613406) (lf 122610245099727) (lf 122610245099727)) (lf 3350935)) (node (node (lf 8338730055520019054755) (lf 1008905284121002036) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126458200129730) (lf 7822320312737077985344) (lf 126458200129730) (lf 126458200129730)) (node (lf 16577781927) (lf 7453151215494289850380) (lf 16577781927) (lf 16577781927)) (lf 3416479)))) (node (node (node (node (lf 1335429) (lf 123151744991243) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 981886984891613242) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399305) (lf 8043744292016778559552) (lf 14027399305) (lf 14027399305)) (node (lf 16040878251) (lf 855760900920426508) (lf 16040878251) (lf 16040878251))) (node (node (lf 647215) (lf 1116994970222804999) (lf 647215) (lf 647215)) (node (lf 12819226795) (lf 7084387492795500675124) (lf 12819226795) (lf 12819226795)) (node (lf 1008921229322190992) (lf 126459139686502) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2039929) (lf 882787996242837526) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 1117015862219309152) (lf 1237015) (lf 1237015)) (node (lf 2039989) (lf 7822257256844736544822) (lf 2039989) (lf 2039989)) (node (lf 52232909905995) (lf 1103512759717183496) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522841) (lf 8781695110963702595632) (lf 3522841) (lf 3522841))) (node (node (lf 6375858207) (lf 1035937872303685660) (lf 6375858207) (lf 6375858207)) (node (lf 1614019) (lf 8265006138411358617658) (lf 1614019) (lf 1614019)) (node (lf 141302345490593) (lf 8781325793804024987656) (lf 141302345490593) (lf 141302345490593)) (lf 3342673))) (node (node (node (lf 2483200005) (lf 13691617291) (lf 2483200005) (lf 2483200005)) (node (lf 1450151) (lf 963880282963492936) (lf 1450151) (lf 1450151)) (node (lf 14698537163) (lf 1035933475868033088) (lf 14698537163) (lf 14698537163)) (node (lf 909393) (lf 7674566191972782178324) (lf 909393) (lf 909393))) (node (node (lf 3288473613) (lf 1035933474257109003) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 8486367063997741006900) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 9150593983432754987092) (lf 14698569875) (lf 14698569875)) (node (lf 140753864720572) (lf 999883785980543002) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 5972877333) (lf 136350985551900) (lf 5972877333) (lf 5972877333)) (node (lf 855786745484361882) (lf 9150449851752004452406) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 999919527894007962) (lf 1103473178237517846) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211559) (lf 999910174259609674) (lf 3211559) (lf 3211559))) (node (node (lf 4362346525) (lf 116556688949276) (lf 4362346525) (lf 4362346525)) (node (lf 125908377182403) (lf 1008918479200059450) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892579) (lf 747672310840082440) (lf 1892579) (lf 1892579)) (lf 3318163))) (node (node (node (lf 319495) (lf 837768496066019380) (lf 319495) (lf 319495)) (node (lf 11611234467) (lf 1117009267364134996) (lf 11611234467) (lf 11611234467)) (node (lf 990906280989720716) (lf 963880279876485192) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2007267) (lf 8191210134026410508308) (lf 2007267) (lf 2007267))) (node (node (lf 14027202705) (lf 15302492299) (lf 14027202705) (lf 14027202705)) (node (lf 169328347856932) (lf 1117004869854494772) (lf 169328347856932) (lf 169328347856932)) (node (lf 1761367) (lf 9150621006130030886998) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 882793493800976416) (lf 3293443) (lf 3293443))) (node (node (lf 50031738740763) (lf 900819985864507420) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823216672815) (lf 1117004869988712502) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364451415) (lf 1103509463866605616) (lf 69825364451415) (lf 69825364451415)) (lf 3359031)) (node (node (lf 6644080675) (lf 15301853212) (lf 6644080675) (lf 6644080675)) (node (lf 8412670172896167501956) (lf 9150566947541339553850) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407277777123) (lf 8560226073697495678984) (lf 131407277777123) (lf 131407277777123)) (lf 3424627))) (node (node (node (lf 1155085) (lf 112162400288779) (lf 1155085) (lf 1155085)) (node (lf 846773498580074636) (lf 15302230142) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1958095) (lf 1008922878454530132) (lf 1958095) (lf 1958095)) (node (lf 8121147495) (lf 693636811892932630) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 125358687567883) (lf 1220629) (lf 1220629)) (node (lf 11437512780695877238806) (lf 8486484157588052852788) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769431) (lf 9150621011627589025888) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326221) (lf 882796792335859750) (lf 3326221) (lf 3326221))) (node (node (lf 18143888187405) (lf 1035930175722176540) (lf 18143888187405) (lf 18143888187405)) (node (lf 175926223028272) (lf 9150566945342316298294) (lf 175926223028272) (lf 175926223028272)) (node (lf 1008928926708973726) (lf 630578720528236552) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3506497)) (node (node (lf 11611185315) (lf 98967590256692) (lf 11611185315) (lf 11611185315)) (node (lf 48933703852101) (lf 8486403099391829803072) (lf 48933703852101) (lf 48933703852101)) (node (lf 7047274569) (lf 8559955859918876213260) (lf 7047274569) (lf 7047274569)) (lf 3441023)))) (node (node (node (node (lf 1597579) (lf 136347495137291) (lf 1597579) (lf 1597579)) (node (lf 10847144912193109417990) (lf 102266125140026) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 128107132035209) (lf 8265123235300205346880) (lf 128107132035209) (lf 128107132035209)) (node (lf 15973761194) (lf 936825694213242892) (lf 15973761194) (lf 15973761194))) (node (node (lf 1433745) (lf 102263910547514) (lf 1433745) (lf 1433745)) (node (lf 16040583343) (lf 8043618184630142189620) (lf 16040583343) (lf 16040583343)) (node (lf 5839167571) (lf 126457528434790) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161176) (lf 8781650060673777647638) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5838921751) (lf 126459139154022) (lf 5838921751) (lf 5838921751)) (node (lf 34638576050203) (lf 1026922981836144694) (lf 34638576050203) (lf 34638576050203)) (node (lf 1558297154224275482) (lf 134699570364428) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293467) (lf 8191291221909447508030) (lf 3293467) (lf 3293467))) (node (node (lf 14966595743) (lf 119860458373148) (lf 14966595743) (lf 14966595743)) (node (lf 1663171) (lf 864793391492759610) (lf 1663171) (lf 1663171)) (node (lf 1013431976714698912) (lf 6125039683181291503624) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3490133))) (node (node (node (lf 10000343173) (lf 117659287601163) (lf 10000343173) (lf 10000343173)) (node (lf 1351817) (lf 1117002670294368328) (lf 1351817) (lf 1351817)) (node (lf 121510062301387) (lf 1035940077903855688) (lf 121510062301387) (lf 121510062301387)) (node (lf 7449747505) (lf 738671708655091732) (lf 7449747505) (lf 7449747505))) (node (node (lf 5435957257) (lf 105561572507659) (lf 5435957257) (lf 5435957257)) (node (lf 3691405347) (lf 7822320306140008218676) (lf 3691405347) (lf 3691405347)) (node (lf 1531272257522516036) (lf 125358553677908) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1720444884563640382) (lf 747685504979615776) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214764553) (lf 900818886352863260) (lf 2214764553) (lf 2214764553)) (node (lf 12953559221) (lf 8043681236124437119030) (lf 12953559221) (lf 12953559221)) (node (lf 15101305045) (lf 1103509462121775126) (lf 15101305045) (lf 15101305045)) (node (lf 3162411) (lf 1071971067906162768) (lf 3162411) (lf 3162411))) (node (node (lf 4362346513) (lf 1117010363385823260) (lf 4362346513) (lf 4362346513)) (node (lf 125908377215173) (lf 7896161328929044070458) (lf 125908377215173) (lf 125908377215173)) (node (lf 1859747) (lf 792708307113869320) (lf 1859747) (lf 1859747)) (lf 3440993))) (node (node (node (lf 13490004101) (lf 954862082686615563) (lf 13490004101) (lf 13490004101)) (node (lf 6862972516324592599178) (lf 1035945573582946390) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 7449747535) (lf 981894678385999944) (lf 7449747535) (lf 7449747535)) (node (lf 2023635) (lf 7674755343157132083220) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 136353133191288) (lf 1812111379) (lf 1812111379)) (node (lf 12685058227) (lf 8265096207105371308084) (lf 12685058227) (lf 12685058227)) (node (lf 12618104419557713788950) (lf 8486511200076538052698) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3547567) (lf 8781587015776552484896) (lf 3547567) (lf 3547567))) (node (node (lf 102815008776339) (lf 981884780365135900) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115691405487) (lf 8265096208204882935862) (lf 106115691405487) (lf 106115691405487)) (node (lf 105785658228184424664186910) (lf 134703328460868) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (lf 3359035)) (node (node (lf 11476967587) (lf 819754099771097140) (lf 11476967587) (lf 11476967587)) (node (lf 14430101705) (lf 1008908579568877626) (lf 14430101705) (lf 14430101705)) (node (lf 16577798375) (lf 5682263784414951669772) (lf 16577798375) (lf 16577798375)) (lf 3408249))) (node (node (node (lf 95117487743109) (lf 125356539822091) (lf 95117487743109) (lf 95117487743109)) (node (lf 4228259887) (lf 6863008549512073887796) (lf 4228259887) (lf 4228259887)) (node (lf 6510223433) (lf 116561923784788) (lf 6510223433) (lf 6510223433)) (node (lf 8523800663) (lf 7674566193072293806102) (lf 8523800663) (lf 8523800663))) (node (node (lf 3556941829) (lf 117656200593419) (lf 3556941829) (lf 3556941829)) (node (lf 12819292327) (lf 8486511179185817124916) (lf 12819292327) (lf 12819292327)) (node (lf 8120901719) (lf 126459139047526) (lf 8120901719) (lf 8120901719)) (node (lf 3260687) (lf 882798991359115306) (lf 3260687) (lf 3260687))) (node (node (lf 1279038238836817932) (lf 112163071459356) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926222913568) (lf 1008906380545622070) (lf 175926222913568) (lf 175926222913568)) (node (lf 1843297) (lf 7010429355525432049672) (lf 1843297) (lf 1843297)) (lf 3195205)) (node (node (lf 125905692565667) (lf 112162401255478) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166948361) (lf 1008918479602712640) (lf 48933166948361) (lf 48933166948361)) (node (lf 136904835916005) (lf 7010456379322219577356) (lf 136904835916005) (lf 136904835916005)) (lf 11543863324))))) (node (node (node (node (node (lf 286725) (lf 116553869918215) (lf 286725) (lf 286725)) (node (lf 15369412773) (lf 125356540788790) (lf 15369412773) (lf 15369412773)) (node (lf 57730333745161) (lf 7896161332227578953792) (lf 57730333745161) (lf 57730333745161)) (node (lf 15638257865) (lf 8191075021639542636556) (lf 15638257865) (lf 15638257865))) (node (node (lf 918813498284261508) (lf 864793392365174842) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449468967) (lf 7896026217641687826484) (lf 7449468967) (lf 7449468967)) (node (lf 123709085573321) (lf 125358956970074) (lf 123709085573321) (lf 123709085573321)) (node (lf 16712130791) (lf 747680007421476886) (lf 16712130791) (lf 16712130791))) (node (node (lf 117110136283283) (lf 1035947767908483083) (lf 117110136283283) (lf 117110136283283)) (node (lf 12953510069) (lf 125356406194228) (lf 12953510069) (lf 12953510069)) (node (lf 5973385289) (lf 1103472077786349576) (lf 5973385289) (lf 5973385289)) (node (lf 3227927) (lf 7674728336952530599984) (lf 3227927) (lf 3227927))) (node (node (lf 4228128799) (lf 125357210992668) (lf 4228128799) (lf 4228128799)) (node (lf 106115557105825) (lf 1035927978309894198) (lf 106115557105825) (lf 106115557105825)) (node (lf 1585320401457315920) (lf 5903633718300100444168) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3539273))) (node (node (node (lf 1089541) (lf 98967590363188) (lf 1089541) (lf 1089541)) (node (lf 12282355879) (lf 981890283426496576) (lf 12282355879) (lf 12282355879)) (node (lf 1486237360290619402) (lf 8486511185782886891584) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 8523735143) (lf 675621313871790100) (lf 8523735143) (lf 8523735143))) (node (node (lf 1433759) (lf 963875879145439243) (lf 1433759) (lf 1433759)) (node (lf 11879702701) (lf 837768495193604148) (lf 11879702701) (lf 11879702701)) (node (lf 14698586323) (lf 963886876946251860) (lf 14698586323) (lf 14698586323)) (node (lf 1153058410315284712) (lf 720660608680460314) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 100066162565266) (lf 1117019160754192486) (lf 100066162565266) (lf 100066162565266)) (node (lf 11584834533905444192282) (lf 918839889314185270) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 122610245066907) (lf 1103473178103300116) (lf 122610245066907) (lf 122610245066907)) (node (lf 3522845) (lf 909834882774548548) (lf 3522845) (lf 3522845))) (node (node (lf 14966579351) (lf 13691240476) (lf 14966579351) (lf 14966579351)) (node (lf 11953868501719538221060) (lf 1026930678686089274) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1859683) (lf 8191075019440519381000) (lf 1859683) (lf 1859683)) (lf 3490135))) (node (node (node (lf 13221601413) (lf 15302230027) (lf 13221601413) (lf 13221601413)) (node (lf 1908873) (lf 136353133461624) (lf 1908873) (lf 1908873)) (node (lf 114912724033677) (lf 8265096218100487585864) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 765693306419363860) (lf 974947) (lf 974947))) (node (node (lf 11879456909) (lf 109959619084299) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 9150485879449511854132) (lf 12282388643) (lf 12282388643)) (node (lf 117112149942421) (lf 981902374967394390) (lf 117112149942421) (lf 117112149942421)) (node (lf 17248821441) (lf 792721501253402656) (lf 17248821441) (lf 17248821441))) (node (node (lf 1261056276323024904) (lf 1008905279020367900) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 35738356244511) (lf 900819989488533558) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690034767) (lf 134701180977188) (lf 53332690034767) (lf 53332690034767)) (lf 3244337)) (node (node (lf 123156108132496) (lf 119855223881756) (lf 123156108132496) (lf 123156108132496)) (node (lf 125907840311429) (lf 954865384040333370) (lf 125907840311429) (lf 125907840311429)) (node (lf 1099005867797004452) (lf 8781505937789120135176) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3457383))) (node (node (node (lf 221195) (lf 1116991671687872523) (lf 221195) (lf 221195)) (node (lf 103915460059277) (lf 1117012565899018330) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712335) (lf 1117018065336205384) (lf 1712335) (lf 1712335)) (node (lf 1108019663920054450) (lf 8781587009179482718228) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 14161191059) (lf 125358553784404) (lf 14161191059) (lf 14161191059)) (node (lf 12148056213) (lf 8043744285419708792884) (lf 12148056213) (lf 12148056213)) (node (lf 16577650839) (lf 125358956331098) (lf 16577650839) (lf 16577650839)) (node (lf 3260681) (lf 7453250307880231714852) (lf 3260681) (lf 3260681))) (node (node (lf 981871590588432522) (lf 864793387331960860) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 864796144299327662) (lf 8043744286519220420662) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 123710025195679) (lf 134705073340504) (lf 123710025195679) (lf 123710025195679)) (lf 3244351)) (node (node (lf 15235080355) (lf 954862088592457780) (lf 15235080355) (lf 15235080355)) (node (lf 15503909071) (lf 1035930177333149754) (lf 15503909071) (lf 15503909071)) (node (lf 16577847527) (lf 6493920523659648335884) (lf 16577847527) (lf 16577847527)) (lf 3539321)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119852807454731) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 900822191598796858) (lf 125905692565637) (lf 125905692565637)) (node (lf 15638012101) (lf 8486457142587358347328) (lf 15638012101) (lf 15638012101)) (node (lf 16712016073) (lf 765688908372852748) (lf 16712016073) (lf 16712016073))) (node (node (lf 253963) (lf 981886979388424203) (lf 253963) (lf 253963)) (node (lf 12819243183) (lf 8486322028001467220020) (lf 12819243183) (lf 12819243183)) (node (lf 123709085524113) (lf 125359359623264) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577781943) (lf 855766398478565398) (lf 16577781943) (lf 16577781943))) (node (node (lf 116560313360530) (lf 125359358738443) (lf 116560313360530) (lf 116560313360530)) (node (lf 16711688375) (lf 7084387493895012302902) (lf 16711688375) (lf 16711688375)) (node (lf 8120967257) (lf 1103492968507588616) (lf 8120967257) (lf 8120967257)) (node (lf 3408153) (lf 999895880608448560) (lf 3408153) (lf 3408153))) (node (node (lf 6375596059) (lf 954873077803057180) (lf 6375596059) (lf 6375596059)) (node (lf 1597507) (lf 7822284280641524072506) (lf 1597507) (lf 1597507)) (node (lf 123710025212113) (lf 7674521149379438624776) (lf 123710025212113) (lf 123710025212113)) (lf 3178833))) (node (node (node (lf 4630585349) (lf 105564659515403) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652258) (lf 105564660023360) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 120410282221763) (lf 1117018064799334464) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040911023) (lf 693635712381304852) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 1008911876090232843) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 8043645206227906461748) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134467) (lf 981901275455766612) (lf 14430134467) (lf 14430134467)) (node (lf 2007261) (lf 882790195266093082) (lf 2007261) (lf 2007261))) (node (node (lf 963870386419851410) (lf 116559775957020) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 855787295844221082) (lf 8265006136212335362102) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 999920078253867162) (lf 1103509461987557396) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195173) (lf 999906875724726340) (lf 3195173) (lf 3195173))) (node (node (lf 2214846493) (lf 125358553333788) (lf 2214846493) (lf 2214846493)) (node (lf 125907571876035) (lf 954875283671515194) (lf 125907571876035) (lf 125907571876035)) (node (lf 1876195) (lf 738665111585325064) (lf 1876195) (lf 1876195)) (lf 3490139))) (node (node (node (lf 7231862348606289805445) (lf 11543756811) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1342097980609806346) (lf 1008922876307046484) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 936861435992506508) (lf 8265105225299742343240) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 679987) (lf 8781442893991406600212) (lf 679987) (lf 679987))) (node (node (lf 14026940553) (lf 119860458373131) (lf 14026940553) (lf 14026940553)) (node (lf 6863008549520194945170) (lf 1008918478797406260) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098995421161226388) (lf 1035953272982913110) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3195139) (lf 855771896036704288) (lf 3195139) (lf 3195139))) (node (node (lf 50029859676187) (lf 98964502642716) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638576148527) (lf 1008918478931623990) (lf 34638576148527) (lf 34638576148527)) (node (lf 69825498701903) (lf 1103509463463952426) (lf 69825498701903) (lf 69825498701903)) (lf 3424565)) (node (node (lf 123158188531856) (lf 123153758814236) (lf 123158188531856) (lf 123158188531856)) (node (lf 8412634141899923931268) (lf 963872583295090746) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 61029942616103) (lf 8560172030501967134728) (lf 61029942616103) (lf 61029942616103)) (lf 3482023))) (node (node (node (lf 1269899) (lf 837769590141796363) (lf 1269899) (lf 1269899)) (node (lf 792728653582860428) (lf 123156846067808) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 1117002667207360584) (lf 14966972619) (lf 14966972619)) (node (lf 2007221) (lf 8781695095570539806740) (lf 2007221) (lf 2007221))) (node (node (lf 12013756563) (lf 116556688949259) (lf 12013756563) (lf 12013756563)) (node (lf 11437260579116744491030) (lf 963869284760207412) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426882133) (lf 1035953273654001760) (lf 66526426882133) (lf 66526426882133)) (node (lf 3244301) (lf 855775194571587622) (lf 3244301) (lf 3244301))) (node (node (lf 18143888236565) (lf 981886979388424220) (lf 18143888236565) (lf 18143888236565)) (node (lf 860289795624386718) (lf 963870384271835190) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 122610245099679) (lf 1103512766159634536) (lf 122610245099679) (lf 122610245099679)) (lf 3375425)) (node (node (lf 1351717) (lf 125356406571060) (lf 1351717) (lf 1351717)) (node (lf 126458200178888) (lf 8043681241621995257920) (lf 126458200178888) (lf 126458200178888)) (node (lf 9076870068535266394278) (lf 7674512144379207122956) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3359103)))) (node (node (node (node (lf 1597573) (lf 15301050379) (lf 1597573) (lf 1597573)) (node (lf 10846928735012479320070) (lf 1008908582655885370) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15638012041) (lf 1026938375670251584) (lf 15638012041) (lf 15638012041)) (node (lf 16040681643) (lf 8560145011103226118156) (lf 16040681643) (lf 16040681643))) (node (node (lf 81605370723245044590002182) (lf 1116994970222805003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040452267) (lf 7379535397975390371892) (lf 16040452267) (lf 16040452267)) (node (lf 1008921229322158224) (lf 136354744336504) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 66528440295513) (lf 936831191771381782) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5838659603) (lf 123153758814219) (lf 5838659603) (lf 5838659603)) (node (lf 2040001) (lf 7896044233139708969014) (lf 2040001) (lf 2040001)) (node (lf 52232909905947) (lf 1103463281961631756) (lf 52232909905947) (lf 52232909905947)) (node (lf 3195163) (lf 882809986475393086) (lf 3195163) (lf 3195163))) (node (node (lf 10805829787) (lf 1117002666804314140) (lf 10805829787) (lf 10805829787)) (node (lf 13624713411) (lf 1026926280639512634) (lf 13624713411) (lf 13624713411)) (node (lf 123709890896033) (lf 6272586614173472079880) (lf 123709890896033) (lf 123709890896033)) (lf 3375445))) (node (node (node (lf 4630683653) (lf 13691617419) (lf 4630683653) (lf 4630683653)) (node (lf 1368201) (lf 1008916279237279816) (lf 1368201) (lf 1368201)) (node (lf 14698504387) (lf 1116998269160849472) (lf 14698504387) (lf 14698504387)) (node (lf 909361) (lf 720657310145576980) (lf 909361) (lf 909361))) (node (node (lf 5435957261) (lf 1116998268757737479) (lf 5435957261) (lf 5435957261)) (node (lf 3557187619) (lf 9150449850652492824628) (lf 3557187619) (lf 3557187619)) (node (lf 8043744303020015894674) (lf 1008922873220038740) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 69826975096895) (lf 1071941381092212762) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 2214780937) (lf 819754091852234780) (lf 2214780937) (lf 2214780937)) (node (lf 12953559227) (lf 864791192469504054) (lf 12953559227) (lf 12953559227)) (node (lf 15101305051) (lf 1103478675795738646) (lf 15101305051) (lf 15101305051)) (node (lf 3227943) (lf 1071967769371279434) (lf 3227943) (lf 3227943))) (node (node (lf 6509830173) (lf 981902372551442460) (lf 6509830173) (lf 6509830173)) (node (lf 117111747322053) (lf 125358017298490) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007363) (lf 7010555456314998652936) (lf 15504007363) (lf 15504007363)) (lf 3342687))) (node (node (node (lf 4899020805) (lf 864790088797028363) (lf 4899020805) (lf 4899020805)) (node (lf 12550774955) (lf 116559776301140) (lf 12550774955) (lf 12550774955)) (node (lf 1695823) (lf 8265123239698251857992) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 8560145015501272629268) (lf 2007251) (lf 2007251))) (node (node (lf 7674638256168252833928) (lf 126457528238091) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 169328347856916) (lf 112162266660916) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232775720983) (lf 1035945570495938646) (lf 52232775720983) (lf 52232775720983)) (node (lf 3318163) (lf 909815091565248544) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 112162400288796) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823216672799) (lf 112162400878646) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825364451407) (lf 1103512762401538096) (lf 69825364451407) (lf 69825364451407)) (lf 3408183)) (node (node (lf 2886000675) (lf 1117019159478976540) (lf 2886000675) (lf 2886000675)) (node (lf 13893181635) (lf 981886981804605498) (lf 13893181635) (lf 13893181635)) (node (lf 15638257891) (lf 999873890375893000) (lf 15638257891) (lf 15638257891)) (lf 3539315))) (node (node (node (lf 9887580933094851559428) (lf 954863182198259723) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1433647) (lf 1117019162968784998) (lf 1433647) (lf 1433647)) (node (lf 16040845519) (lf 125358554316884) (lf 16040845519) (lf 16040845519)) (node (lf 8121147479) (lf 6125039690877872898070) (lf 8121147479) (lf 8121147479))) (node (node (lf 46731190509587) (lf 1035945568885194763) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437512784544503480342) (lf 9150566944242804670516) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6510288983) (lf 1035951068054077536) (lf 6510288983) (lf 6510288983)) (node (lf 3162383) (lf 936839987864404006) (lf 3162383) (lf 3162383))) (node (node (lf 10477894764999764770828) (lf 1116994970222805020) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 175926223028256) (lf 981884782781349942) (lf 175926223028256) (lf 175926223028256)) (node (lf 1008928926708908190) (lf 5534689829625983565832) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3522881)) (node (node (lf 12148056227) (lf 837769597792239670) (lf 12148056227) (lf 12148056227)) (node (lf 57729796874309) (lf 9150485886046581620800) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 8781316788803793485836) (lf 66527500755017) (lf 66527500755017)) (lf 3506559)))) (node (node (node (node (lf 1335443) (lf 136348770959388) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 900825490133680192) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044949476249731208) (lf 1026940574693539904) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15973564586) (lf 1044912086343942156) (lf 15973564586) (lf 15973564586))) (node (node (lf 1695889) (lf 900825487919087680) (lf 1695889) (lf 1695889)) (node (lf 8781505959783715651750) (lf 8264979113515059462196) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107603027) (lf 136353133084792) (lf 6107603027) (lf 6107603027)) (node (lf 206716307046488) (lf 8781695096670051434518) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 84023517546408279781031942) (lf 136354743648267) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1414164371814629418) (lf 8486340043499488362550) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1558297154224209946) (lf 1103509461450686476) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3375389) (lf 8560226103384309628990) (lf 3375389) (lf 3375389))) (node (node (lf 10671579287) (lf 123158993305628) (lf 10671579287) (lf 10671579287)) (node (lf 1728707) (lf 7822320309438543102010) (lf 1728707) (lf 1728707)) (node (lf 1153045214564941984) (lf 6493974564656153624584) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3539285))) (node (node (node (lf 11074084997) (lf 119858310889483) (lf 11074084997) (lf 11074084997)) (node (lf 1908901) (lf 109962706534472) (lf 1908901) (lf 1908901)) (node (lf 114912724082829) (lf 1117004871196672072) (lf 114912724082829) (lf 114912724082829)) (node (lf 860241) (lf 7010510426915794632724) (lf 860241) (lf 860241))) (node (node (lf 3288604689) (lf 105562445430848) (lf 3288604689) (lf 3288604689)) (node (lf 12550840499) (lf 8043681235024925491252) (lf 12550840499) (lf 12550840499)) (node (lf 1531272257522515988) (lf 9150621005030519259220) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 1720444884563509310) (lf 8191102054232423186464) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 5972959253) (lf 112162266054684) (lf 5972959253) (lf 5972959253)) (node (lf 12953559213) (lf 8265042165009354391606) (lf 12953559213) (lf 12953559213)) (node (lf 15101305037) (lf 1103512760656707606) (lf 15101305037) (lf 15101305037)) (node (lf 3195179) (lf 1071984262045827160) (lf 3195179) (lf 3195179))) (node (node (lf 6510092321) (lf 1008926169741606940) (lf 6510092321) (lf 6510092321)) (node (lf 117111478853765) (lf 8043735281518988918842) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108474425541) (lf 8560081958509419560968) (lf 128108474425541) (lf 128108474425541)) (lf 3490145))) (node (node (node (lf 13490069641) (lf 963869282075574283) (lf 13490069641) (lf 13490069641)) (node (lf 103915728511147) (lf 1117010366875762774) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989323) (lf 1026943873765343304) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 909808494495481876) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 13691240459) (lf 1812127763) (lf 1812127763)) (node (lf 12148170917) (lf 1026937275353301044) (lf 12148170917) (lf 12148170917)) (node (lf 14967038163) (lf 9150593986731289870426) (lf 14967038163) (lf 14967038163)) (node (lf 3383707) (lf 999887084515426336) (lf 3383707) (lf 3383707))) (node (node (lf 120407194820755) (lf 1008906378532012060) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691405471) (lf 1026937275487518774) (lf 106115691405471) (lf 106115691405471)) (node (lf 105785658228184424395685918) (lf 1103509465208782916) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3391803)) (node (node (lf 12013838499) (lf 837768498280611892) (lf 12013838499) (lf 12013838499)) (node (lf 15503843529) (lf 1035953271103864890) (lf 15503843529) (lf 15503843529)) (node (lf 15638257831) (lf 5903624713299868942348) (lf 15638257831) (lf 15638257831)) (lf 3424633))) (node (node (node (lf 112709673787525) (lf 1035927976698888203) (lf 112709673787525) (lf 112709673787525)) (node (lf 7449485359) (lf 7084369478396991160372) (lf 7449485359) (lf 7449485359)) (node (lf 53331750363153) (lf 1008923977966157910) (lf 53331750363153) (lf 53331750363153)) (node (lf 8523800631) (lf 720658409657204758) (lf 8523800631) (lf 8523800631))) (node (node (lf 5704687637) (lf 117657073336406) (lf 5704687637) (lf 5704687637)) (node (lf 12819292311) (lf 9150593965840568942644) (lf 12819292311) (lf 12819292311)) (node (lf 53332287332425) (lf 136354743697528) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293455) (lf 909820589123387434) (lf 3293455) (lf 3293455))) (node (node (lf 1279039888305586188) (lf 954868679756480540) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 12953575585) (lf 1035953270835429430) (lf 12953575585) (lf 12953575585)) (node (lf 53332690018385) (lf 7674512142180183867400) (lf 53332690018385) (lf 53332690018385)) (lf 3227973)) (node (node (lf 12148121765) (lf 954863188104085558) (lf 12148121765) (lf 12148121765)) (node (lf 57729259970569) (lf 125358017347648) (lf 57729259970569) (lf 57729259970569)) (node (lf 128108608659657) (lf 7453178237092054122508) (lf 128108608659657) (lf 128108608659657)) (lf 100059182235659))))) (node (node (node (node (node (lf 155659) (lf 116553869918219) (lf 155659) (lf 155659)) (node (lf 15369281669) (lf 1116992774689718326) (lf 15369281669) (lf 15369281669)) (node (lf 12101532535098593321028) (lf 8043735284817523802176) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 136904835899593) (lf 6272631652368769122316) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7527046280383705464964) (lf 112162668757003) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7449600047) (lf 8043600170231632674868) (lf 7449600047) (lf 7449600047)) (node (lf 123709085556937) (lf 1035947774753685594) (lf 123709085556937) (lf 123709085556937)) (node (lf 16712130775) (lf 7453250300183650320406) (lf 16712130775) (lf 16712130775))) (node (node (lf 117110136283269) (lf 1117012562409111563) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499317) (lf 9150620987438333214772) (lf 1499317) (lf 1499317)) (node (lf 8120901717) (lf 1103473177297993736) (lf 8120901717) (lf 8120901717)) (node (lf 3277079) (lf 882802289893998640) (lf 3277079) (lf 3277079))) (node (node (lf 6375612447) (lf 1116998268757737500) (lf 6375612447) (lf 6375612447)) (node (lf 12953460897) (lf 1116992771602710582) (lf 12953460897) (lf 12953460897)) (node (lf 1585320401457315872) (lf 6051207670890045292552) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3195211))) (node (node (node (lf 872488965) (lf 100067101294603) (lf 872488965) (lf 872488965)) (node (lf 15503581351) (lf 1008911881190768704) (lf 15503581351) (lf 15503581351)) (node (lf 12175256455500754599946) (lf 9150593972437638709312) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8523735087) (lf 8191029990041315360788) (lf 8523735087) (lf 8523735087))) (node (node (lf 1695903) (lf 981890277923356683) (lf 1695903) (lf 1695903)) (node (lf 12953460909) (lf 7379562419573154644020) (lf 12953460909) (lf 12953460909)) (node (lf 14295916739) (lf 8265123246295321624660) (lf 14295916739) (lf 14295916739)) (node (lf 2105589) (lf 7453250302382673575962) (lf 2105589) (lf 2105589))) (node (node (lf 117658348609682) (lf 126452293746699) (lf 117658348609682) (lf 117658348609682)) (node (lf 105015911211163) (lf 7822284278442500816950) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245001371) (lf 1103478675661520916) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244321) (lf 936856480538820676) (lf 3244321) (lf 3244321))) (node (node (lf 14966841503) (lf 963886874261880860) (lf 14966841503) (lf 14966841503)) (node (lf 1459205866317692932) (lf 8486403096093294919738) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 6913024067) (lf 8560009900915381501960) (lf 6913024067) (lf 6913024067)) (lf 3359067))) (node (node (node (lf 11074183301) (lf 126455380754443) (lf 11074183301) (lf 11074183301)) (node (lf 1044931881714614408) (lf 13691617406) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 121510062301325) (lf 1026937276695478344) (lf 121510062301325) (lf 121510062301325)) (node (lf 974931) (lf 7010555462912068419604) (lf 974931) (lf 974931))) (node (node (lf 14026940557) (lf 109960491941960) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 900818889976905780) (lf 12282388627) (lf 12282388627)) (node (lf 121510330671253) (lf 1026943874704867414) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303889002688) (lf 8560081971703559094304) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1261056276323008520) (lf 125356405587996) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 69823350956091) (lf 954875283403079734) (lf 69823350956091) (lf 69823350956091)) (node (lf 69825498701915) (lf 1103509463061299236) (lf 69825498701915) (lf 69825498701915)) (lf 3309873)) (node (node (lf 123158188531870) (lf 125359358738460) (lf 123158188531870) (lf 123158188531870)) (node (lf 125908377182341) (lf 8043744288718243676218) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099004218327990436) (lf 7674728314962298044424) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3309929))) (node (node (node (lf 352267) (lf 1116991672963498036) (lf 352267) (lf 352267)) (node (lf 103915728511117) (lf 119858311184474) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966989007) (lf 125357748371528) (lf 14966989007) (lf 14966989007)) (node (lf 2040053) (lf 999880487445659668) (lf 2040053) (lf 2040053))) (node (node (lf 10403111059) (lf 1035944469373550603) (lf 10403111059) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 8265105214304626065460) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568553951382) (lf 9150621008329054142554) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3293449) (lf 855774095059959844) (lf 3293449) (lf 3293449))) (node (node (lf 981886983952621706) (lf 900822184887795740) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 864796144299327646) (lf 8265105215404137693238) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 123710025162959) (lf 134705744511064) (lf 123710025162959) (lf 123710025162959)) (lf 3277119)) (node (node (lf 12013887651) (lf 963869287847215156) (lf 12013887651) (lf 12013887651)) (node (lf 117661570236610) (lf 1116994970625966138) (lf 117661570236610) (lf 117661570236610)) (node (lf 135805726941351) (lf 7010429357724455305228) (lf 135805726941351) (lf 135805726941351)) (lf 3187075)))) (node (node (node (node (lf 1138821) (lf 119856096296988) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 112162669690938) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490495625) (lf 9150539929242110165056) (lf 13490495625) (lf 13490495625)) (node (lf 1117020816129425608) (lf 8560054939110678544396) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 385035) (lf 125356808290315) (lf 385035) (lf 385035)) (node (lf 16040468655) (lf 9150404814656219037748) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229322191048) (lf 1117015866581385312) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577650871) (lf 8191210135125922136086) (lf 16577650871) (lf 16577650871))) (node (node (lf 954862087049461892) (lf 1035951066443415563) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 2039991) (lf 7379535399074901999670) (lf 2039991) (lf 2039991)) (node (lf 8120901705) (lf 134699301928968) (lf 8120901705) (lf 8120901705)) (node (lf 3424537) (lf 1044931877553242160) (lf 3424537) (lf 3424537))) (node (node (lf 4228112407) (lf 1008916274136809500) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 7896071256936496496698) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490641) (lf 675614716802023432) (lf 141302345490641) (lf 141302345490641)) (lf 3211601))) (node (node (node (lf 2483134469) (lf 109962706092039) (lf 2483134469) (lf 2483134469)) (node (lf 1368229) (lf 112163609215048) (lf 1368229) (lf 1368229)) (node (lf 13758980291) (lf 125357211500608) (lf 13758980291) (lf 13758980291)) (node (lf 131407076245678) (lf 8191048004439824875540) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1140957193) (lf 1008911878976176192) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 8265006135112823734324) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1026943874570649684) (lf 14430134419) (lf 14430134419)) (node (lf 2007229) (lf 909811793030365210) (lf 2007229) (lf 2007229))) (node (node (lf 2214780949) (lf 119858310889500) (lf 2214780949) (lf 2214780949)) (node (lf 855787295844155546) (lf 1026926280371077174) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 999920078253801626) (lf 1103512760522489876) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3227941) (lf 1044942872669519940) (lf 3227941) (lf 3227941))) (node (node (lf 53330676293663) (lf 1035944469373550620) (lf 53330676293663) (lf 53330676293663)) (node (lf 117111747289283) (lf 963882482926272570) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789635) (lf 7231871349203642138632) (lf 15369789635) (lf 15369789635)) (lf 3539291))) (node (node (node (lf 73735) (lf 819754091852234763) (lf 73735) (lf 73735)) (node (lf 11745468587) (lf 125358554054740) (lf 11745468587) (lf 11745468587)) (node (lf 990906280989769868) (lf 1026938376207122504) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1666396739890462770) (lf 7674701299961603538964) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 11879587985) (lf 123158993305611) (lf 11879587985) (lf 11879587985)) (node (lf 1482805) (lf 125358017249332) (lf 1482805) (lf 1482805)) (node (lf 9003002017000365523092) (lf 1117018066275729494) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3219847) (lf 8191210140623480274976) (lf 3219847) (lf 3219847))) (node (node (lf 32437539397651) (lf 837769590141796380) (lf 32437539397651) (lf 32437539397651)) (node (lf 69823216705591) (lf 125358017265718) (lf 69823216705591) (lf 69823216705591)) (node (lf 69825498701855) (lf 1103489672657010736) (lf 69825498701855) (lf 69825498701855)) (lf 3506485)) (node (node (lf 2617548835) (lf 126459138850844) (lf 2617548835) (lf 2617548835)) (node (lf 8412670170696942895236) (lf 8265123232001670463546) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13208400242012188368994) (lf 936823495189987336) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3359091))) (node (node (node (lf 1400971) (lf 864791188308672523) (lf 1400971) (lf 1400971)) (node (lf 846773498580123788) (lf 126459139424358) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 16040714443) (lf 963886882180743252) (lf 16040714443) (lf 16040714443)) (node (lf 2023543) (lf 6272586621870053474326) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 1008923970718318603) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578662) (lf 8265123228703135580212) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 5973401685) (lf 1117018066946818144) (lf 5973401685) (lf 5973401685)) (node (lf 3260685) (lf 8560145025396877279270) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236557) (lf 1008908577555300380) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 8265123229802647207990) (lf 1581121) (lf 1581121)) (node (lf 1008928926708973774) (lf 5460866824533992112136) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3408193)) (node (node (lf 1315079680977813508) (lf 1035926881885274164) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 126458200178882) (lf 8265042170506912530496) (lf 126458200178882) (lf 126458200178882)) (node (lf 1908841) (lf 666609716570521612) (lf 1908841) (lf 1908841)) (lf 3383707)))) (node (node (node (node (lf 1204363) (lf 15301959708) (lf 1204363) (lf 1204363)) (node (lf 10847144907794593103878) (lf 125356809224250) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128107132035269) (lf 9150548936441364922432) (lf 128107132035269) (lf 128107132035269)) (node (lf 15235375275) (lf 882782498684698636) (lf 15235375275) (lf 15235375275))) (node (node (lf 1187979) (lf 102263037575175) (lf 1187979) (lf 1187979)) (node (lf 12819226791) (lf 918836590645035060) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229187940496) (lf 15302492286) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1693419988264484952) (lf 999881586957287446) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 3691241495) (lf 123154631475296) (lf 3691241495) (lf 3691241495)) (node (lf 136352328237236) (lf 8043618185729653817398) (lf 136352328237236) (lf 136352328237236)) (node (lf 52232909840411) (lf 1103478675124649996) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244315) (lf 8560172060188781084734) (lf 3244315) (lf 3244315))) (node (node (lf 10805829783) (lf 109959619084316) (lf 10805829783) (lf 10805829783)) (node (lf 14161584323) (lf 8486367067296275890234) (lf 14161584323) (lf 14161584323)) (node (lf 141302345375905) (lf 7453178234893030866952) (lf 141302345375905) (lf 141302345375905)) (lf 3391829))) (node (node (node (lf 4630814725) (lf 116559775957003) (lf 4630814725) (lf 4630814725)) (node (lf 1908903) (lf 125357748748360) (lf 1908903) (lf 1908903)) (node (lf 8043708269824413548682) (lf 981896882375311432) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449944145) (lf 7010501419716539875348) (lf 7449944145) (lf 7449944145))) (node (node (lf 2214731785) (lf 1116998268757737483) (lf 2214731785) (lf 2214731785)) (node (lf 3557187603) (lf 864790092957876276) (lf 3557187603) (lf 3557187603)) (node (lf 1744981) (lf 1035953272848695380) (lf 1744981) (lf 1744981)) (node (lf 69826438225983) (lf 738678305724858400) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 5972959255) (lf 837768490630152220) (lf 5972959255) (lf 5972959255)) (node (lf 12685107381) (lf 918844287360761910) (lf 12685107381) (lf 12685107381)) (node (lf 14832853205) (lf 1103489670912180246) (lf 14832853205) (lf 14832853205)) (node (lf 3260711) (lf 999913472794493008) (lf 3260711) (lf 3260711))) (node (node (lf 53328528777233) (lf 1008923970718318620) (lf 53328528777233) (lf 53328528777233)) (node (lf 125907840344261) (lf 1117004870257147962) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007331) (lf 7231916385199915925512) (lf 15504007331) (lf 15504007331)) (lf 3375457))) (node (node (node (lf 4899086345) (lf 864790093830291508) (lf 4899086345) (lf 4899086345)) (node (lf 11745452195) (lf 981902378054402134) (lf 11745452195) (lf 11745452195)) (node (lf 5436465227) (lf 1026940575230410824) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 8781505944386189901844) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 126457528541286) (lf 1204243) (lf 1204243)) (node (lf 1387137825643986964) (lf 7896161325630509187124) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12618104422856315822162) (lf 1117010363788755030) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3449251) (lf 936836689329520672) (lf 3449251) (lf 3449251))) (node (node (lf 85232590831888008332066826) (lf 954863182198259740) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96111964126363120197550110) (lf 7896161326730020814902) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 69825364418639) (lf 134702925807678) (lf 69825364418639) (lf 69825364418639)) (lf 3424567)) (node (node (lf 6644129827) (lf 126452293746716) (lf 6644129827) (lf 6644129827)) (node (lf 14430052547) (lf 1026943872825819194) (lf 14430052547) (lf 14430052547)) (node (lf 135805726957799) (lf 1044909887320686600) (lf 135805726957799) (lf 135805726957799)) (lf 3252619))) (node (node (node (lf 9887580933094851559428) (lf 981884780365135883) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3288719403) (lf 126455380951142) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 1035944476218802260) (lf 1712209) (lf 1712209)) (node (lf 8121147447) (lf 6493974572352735019030) (lf 8121147447) (lf 8121147447))) (node (node (lf 3557007381) (lf 1117010363385823243) (lf 3557007381) (lf 3557007381)) (node (lf 12282388647) (lf 981883683269722164) (lf 12282388647) (lf 12282388647)) (node (lf 66526426882121) (lf 1117015861346893920) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211535) (lf 855777393594843178) (lf 3211535) (lf 3211535))) (node (node (lf 1279039888305635348) (lf 102263037575196) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1441187619047604256) (lf 1026943872557383734) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1008928926440472734) (lf 5682263782215928414216) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3547567)) (node (node (lf 15369281699) (lf 864791195556511798) (lf 15369281699) (lf 15369281699)) (node (lf 44535120437257) (lf 900825487046672448) (lf 44535120437257) (lf 44535120437257)) (node (lf 8121032777) (lf 675616915825278988) (lf 8121032777) (lf 8121032777)) (lf 3539327)))) (node (node (node (node (lf 1597587) (lf 8455946251) (lf 1597587) (lf 1597587)) (node (lf 11745419427) (lf 112163072344128) (lf 11745419427) (lf 11745419427)) (node (lf 1663051) (lf 9150566950839874437184) (lf 1663051) (lf 1663051)) (node (lf 15168258218) (lf 5903633724897170210836) (lf 15168258218) (lf 15168258218))) (node (node (lf 1302667) (lf 112163071459339) (lf 1302667) (lf 1302667)) (node (lf 1450033) (lf 1026922981701926964) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 8265105231896812109908) (lf 6107619411) (lf 6107619411)) (node (lf 17249018103) (lf 6272613645666841002010) (lf 17249018103) (lf 17249018103))) (node (node (lf 100615985488019) (lf 136354743804024) (lf 100615985488019) (lf 100615985488019)) (node (lf 1414164371814629402) (lf 9150422830154240180278) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1558295504352788506) (lf 1103464382010146836) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3391773) (lf 999903577189843006) (lf 3391773) (lf 3391773))) (node (node (lf 12819095707) (lf 15302492188) (lf 12819095707) (lf 12819095707)) (node (lf 1859779) (lf 7896107285733515526202) (lf 1859779) (lf 1859779)) (node (lf 9445746397716005126304) (lf 7010483398720960593928) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3359063))) (node (node (node (lf 13221568645) (lf 119858311290970) (lf 13221568645) (lf 13221568645)) (node (lf 1450121) (lf 116561924161620) (lf 1450121) (lf 1450121)) (node (lf 121509793849541) (lf 112163608838216) (lf 121509793849541) (lf 121509793849541)) (node (lf 860209) (lf 7674593213570546450452) (lf 860209) (lf 860209))) (node (node (lf 5436088337) (lf 125357748478024) (lf 5436088337) (lf 5436088337)) (node (lf 12148170915) (lf 8265042163909842763828) (lf 12148170915) (lf 12148170915)) (node (lf 1531270608053633044) (lf 1117009264277127252) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1720444884026638398) (lf 765699903489130528) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 5972860937) (lf 954862082686615580) (lf 5972860937) (lf 5972860937)) (node (lf 12685058221) (lf 1026930678417653814) (lf 12685058221) (lf 12685058221)) (node (lf 14832804045) (lf 1103478676466827296) (lf 14832804045) (lf 14832804045)) (lf 3244331)) (node (node (lf 53330676293649) (lf 125358956036124) (lf 53330676293649) (lf 53330676293649)) (node (lf 125907571875973) (lf 8265096210403906191418) (lf 125907571875973) (lf 125907571875973)) (node (lf 125909316706469) (lf 8781442887394336833544) (lf 125909316706469) (lf 125909316706469)) (lf 3514795))) (node (node (node (lf 109960827576452) (lf 981883680853491723) (lf 109960827576452) (lf 109960827576452)) (node (lf 97318390292621) (lf 117659287928918) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 9150593976835685220424) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 936830092259754004) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 963886877818667092) (lf 10134659219) (lf 10134659219)) (node (lf 12148170901) (lf 8486457135990288580660) (lf 12148170901) (lf 12148170901)) (node (lf 14430134423) (lf 1008926171754922074) (lf 14430134423) (lf 14430134423)) (node (lf 3178761) (lf 1044923081460219936) (lf 3178761) (lf 3178761))) (node (node (lf 120409073901723) (lf 125356539822108) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015911309487) (lf 8486457137089800208438) (lf 105015911309487) (lf 105015911309487)) (node (lf 105785658223678075989245982) (lf 134703731114058) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3440955)) (node (node (lf 15235063971) (lf 864790096044884020) (lf 15235063971) (lf 15235063971)) (node (lf 15503909065) (lf 1117018064396681274) (lf 15503909065) (lf 15503909065)) (node (lf 16040911075) (lf 6051198665889813790732) (lf 16040911075) (lf 16040911075)) (lf 3449251))) (node (node (node (lf 112711552868493) (lf 1116992771199516683) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 7379517383576880857140) (lf 3154468903) (lf 3154468903)) (node (lf 12396644407632502259728) (lf 125358688534614) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986798679) (lf 8560009908611962896406) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190509573) (lf 1008926169741606923) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282290327) (lf 1008905281033994292) (lf 12282290327) (lf 12282290327)) (node (lf 66526963769429) (lf 1117019159881777254) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326223) (lf 936842186887659562) (lf 3326223) (lf 3326223))) (node (node (lf 1302559) (lf 963875879145439260) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 1117018064128245814) (lf 106115691323553) (lf 106115691323553)) (node (lf 53332690018337) (lf 666607517547266056) (lf 53332690018337) (lf 53332690018337)) (lf 3408201)) (node (node (lf 11611185285) (lf 963870387358842934) (lf 11611185285) (lf 11611185285)) (node (lf 57730333810761) (lf 1035940077366984768) (lf 57730333810761) (lf 57730333810761)) (node (lf 15638257893) (lf 693631314334793740) (lf 15638257893) (lf 15638257893)) (lf 102258473926667))))) (node (node (node (node (node (lf 286731) (lf 117653515763723) (lf 286731) (lf 286731)) (node (lf 99517413499013) (lf 100067101884470) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101532535098593320968) (lf 8265096213702441074752) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 16712016101) (lf 738667310608580620) (lf 16712016101) (lf 16712016101))) (node (node (lf 918828891648401546) (lf 954865381221548043) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11879702699) (lf 8264961099116549947444) (lf 11879702699) (lf 11879702699)) (node (lf 114912724066449) (lf 1117012568046501978) (lf 114912724066449) (lf 114912724066449)) (node (lf 16712130743) (lf 792716003695263766) (lf 16712130743) (lf 16712130743))) (node (node (lf 98966046916740) (lf 1117012563684425818) (lf 98966046916740) (lf 98966046916740)) (node (lf 16711606453) (lf 1035926878798266420) (lf 16711606453) (lf 16711606453)) (node (lf 66526963769417) (lf 1103478674856214536) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293463) (lf 909823887658270768) (lf 3293463) (lf 3293463))) (node (node (lf 2080595991) (lf 105561572507676) (lf 2080595991) (lf 2080595991)) (node (lf 141300197630113) (lf 7379562422871689527354) (lf 141300197630113) (lf 141300197630113)) (node (lf 1585320401457250336) (lf 6493929528659879837704) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244363))) (node (node (node (lf 1409359877) (lf 100067101990966) (lf 1409359877) (lf 1409359877)) (node (lf 15503646887) (lf 125357211877440) (lf 15503646887) (lf 15503646887)) (node (lf 120410416455883) (lf 1008911878103760960) (lf 120410416455883) (lf 120410416455883)) (node (lf 13503584176538181550126) (lf 8559964871516177481748) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695919) (lf 981890281211904064) (lf 1695919) (lf 1695919)) (node (lf 11879686289) (lf 918839889179967540) (lf 11879686289) (lf 11879686289)) (node (lf 14295916691) (lf 1026940576035717204) (lf 14295916691) (lf 14295916691)) (node (lf 2105565) (lf 792718202718519322) (lf 2105565) (lf 2105565))) (node (node (lf 117659959222418) (lf 136347898544139) (lf 117659959222418) (lf 117659959222418)) (node (lf 102816351084699) (lf 7896071254737473241142) (lf 102816351084699) (lf 102816351084699)) (node (lf 120410684874907) (lf 1103496267847827476) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277089) (lf 8191291225207982391364) (lf 3277089) (lf 3277089))) (node (node (lf 8191210140627843104918) (lf 981901273039798300) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112713432342723) (lf 9150485882748046737466) (lf 112713432342723) (lf 112713432342723)) (node (lf 6913024035) (lf 8781370829800298774536) (lf 6913024035) (lf 6913024035)) (lf 3391835))) (node (node (node (lf 13221666949) (lf 136350985551883) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 963886880033259604) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 9150539933640156676168) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 7674638249566820237332) (lf 974899) (lf 974899))) (node (node (lf 10805715081) (lf 116561923440651) (lf 10805715081) (lf 10805715081)) (node (lf 12550824099) (lf 963882482523619380) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269653364932) (lf 9150593984532266614870) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3162371) (lf 8781442900588476366880) (lf 3162371) (lf 3162371))) (node (node (lf 1269787) (lf 1035926877187244060) (lf 1269787) (lf 1269787)) (node (lf 69823350956087) (lf 963882482657837110) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690034719) (lf 1103489671985922086) (lf 53332690034719) (lf 53332690034719)) (lf 3375413)) (node (node (lf 1008911880453079184) (lf 1035951066443415580) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8412670172896167502018) (lf 1026938375267598394) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1099005867796758692) (lf 882780299661443080) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3285391))) (node (node (node (lf 614411) (lf 98964502642699) (lf 614411) (lf 614411)) (node (lf 103915460010125) (lf 125359359361120) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040730831) (lf 9150620998433449492552) (lf 16040730831) (lf 16040730831)) (node (lf 2007269) (lf 1044916484390453268) (lf 2007269) (lf 2007269))) (node (node (lf 12013723795) (lf 1117009263874179083) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 1026938374864945204) (lf 1499191) (lf 1499191)) (node (lf 53332287348821) (lf 1035947769519194202) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178765) (lf 8560145024297365651492) (lf 3178765) (lf 3178765))) (node (node (lf 981886983751221386) (lf 112162668757020) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 864796144299262110) (lf 1026938374999162934) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 123710025162911) (lf 134706147213400) (lf 123710025162911) (lf 123710025162911)) (lf 3309887)) (node (node (lf 15235113123) (lf 981883686356729908) (lf 15235113123) (lf 15235113123)) (node (lf 126457663258818) (lf 918844288031850560) (lf 126457663258818) (lf 126457663258818)) (node (lf 16040911015) (lf 7231790286609372577804) (lf 16040911015) (lf 16040911015)) (lf 3219847)))) (node (node (node (node (lf 1204357) (lf 123151744991239) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 954865387127341114) (lf 1368103) (lf 1368103)) (node (lf 15638077641) (lf 954868682575216704) (lf 15638077641) (lf 15638077641)) (node (lf 16040878283) (lf 792710506137124876) (lf 16040878283) (lf 16040878283))) (node (node (lf 385055) (lf 1035930175722176523) (lf 385055) (lf 385055)) (node (lf 11745452199) (lf 819754096684089396) (lf 11745452199) (lf 11745452199)) (node (lf 941365585509941392) (lf 123158993551456) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1117028512710705334) (lf 8560145016600784257046) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 116560313360516) (lf 1117015860944044043) (lf 116560313360516) (lf 116560313360516)) (node (lf 1581237) (lf 918836590779252790) (lf 1581237) (lf 1581237)) (node (lf 1794139) (lf 1103509461182251016) (lf 1794139) (lf 1794139)) (node (lf 3490073) (lf 1071953475720118320) (lf 3490073) (lf 3490073))) (node (node (lf 6375596055) (lf 125357747929116) (lf 6375596055) (lf 6375596055)) (node (lf 6644342851) (lf 8043645209526441345082) (lf 6644342851) (lf 6644342851)) (node (lf 123710025113761) (lf 8559964864919107715080) (lf 123710025113761) (lf 123710025113761)) (lf 3244369))) (node (node (node (lf 4630618117) (lf 109962706092043) (lf 4630618117) (lf 4630618117)) (node (lf 15637733541) (lf 954873083708735560) (lf 15637733541) (lf 15637733541)) (node (lf 14698520779) (lf 9150620994035402981440) (lf 14698520779) (lf 14698520779)) (node (lf 909417) (lf 7010483405318030360596) (lf 909417) (lf 909417))) (node (node (lf 2214731789) (lf 125357210992651) (lf 2214731789) (lf 2214731789)) (node (lf 3691421747) (lf 1026926280236859444) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 8486511196778003169364) (lf 14698569923) (lf 14698569923)) (node (lf 1810621) (lf 936833390794637338) (lf 1810621) (lf 1810621))) (node (node (lf 1543675913) (lf 15302230044) (lf 1543675913) (lf 1543675913)) (node (lf 846779546229620890) (lf 8486367065097252634678) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 990912328639266970) (lf 1103469879702585366) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162407) (lf 936859779073704010) (lf 3162407) (lf 3162407))) (node (node (lf 2214830097) (lf 1117009263874179100) (lf 2214830097) (lf 2214830097)) (node (lf 125907840311491) (lf 981896881435787322) (lf 125907840311491) (lf 125907840311491)) (node (lf 15369789603) (lf 7674593206973476683784) (lf 15369789603) (lf 15369789603)) (lf 3277151))) (node (node (node (lf 188423) (lf 837768490630152203) (lf 188423) (lf 188423)) (node (lf 102815948431523) (lf 1035944474071318612) (lf 102815948431523) (lf 102815948431523)) (node (lf 990904631520952460) (lf 9150548940839411433544) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023669) (lf 855765298966937620) (lf 2023669) (lf 2023669))) (node (node (lf 14027071633) (lf 15302492171) (lf 14027071633) (lf 14027071633)) (node (lf 29140480991253) (lf 1035940076561678388) (lf 29140480991253) (lf 29140480991253)) (node (lf 1098999269653250196) (lf 125358687895638) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227907) (lf 8560145022098342395936) (lf 3227907) (lf 3227907))) (node (node (lf 50031738724379) (lf 864791188308672540) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216705583) (lf 1035940076695896118) (lf 69823216705583) (lf 69823216705583)) (node (lf 52232909938767) (lf 134701986283568) (lf 52232909938767) (lf 52232909938767)) (lf 3522869)) (node (node (lf 2885984291) (lf 136354743648284) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 1026940574290886714) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214782563847118798886) (lf 8191291192222633558024) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391859))) (node (node (node (lf 1663115) (lf 900819990360948790) (lf 1663115) (lf 1663115)) (node (lf 846771849111306380) (lf 136354744074360) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1827023) (lf 981901280690258004) (lf 1827023) (lf 1827023)) (node (lf 8523817079) (lf 7453178242589612261398) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 1008923973604081750) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11437512784544503578646) (lf 1026940573888233524) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287348809) (lf 125359358984288) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293453) (lf 7674728331454972461094) (lf 3293453) (lf 3293453))) (node (node (lf 15944730714125) (lf 125356808290332) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356162593) (lf 1026940574022451254) (lf 35738356162593) (lf 35738356162593)) (node (lf 8265145767599913156766) (lf 5903588682303826657288) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3440961)) (node (node (lf 160531180961796) (lf 1116991675178090548) (lf 160531180961796) (lf 160531180961796)) (node (lf 1646665) (lf 1026930679088742464) (lf 1646665) (lf 1646665)) (node (lf 8121032807) (lf 8191020978444014092300) (lf 8121032807) (lf 8121032807)) (lf 3408255)))) (node (node (node (node (lf 1335435) (lf 126450682527755) (lf 1335435) (lf 1335435)) (node (lf 10847144912192639614982) (lf 1116994973712973882) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 114912455598217) (lf 963875881829974080) (lf 114912455598217) (lf 114912455598217)) (node (lf 15973761226) (lf 909804096448970764) (lf 15973761226) (lf 15973761226))) (node (node (lf 1302673) (lf 102263037575179) (lf 1302673) (lf 1302673)) (node (lf 16040452263) (lf 7822257255745224917044) (lf 16040452263) (lf 16040452263)) (node (lf 1728595) (lf 1117019165116268646) (lf 1728595) (lf 1728595)) (node (lf 206716307161192) (lf 1044917583902081046) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 5838725143) (lf 126459138850827) (lf 5838725143) (lf 5838725143)) (node (lf 1531963) (lf 8264979114614571089974) (lf 1531963) (lf 1531963)) (node (lf 1558297154224275530) (lf 1103489670241091596) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277083) (lf 936853182003937342) (lf 3277083) (lf 3277083))) (node (node (lf 12819112095) (lf 116561923440668) (lf 12819112095) (lf 12819112095)) (node (lf 15235326147) (lf 9150449853951027707962) (lf 15235326147) (lf 15235326147)) (node (lf 1153045214564942032) (lf 693629115311538184) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3424597))) (node (node (node (lf 9463472261) (lf 116559776407636) (lf 9463472261) (lf 9463472261)) (node (lf 1450149) (lf 1035937877001551944) (lf 1450149) (lf 1450149)) (node (lf 114912724082885) (lf 125358017413192) (lf 114912724082885) (lf 114912724082885)) (node (lf 7449944113) (lf 7674584206371291693076) (lf 7449944113) (lf 7449944113))) (node (node (lf 3288473609) (lf 1116998270033264704) (lf 3288473609) (lf 3288473609)) (node (lf 3959873587) (lf 918844287226544180) (lf 3959873587) (lf 3959873587)) (node (lf 48933972254741) (lf 1117018066141511764) (lf 48933972254741) (lf 48933972254741)) (node (lf 1720444884563640414) (lf 8191093047033168429088) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 5972877321) (lf 864790088797028380) (lf 5972877321) (lf 5972877321)) (node (lf 12685107373) (lf 7822320307239519846454) (lf 12685107373) (lf 12685107373)) (node (lf 14832853197) (lf 134700241453078) (lf 14832853197) (lf 14832853197)) (node (lf 3309863) (lf 1044949469739286608) (lf 3309863) (lf 3309863))) (node (node (lf 53330676293661) (lf 125358687567900) (lf 53330676293661) (lf 53330676293661)) (node (lf 112713432342661) (lf 112162669314106) (lf 112713432342661) (lf 112713432342661)) (node (lf 1859779) (lf 7674638242969750470664) (lf 1859779) (lf 1859779)) (lf 3408225))) (node (node (node (lf 9740205138888510980100) (lf 112162266054667) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12550758563) (lf 125358688272470) (lf 12550758563) (lf 12550758563)) (node (lf 6376005711) (lf 9150566955237920948296) (lf 6376005711) (lf 6376005711)) (node (lf 2023651) (lf 7674728321559367811092) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 136353133035531) (lf 1543675923) (lf 1543675923)) (node (lf 169328347742228) (lf 8043735278220454035508) (lf 169328347742228) (lf 169328347742228)) (node (lf 103367511432038939215151126) (lf 1026943874973302874) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3514795) (lf 8560226086891635212320) (lf 3514795) (lf 3514795))) (node (node (lf 85232590957989897410068490) (lf 963870381587218460) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96114251522628260181950494) (lf 8043735279319965663286) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825364418591) (lf 1103509464806129726) (lf 69825364418591) (lf 69825364418591)) (lf 3522871)) (node (node (lf 11208532131) (lf 136347898544156) (lf 11208532131) (lf 11208532131)) (node (lf 15503794371) (lf 9150593969139103825978) (lf 15503794371) (lf 15503794371)) (node (lf 16040927463) (lf 5534689831825006821388) (lf 16040927463) (lf 16040927463)) (lf 3375481))) (node (node (node (lf 1206973497100812292) (lf 1008906378532012043) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3288719399) (lf 136350985601144) (lf 3288719399) (lf 3288719399)) (node (lf 6510223439) (lf 1117009269511618644) (lf 6510223439) (lf 6510223439)) (node (lf 8523800679) (lf 7010483406417541988374) (lf 8523800679) (lf 8523800679))) (node (node (lf 5704491029) (lf 1117010364661170262) (lf 5704491029) (lf 5704491029)) (node (lf 12282388631) (lf 1026943872423166004) (lf 12282388631) (lf 12282388631)) (node (lf 5973401673) (lf 1117019166726881382) (lf 5973401673) (lf 5973401673)) (node (lf 3244303) (lf 8560145027595900534826) (lf 3244303) (lf 3244303))) (node (node (lf 1279039888305635340) (lf 900825483422728220) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1441187619047604256) (lf 9150593966940080570422) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1004422578034032798) (lf 5903624711100845686792) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3178821)) (node (node (lf 99517413499043) (lf 900819992575541302) (lf 99517413499043) (lf 99517413499043)) (node (lf 57730333745221) (lf 954875284074168384) (lf 57730333745221) (lf 57730333745221)) (node (lf 1621361843598311496) (lf 6272586616372495335436) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 11542953995)))) (node (node (node (node (lf 1597603) (lf 9329164316) (lf 1597603) (lf 1597603)) (node (lf 12282290339) (lf 954868685662224448) (lf 12282290339) (lf 12282290339)) (node (lf 50033081278531) (lf 981890280339488832) (lf 50033081278531) (lf 50033081278531)) (node (lf 130857051963562) (lf 7010438369321756573716) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1433739) (lf 954868679756480523) (lf 1433739) (lf 1433739)) (node (lf 4362477585) (lf 8486340042399976734772) (lf 4362477585) (lf 4362477585)) (node (lf 6107586627) (lf 1026938377012428884) (lf 6107586627) (lf 6107586627)) (node (lf 16712130793) (lf 7010483408616565243930) (lf 16712130793) (lf 16712130793))) (node (node (lf 118209782145171) (lf 15301853195) (lf 118209782145171) (lf 118209782145171)) (node (lf 1414164371814563866) (lf 837769594705231926) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12765570287405265141786) (lf 1103469879568367636) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3440925) (lf 1044939574134636606) (lf 3440925) (lf 3440925))) (node (node (lf 14966579355) (lf 126457528238108) (lf 14966579355) (lf 14966579355)) (node (lf 14161633475) (lf 8043681238323460374586) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564843680) (lf 7674566185375712411656) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3408215))) (node (node (node (lf 10000375941) (lf 123156845821963) (lf 10000375941) (lf 10000375941)) (node (lf 1908913) (lf 123158993928288) (lf 1908913) (lf 1908913)) (node (lf 112713566560397) (lf 7896161336625625464904) (lf 112713566560397) (lf 112713566560397)) (node (lf 663601) (lf 747678907909849108) (lf 663601) (lf 663601))) (node (node (lf 9731940489) (lf 1035937872303685643) (lf 9731940489) (lf 9731940489)) (node (lf 12148170899) (lf 1026930678283436084) (lf 12148170899) (lf 12148170899)) (node (lf 1531272257522401300) (lf 1026940576169934934) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 17249018081) (lf 7010555469509138186272) (lf 17249018081) (lf 17249018081))) (node (node (lf 5972959241) (lf 963869282075574300) (lf 5972959241) (lf 5972959241)) (node (lf 1564735) (lf 8486403093894271664182) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 1103509462792863776) (lf 1826911) (lf 1826911)) (lf 3178801)) (node (node (lf 87046201075363972919820304) (lf 1035947767908483100) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125908377247941) (lf 1026937275755954234) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474179749) (lf 855758701897170952) (lf 128108474179749) (lf 128108474179749)) (lf 3539297))) (node (node (node (lf 1138699) (lf 125356405587979) (lf 1138699) (lf 1138699)) (node (lf 103915460059301) (lf 1008926174841929818) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 1008916276150272072) (lf 7449862223) (lf 7449862223)) (node (lf 1859763) (lf 8191291198819703324692) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 1008922874092453972) (lf 10403094675) (lf 10403094675)) (node (lf 99517816152213) (lf 9150539922645040398388) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577716439) (lf 1035953273251348570) (lf 16577716439) (lf 16577716439)) (node (lf 3211529) (lf 1071944679627096096) (lf 3211529) (lf 3211529))) (node (node (lf 120409073868947) (lf 1116992771199516700) (lf 120409073868947) (lf 120409073868947)) (node (lf 105015911309471) (lf 9150539923744552026166) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025195735) (lf 1103509465611436106) (lf 123710025195735) (lf 123710025195735)) (lf 3506491)) (node (node (lf 11476983971) (lf 900818893063913524) (lf 11476983971) (lf 11476983971)) (node (lf 14430101699) (lf 125356808847418) (lf 14430101699) (lf 14430101699)) (node (lf 131407143526567) (lf 6124985642184786214924) (lf 131407143526567) (lf 131407143526567)) (lf 3473785))) (node (node (node (lf 112711552835717) (lf 100064014286859) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243499) (lf 918834391621746740) (lf 4228243499) (lf 4228243499)) (node (lf 114912858317001) (lf 1117010369023246422) (lf 114912858317001) (lf 114912858317001)) (node (lf 7986798647) (lf 8781370837496880168982) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801187861) (lf 1008926172627337306) (lf 46732801187861) (lf 46732801187861)) (node (lf 16577388695) (lf 1035953270701211700) (lf 16577388695) (lf 16577388695)) (node (lf 6510288981) (lf 1103458883646619656) (lf 6510288981) (lf 6510288981)) (node (lf 3162391) (lf 855780692129726512) (lf 3162391) (lf 3162391))) (node (node (lf 2214846491) (lf 981890277923356700) (lf 2214846491) (lf 2214846491)) (node (lf 12953559217) (lf 125356540411958) (lf 12953559217) (lf 12953559217)) (node (lf 53332689952801) (lf 8559955857719852957704) (lf 53332689952801) (lf 53332689952801)) (lf 3424585)) (node (node (lf 15369347237) (lf 981884785868357686) (lf 15369347237) (lf 15369347237)) (node (lf 48933703852041) (lf 1117004870659801152) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835915977) (lf 7010483400919983849484) (lf 136904835915977) (lf 136904835915977)) (lf 105557411463179))))))
set_option maxRecDepth 524288 in
private def p33054 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b47af46a38cca1a8a264c6690991020e0348082810301a4040408780d2021a2e3c6670b8d171633385c4899f19a426744cb8cd2132a263c669098d133633484cc9e9f01ac7a7416380d6058a0b0c06b02c1059e03581669f0b0e647c2509f832a408284ec06301b205ac0a9509b8b6e008284cc195024541ae34286a28e7b1cdc39e474184f202ec84c473b8e821cea2a7c54f204e046c2a987070ece0d5a2a7c5510a9e41ac1ab509986de0a8284bc5730aea4256254852e8ecf1ec43b350198502062418c901906ae1cce39987d50ec51e263b4878880e70184058802d00e51cde3ea872d03dd1b4600586d10e6d424e00e83cea1230bf40914f65832a02a237cc03d1ec90856028821481271be4049507981a241e2847c0d1210140ce8198076a11b25341a38962a11711c405450898382166a3a2c7450125421e13e9018a10b034484147858fce1e12841c06d050e02a2379c04d01261bcc3f286dd00ae000c80d455d8d6a1572840c465015141fe3c5847ca0fb0fd423e507b88ca15da83cc463015141de037846101a202a283ac02500ed1bf637e8092a0e71ad41ab507181261bcc3f286dd00ad41be3798092a037406c10a506ba0d6024a3e7c7e90f9e1932836c39107c91d163a28218a0d71be43b2c7c70ec941a63818714a047002c04990230d951dee3ea877aa08f03748235033a066024a37ac6f50125419e82f8378a0cb12742a08518849301941245063868a0dc2830c7ef0eb71fa43ad505f8fb61dba368c7b10da1417624d850520191b5e36b8798a0b712542c250598cde1a5a7f1c7ef0f4f1fa43d347599fc61d623edc7dd0fb51bee37d80928f471e8c3de87f28f2b1fa43ca505785620b4a82ac0c103813fbe1b88fef0eb1414e7ff82d0a0a319e42a486baa09f0ac4168504d856e0d3418e504b81821cfa3f5c7ed0fd6400a824c467015140c605f9030a02b025c04e9014a08f068417d8122a0830ac482050458496024c811873a8e731f9439c50438faa1cca370c7d50dc1409e0278093204e046a820c2d11fa60c7281fc7ed0eb140f604c81c0a0773ffc34b4f9580723e5281cd0010d2d1ba63f386e88d9b019402886cca06f1f9c39d47458e8a1cca817c051205d40d603480c501011b360e986cd205d40ce37987e50dcd40c6034803701011bde37b8092a05f074c10a502d86f60702366c7310d9a1cec125502b80e60a8437487418fce1d02814c06f08c202a2381c7d50e05409e38187458faa1bda369c6d30e891cfe03490148dff1f9437f46c985421cfc364873904951c5e3e38716a03f10241e5472fa03e1cba812c7e50e5d1c4e049871320471f9c37a502181ba048a382c7050f8e1cd280fc7e50db940763698736a0371cdc04986d30df505960358164a033074c10950178542024c39f87e50de5405601f8080a0273d5434a416980d605a27acc66f1eb10d96237859686c70d940518362a023141c23c85f51f651d5e33483b30a7a131a36cc6d90ead3f4e7e9875883c707840f18662a01f19942ff86a2a01b12ec805c7990d321b5e36b87e09ff73f9c7f0cffb0fd51e960d985848db73f8436d87590f4a402618e864b0a31401e0a78174a00b1e6415886d70e9a0b4a801c66f0d753f0e7e18758a0030b4c7ffc7d90e931fa43a44ffd8fb21a6236ac7db0daa1dbc1b84ffb8db61f5c34c4ff9853a0dc27fbc0f105a53fd632582d29fe719bc34c4ff19f1200827f7c6db0ed53fb63cb84ba9fd71eec36b877106e53fa624d85189fcf19ec35d4fe583760dca7f1c6db1fc31dac1b94fdf86e60bbc7eec76b0ea31fb43a84fdb8b063f663ca87e90f6d3f5e24e85188e971d2c1b986d50edd3f563f58fd38fda1d1a7e8c2af05a53f3e29b86b09f9b046417747d18fa219327e5c71f0f2f1f743cb4fc98f4a1fb438d470f8dae1c3a7e3c7ed0f493f163d28fc38fda1f5a7e0c6d50eaa0bba7dfc4d51f7b1e4c3cec7ed0f393eee38f8fb98fba1d2a7dbc11909ad0a7e14f81b906f13ed629b842f08913ece34a8fb18b0612563ed87dd0f711236246809b0929170633385c09f5f19ec1a382ec9f5b13a47d5c4990971076e0ed81d9065d097e0ec825f04b13ea627084db01dd3e9e16f80e1020d3dbe1cc8f6e9f4b03740834fa38ba6198a7d0cc930bde32427cfc337065d3e7604b809b0ae515be23781a309c215ba7cdc33b0d613e6604d80a503853e5e1f3868907c93e56063805c9f271f1c3824f9187ce3e3e2e98f8d8bb2198a7c5c0a100413e260ed81dd0cc53e1e344846907cd3e1623483e49f071a8c341868507d93e0623980a89eff038c2594f7d8a7611327bdc6570cba13920e5c53b08a107160e5809703893de65148337172d3dde2c78f7588ca124a7b9c0cd05553dc6146862c9edf01bc23484348b1b16542c986b08b1716342c586b09edb13943448f6a9ec701bc1c98f629ed7118c204857187220f9a2b6c571014a15b27b0c4631ec13da60cc858f08ca15ca7b3c46308220f9a7b2c0cb082e01727b1c43708c210d27b0c41109253d7e0ef82589ebb194c7adc53b0d61120e241848b01513d6634b8f578d723d563eb8f538fda1faa7a8c67309f21a627a7c0ed02c53d3633a86989e97129425380209e931a647a3c64705a13d1615b834106353d0e0ef828f04553d062a08f3f893a145a79ec4791919) (ReplayFast.packedGroup 6 0x218629989250cde018c032853f0abe23cc77c87ef0d763cc4447834511621b0c8a086b106723aac430911b0e35450603180650cd619a443088e5056213ac24c832109761e5c3ae4f31924a14fc3378ef90fde1aec19f806300c2205c0bc871f0e363ee481f8f3122820ca41298844a29b16ac30b5141a22e2112798c2ad05764502791c33f0655149e07885270fb23be638e8eaa9d7b14dc21785288a4f249429388e509fa3fca705c7950a923852293c527124a382c25184a12262240c47987a70a8a13c470ac7b70b05382e078806300c2205c0bc871f0fb6452c2838e0b117d149e8a688e50a4e13c428388f3117e1284705c75711a538261dc85c08a4f249433785270d2a1f6438e8ef9102d149e8a688e50cd2249402f806100ca3cc470a89031e4614fc2a4857f11e6149c29a84a30a5614a4023839301be008475e8e0b1c0207940f381df21f6198c70483250d1a384443d909f05d237d275ec0df008e10fc04180970182058412b8ebc8a4f017c031806700c201948ad8526a21b16bc0104f23924a19bc8ac86989df303c4031806102f13aae0318061229d3856492866f00c6019c2a2910d0a35149e77c8f231c2a3aac263803f01be149c7a58f4f02ce093c80a515b80c6018429a853d1c2a3aac01f808301be025c0b14f318bda4534472847500ce01841d083f3117e106c01c8f31098e1d5c29a8f6f1c2e02fc0414f318af2249403384a307361284481856d07da15142348f30a2b31f5c7a986350d6d455e2a2851aa263018c0338497094644c28aac06300ce44248a9c49b1fdb3fb43d451518c960c828a6c0f100c601848a687d90e3a453e0bc8816a29b13f48a5cff3124945261da8450a28f0a441b3514583f60b928a1c1bb0b1144ee89d82d2a2830b4c430513f8b5e16b4010513d885a008289dc6470d3144e631d8588a26f199c358511780c6019419b833d222d44d60d4859aa2670cdc35851318a3a240a897d05f06e5449e8938696a25b1d7c43088170e4244ae07f8178a25310bc46951278bea22fc48b83b9098d449603180670a6614e4481910911c9448e29e88d2a24340fc38d511f84a6186288ec5ab0b85446e158903f064144661298328a22f223c430911585620c82889c06300c244460db8176a21f4194886c7a922171f6c34c4323856e0d34191510989361472840c069018202a26e1c5370a5d36f60218082838f033c0e34db39b8636cc1428dbc8dff066406790808dcf1bfc3735107805602dc1fd8056a20b16c430b5103805e1f526e1c27b04f2370a880c037010543fe2b484a90a51167e0cd80e502c1148e2918f4e8b33167c3538598a1fb12a4299855f0a5143ee06f819302c143e61c884e1218143de0b0816501da14a287ac197039143ce269811aa13716e484d50f1803a038407183ed0bbb17742f18662a1df028c0e050ed85160aaa875c39d0736198a874d0370491439e3978214870f3e0c1e44383870e0e0c35850e588c60f9a871c4a1098d1ef63de87a90a2d3d9e2e48f66a1c3126c28b41ef8e5607ba86fc46f07d9437620583e6a1b7030c39f437f86fe1ac286cc04501ba0b8c08350d7832a0e140e050d5851a0aaa869c5ab0b81434629e86b0a19f0da4160832e86b70d6c05450cd851606948474f81834a3e0285ad0b50c59432e2d8861ca19312843ab50c79f060f32862c47320e93e0614c8f80a18716ac30e50c188de0f9285fc2b1063542f639b86eaa17714f426450b988c60f9285bc2d10e921db41b850b58bba1872859c099012e0d9a858c2670d6111160628445010542be1c883c8a15b007c1e550ab80360832854c2bb0592041a853c61d0b5616e410650a587220fb21b0c1d3204a1ce4109824905ce0c5c1b050a39f12083283ec6e100ad15c62388570a05b065c8165075853218b20e3c58f038d41be23183eca0d70684810503381c61d5a815c39108160f3280dc391079540661c883cc8d9301940e786c88e7b073c39e824a9f0f1dcc1b94f83872e0e5433147ed85320da23f4c19703811f9e3a887468fcb1eec2c147dd816200b43ee454f8322153a364c2750d911f76030902a8fab018481947d380a2406a3a2c0510e891f467c384e48f9b014480c47cb817241f22aec45f0ab91f263328f828f8f018483a46cd84fa1b3202bc04d00ad054e031815284270144109407780c201da125c06504950556031815482af018c0ab442180ce108210bc051042d086e028821a8433014410c411b809e046a211c067084501d60308074884b019c21247c38cca41aa3dec7dd0fa11e863ee87a08eff1f743bf47558fba1d52386c7dd0e191c763f4871c80171f54005472d8faa1cb23bac7e520dd1b1e3f286c68ee71dd43b947618eea1d823a7c7750e9d1c8e3ba87228e231dd438847bb8f7a1eea3d5c7bd0f551e663de87988e431ef439047c18f961f0a3c0c7cb0f011b3e3f686ce8f671fb43e047698ed21eca3c8c7690f211ec63d887c88f8b1ec43e247af8f8e1eba393c7c70e4d1b2e3f386ca8ef31f9c3bc472b8fce1caa326c7d30c991b3e3e6864c80171b3c00546cb8d96002a363c6c70015421e0289086a13b05fc84e50a18d06403a7d3c0451f4d097e036825e9ec3032c7b04f77819e3dda21ac06f086902260348088810b01a404245c38cce170a172c66b05c9096603682589ebf)) (q (ReplayFast.packedGroup 6 0x1f4a7eecfdd06e5487632e866103d1486e1609219866e0caa90bc1cd0506085290ac47d20fa1e3a909c037017e0172908c0130032007c907cf4b09951dee3bd8786a41b3e2c1f3520b88e20f9a904c5b10c3d481e21f9205872610d2901c51502ad41ce0c8828520e548060c380db023547fe04a8393008e008287fc537084e43fa8fec3c5008a17128fdc7970edd47e6067859aa3eb47d43af51f7a3ee03d407d89aaa3ef251407b8adaa3eb1eac28c51f38a323f267e48176a3e30ccc35851ef894247b63468662a3d71b0c7cd506fa0de106a8f4c68d09c946d632286472369479e0cb8290a3cb19bc34a425f8b56430c12f8616a3c710bc22751d78b52475a896c5c30b82012489651e1857e040c17243bd8a8a145a1d5c3ab077a0082849c00f2125477e1a38372a3bb01bc03690caa3b702b401287d4a1cf439c02b51d981ee46ea8ebc5fb0b81469e050809500de01a48d3453181420274037806b0cb215d429851d5890a16828e6c06f00da430c0348019001a47328e9c6210d7147463ec874920ad473e0d48174a39b113c22684850799472e16991c98e9e1f8c34c51c7855e03d416951c58a7240328e1c34d1eb147063ec8749209d46fe27f91bd893612ea8d7c06f00d614d48d74fcd8d023f328ddc49909da12ea8dcc681023213b407b84d71f7a12ea8dbc49b09fe03ec8dac4bb23670b4c8d8c74f0f3546be251852ea35b01a4036826ea35701a4036823704d917462e886629bff0cf40fd826e9bf337fc6fc4fc18cea46aa0b7ce4f02de38426ffd19d1c5e05bc6ff4753863a1d6c3a94e9f9f821fc26fccdf91d3d46a68d482eea3570bbc34c91a98db21f8a19cc66b0671469e249844ca34b151428c51a38cea0adc16987e78fce0bba7efc675056e0d047ef51a18142027c037806d233f42d430d4df99c5205c46fc519d82d605b46f2519b82de38020f2c1e503ce198a8ccc575012e12428cbc0d1092143761c890dca32b0a040c886f69adf02c405d8d6ea32707340f6455b8af6156a8c8c6770d71463e066918d832e02a28c5c0cd033202a28c4c47107d5461e231848ea30b076412c4f4986e61db43b787490fb63d2201dc03b00b91fae3f587d6a3070f5401051819e8609128bfd12f1e9945f66f681371bad45ee7f1851885e7033c0608dea85d70bac32382f29d230ffc1fa8e90a2f3011408651778bce08aa8bac6bf0d6145c60cb9170a07b0dec0cb903d06d1054e0c380db02a50a460368291015145ce06b80db1bb145c61458368a2df0124010516d8b6645ae345866285530aa419d807d04d91cee13a82a10e760922125c275039e092a8b4c19b01ca04aa8b3c46f07d521162348844a2cb3ee43b74ffb869a3fea8aac49909ce12ea88bc5491dfb414477dc5851c2f1eec3f949258d821ac2490c539098d245e254852a821f037c0b0410b821e003c08548d38b560ed42e045278e3a1eda1e8c3d10a4e248448b86050b5617041da88d2921b0e8425c4903898e19742e048f389461d5a472c29106d122fe25184c684bf0a4c12f48b1818a12421e8c52712420f4448b887b8b56181c2e0484587320f9a40bc6070d450f4646983d111ca0efc48b43d191a6211440b80f1117e0f4448684fb22aa385c217890287a323cc29389210cca1afc49286b0878f0f1c00983d0902f205c45f887b11ca445c48684fb00c222c489884791c3210dc24648b1902e22fc43d88e5222e243427d8e1711a5205e45f887b11ca445c486884509f623cc293892100ce019448b88d3102e3bec22782610c0e171a40bc8bf10f623944799117121a13ec4228925122e11e44698527124219940308efd08a21ac423086c11162124c0678e01036e205a77ec43b0a4e248433280651dfa098435886a10b8d385e03380611c2e110c23c8f2e810b03140425131808610fc896c3930791448e35186570b85445e45f887b11ca23cc29389210cca1afc3588845124b018c0309117067a44b2479c8f3121a14ec46948f380c6019c4799109124923ce4798925920614dc46948f38f4e1edc27d89250a8a11e42c1487ba246458448189250992125c250913111e61ea433c85510f4213dc26b852712420464186887aa2c715142c251618a6a128c264515b885e43f2892c2bb065d149e29389168a3f154428f4f3189321e5425c45278a4e249479887d90fae1e543d38f5322b6243489288d322c2240c8b188e50b5644a421784970952430c30b88f3052618b4275846709720e847da5163a262453a8b0c06300ce442428e88e5092e453a8afc4a3099945761a2831ea2b73cc43ec871d102e018c03081b302ed44a629b866f0b5610bc29491290c2d456631086b6a29f0efc2664f31a29e22fc492866f1e6224342838698a29f3cc44868527124a19bc34c84fd09e2239447983b92297128426551418772133a798cf3111a544a6310853f0d6d449e157911b868e0bba806c4a109913cc6293853b22963cc445f850111ca0efc2674f31924a0ed486985ed20b10ce619c86b09df30efc2e2452781e2018c0308527229d21863ae8fb920ad149e38d806310c2240c0338fc70a3a442447284970a4e2434892871f0fb6249433791269d57094c7cf488f89d64032430c0f100c601844308497094612a447288f309d612ec3cd8723229d2186293890d0a6603c443091290a51) (ReplayFast.packedGroup 6 0x22fa9d9c5490f494ec60db8584a75f06cc0ba533f8a8a4cfa9d6c0f503624c3a9d5c68b0b6a198a9d4c5510a8a331a9afc2c126be037c19753a7878211429d2c2c123dd4bd60db92f4a747154466253a18cbe0ca29cfc5350946131c8b08393008e0f2a9cec5af03ea170a64cc66f0ce232629cdc6890cc54e663459284a72f06dc8ef53958a6a128c024804509993c8e80181471e451b5636a8696a7270da419453919f6247929c7c347216d4e3607d84ba9ffb0abc3e78ffca71703ec98c5389848e09ba9c3c1b7261d4d7e160832f26be058a867c163219e0cb291fc7d901ea48fa9c2d1b3097d4e0e2a486b6a70317cc27a93810d311ece3d987d6a59707ac1d092caa7031f7c3e085cca6ff19c4545510d8b8e170c1e1910c9ff30cfc7fc531789324c5c7e85053a0a63d328e7c721239d4df68d992a6a6f71e6c38881408113010404453798c424ca29bbc2af05a14dd627584fd19894dce677937189fa4dbe07f9318a6db0104041536b853a09a29b4c4fd26314d9e2308596a63346d498c530f868e4c3a888c7230ee606dc19b8f9f0652051c19f911106ea01c414e826ca6cb07ac16853638962057c2954f879f0e1fd2867c163219d4d8627589b4a6bf0b041af8328a6bb19bc33b8cf6a6b73e7c9acc329033a058a9abc71d0ed9414e1579052a6ab01c48885353a0ae0b4c1578b18a5cf0cec9735351829e263a980d3010d314d3e3198370a69b1c740bd534b8d6e18c42c153498aa2145a9a3c1b313054d16285850d18b54d0e0528368a683191435d533f8a9232fa99ec75d221719bc885533b8676249299cc0df020d43ee87d859aa66f11e42c45335868e45fa999c7a71c294cc600e801302194cbe24380a8a65719bc99551758cca45d2996c4ab0041419e8338698a65703ec82e53298cf60d1c35c53278f561fcc35b4fd39fa642fa992c34520b23f0c85f4fffa0ae3ffc82c52d78bde490496b87f0a6473f44990cfd50d714c7e2fa8694a63b0ed48eb531b833603940b153198d321f6495dc7490f2a4aea98bd1b109754c560f583a10b894c4e829869aa62318f41b8530f8e963f42986c5fd0b814c2e0db817aa613181c96947698bf21da2920c67724814c1e11e8270a60b18fc3198e62a60713c42838c3ea60348fc3ec52ff89360ef297ec02105924bee2568662a5f3151492552f7a2ca0de297ac37920be1a5a979cfc70f69223e24c888e924b199449252f18146072224ac589092a1a6a977c7e10fc61eec3b992ed8b1218fc1bc52eb8fd61a62974c34517b93bf62a484e7068a06dc77e52e7854a09c2936c4e701fe06dc9369154a5cb12142cb52e3876a1712970c5fd0b85223e339888ea5bf121c1db8450a3f747ec8aa5245a48a3d32800c2af01fe40047a652dd87864b6e10585c4a5b318bc35c52d78fb641628c8c62323214b560ff85c4a5a707fc2e352d189f613f44c952cf89f613f463152cd83fe170a965d255097d4b260db81748a4f06dc2c4852702e94b1e30285c6a58b03fc0db8e32a58713ec27e84e7189d4b061538270a57f0d3482692bda0c21ae21c4c1a9067e0e2295dcff50975485605c92149ff719ec7fd519580a246528ccc4652331156e22b855aa1e311c487852b9805a01da901c18b2405478e29b91e2a3df19a48f750f3831e43ca8c9c0292325461e0689186a31f0a2c8c751b9893246e228fc49d0a3d15760c8855ca4ff115493f446b833e11aa8e6c53b239914c634285309adf02dc6b75177852e45da95bc3471fcd4ad60628082838f06640e350d7819a435a3e3c0ad0f8d4a9615d92a48a47067c2914445807e11127afc28f1ebd4ace44692b180c6019488a52af88e64ab614980a8a557018c03384970946147447e52a98bf21a8a953c0fb23754a9619a8328a5470374007801d079a48f41e552a185760cd41954087818a021a94fc473253b06942b95267893213620b7c16f1d51466e933919b1d454a6e29c84c8a53319f4339867919f94a5e06880cd0b314a562f885f519ed4a4e55f8c4501fe263a948cda51b1e04b46bf528f98c617bc630528d839a0a041095101817e4402945c03901ba0422944c4a30a554a1e0cf810e816702cc22c87d4a50b198c7c192838b6a0082809c66f20261ada940c391217149fe1c684248a4b175c905446b88d614942b9527d8b6e10b430b527b84a609a293cc72b0e6149de0218080a4eb13b427984f9196149ce0e191eb038149c629e84cca4df126c25c526d8f2a1edc2c44fe19fc21ada935c6d50d35498611f9260a4d3199c8f5526782e205ac6fe526586f21624931c7bb0ee1498611b85c2a4bf14dc226525d84c2020292dc65d09991da62d485c08e131da43845259839a084a92bc623068e464292ac79b0e9e0b5a929d1c5092549463398698a49f074c3e9524d8b96485a817c27d205d492e3f59058a49300b43ea52478cea40ec7e851c9a392415a922c7d90e923f42921c5a90b85490631186b6a47f1d2416b523d8a7a403291dc64b0c8e135291cc1331c45453e250853d229d48de33786b6a46b10bc30b521f839a487a919c345200547468e8869aa4631d2c82b50b7855e42da917ce811b5604cc75a522d84361c1408d4d8b9b1604b46bd522b8d761f963f287f2a4530dc4913c7730fe948963a482d2a44704cc09c8e20a4433ee43dc521f84ee))) (q (q (ReplayFast.packedGroup 6 0x180435154f181fe415aa77c33d0d610f2602383c8a093033c82454eda00e53ae7dd9056a25f44bc34b54e98562539e07a91ca9f97126c07b84bb1f96401a8b2d16529251fae3f591e4a9cb15147f354e380d201bc22754e180d601bc29754df908a439422454dd823e536ea4c84e4a9b308b418054d7a822521aa6ac3450e95534e32c865b01dd53461df85c0a99f1c543819200a99b16a4a65c68b044e4efaa64c5ad07621702a63c345152553162d781f5043e0b0c0f454c384620c02a60c21f03d1514e33794528bcb179433153ef8a7e166a59dcb3b27dd52fe25184a702d152562d781f90b85512624c9448a75302649784cc1a752330466d5465a92a30caa03c68d280d4a6694c946498e3142c63854bd8abe245aa5dc55f0b3552e61d894b7894a1332a5ac6470d754bee34492faa96701ac036832ea25b453421b912ca93b01bca4e54b1834a0caa4f9c347068a27caa57c345063952b62328574a9570d0454753fd8cb24ff28f6c4a923d952a6a2d83e4a94f425c29654a5850e0a3430c54a3867e3d62a50c19b0249527e0cd80e5024552761c98020a917522c5d085011779522e27e948aa937029c12c5239a93638cc91c8d7ca9374c0c6c681391cf54c0e096812f1b410e7e1cf843496774c0c2838b3a8e971d2c1685441812e5102289c75b0f9e144c18e5453a532514aa4cc46f07cd525e76e8dd502663a5a893c67b224d52565f283411709524e1a283729e173b6c78e836f1e152cee59b8b3b09fa2d028d4c66f23523fcaa3ad4751c9d51c634594110cc52cc6a388b30a9230d14586548f87224832a46c39129054f6e28593daa917141c5cd548981d2198aa43c68d25f5521651984fd145d520e15e82bf004150461619410a90328e453484fb14a151fe05283e6a8230b1401050618a0a142c6214f578cde3d5a7f0c66f1fc12cc65cb834d166133062a48cc0996732cca088cb0863f0d1435d9061063d30568f082e5057a0082601cc03182951ee1d594798d1a12b416286628e6751eca3c8732a57b0d1495e831ea8fb0d141a38b12a7df4fbc5af53e9a7d22fcc60684fb18494fa69f4850109fa2fb2a3dcc6b197a13ec67a54798a0213f462f4b9d8a022e72a3ad4751d1551de1a2831aa8eb04bc6df541589fe5052a39cb8b069a2c92a38c347068a2c72a37cc1d0a8a3092a36c0e101c6198a0e4c09b014a0722a35c2b1055e2c5aa34d1c120b1519e1a29190a8cb19c4669546394f60d34548435b86b20d6aa30d4630a065182a31cca309ee312260acc151819300e2828c02a8c313b46284c0389f2300aa2cd4590a0613b46274c1589da3052a2fc5050a1a28baa2ec50509f2291aa2dc6890bd5516665084f7188d515e52884ed14b5515632c84c6a8a719dc66854518132025c1b4544f87220fa27dbc5511f6d51363618338a8970d1c1b84fb7893a3edaa24c67909ae1adaa23d2270d7151161a38f872651403e34186bf201d45ee33c8551093a45ec35b54438d7e4752a20c09b0aed50fe24d849d194112262448481015150f627c8cc4a6eb4dd42788c9ea8771974a1cc4a5277d50de3448663250716cc94154358f2612eaa19c3ad09991e8e33c8119256e135e3d184d69e471f643eb87a71ea63c8c28c52eb8cde4baa885d05122161fc2887c4f1221d50c60f98201004150be7e38fe89ffb19d47fe542da36212f27d6cfad0e8d50ae33c849d0aa245ec35d5429855e03ec16954278bfe1f0a77dcefb0d75509627993cca8473f948b2d16505a550863a4870aa83f0aac122532f88fe4cbaa0ecfc71e81506e30587c2a83313942378572a36703ec8d9410d807e0432a0bc2af236d505628484f3187d312e28184ed1895504e04d85749eaf3d5c34c54118a12311a887c673221d2af62818abca81f18143e1540d81d2049aa05c0a509214cce9998516a813025c47254078956198a7d6cfc70a31382e27d8e0b1f5950167ed926ea807152492048e5865e2394195537d81f64df2a00c33f23214ffe1438328a7fb12a49df538b88ea14fc2c151bf81f646fa3bbc50527151b1e363877707494fee29f9236a7f306ec1bc53f78a8a4ccc1de500b8cea402c9374fb19f621a629fac011003e0f228b5c6670b5245aa8d2c49b23494fce1da93d2a7e319ec35c4cb389fe140c62e47339966141c62443558e660d529f7cb7709f62d029f5c2af0cea0bb284fd09f1ed94fa6603850717d14c0e5ac850116754b0e9f592c326064fa29f6d3d906514fae9f793ed27d54fbe64e8cb109ea310a9f6c4eb0a02312a9f5cc5d09d2331a9f4cca109de311a9f3c66f0cea19c45c153e588f22ada9f1d0650a824cca9f0d3e115ea150457553e18a92151457153df86560cb403693d8a7bb01ac036832ca7b713e42868c4a9e334f6c78c85811d994f6e2be857b1d9115fe7658f170afe3c729ecc2c7059200829ebc44f27ab031424953d38c1217029e8c66f23954f3e322851ca79b15049998f409feb3fd428c53cb8a9213c43f29236a7931a2c11385a90bfa17aa7fbc4970c963fda9e3c2ad05a14f1632c86a2a45348a435c53c38b5e16a490653c18aa248da986c5a926194efe2f5847107c94ef699483472451404e2a484f120254eee1dc91d6a773154435b4ff79fee13329dbc1470a394d2624e9348a76b06a41ba528580420b1c94248bf8a6a) (ReplayFast.packedGroup 6 0x28404e806f00d6529a298c0a10032005400680170bda477490683ed0f861a9c29890c90942131c1dc88d08a6317b400c91dd01420fb43e185310d525704188830d00da01a4411826d046e09baae1c06900da1aa413755c1814200642f691652a920f9480783ecab7b0ccca59520980de01b49045165ab5e24723f3c68102321f9a420c2b122c920f616094b2906f01b4035882785823e7a411c827107a208c41b9417108114c6050809d00de01ac2988e9f0d461a9ca53453180de01ac32c95bd0a6156fe2ba95bd8a6614baaddc6a70f854496036806b066a4492adcc84521ca1132adbc01f003a0b2a92dc53d077e496c77c55b5803a12bc6e1956f0a5156ce19b825d05160cbc0ce80a8884f109c2b08528ab6316ac00e82530592447c8618f9f08da057c21a55af80da01bc86152db878a4b6aad6c253066e49ecad5c26f2b53030c04155a78b5e07e477c55a583fe3be2193c3270cc5568e1a29447292554461a29511292556862369074ab3f03dc49f559d8bde2bfa10bc1cd042d40ee33a903b26ed55e621d80c52af1566e33386690cd647daaccc1cd2b2f09dc10a5595887e0f3aac9c4431b795646036806f0c39563e33a912eab1b199c3349018ab17199c3328669196d0d562828354995f142c6575589935e03ec4a443558cce19a42f78cb484330a0417483550431561e3458300aa5316c430c49258a7a2492a80c3411e8a0dc4123936aa9af107488254b1a8da0082943cdc3246f4a1c29450ad802242b2782c3f51e09489e078900ca3f314f41df84c6a19b535c010477d833e52c21cfc4a9073d1016202877d24dd42f615982d2a0fb09d404950498cd25402805c545246d3ece33985411f65135e33c84d70d753fbe24c867920a2152427384d69f7f14cc0b1477b871a10843bd83a49f4f128480684c7008e3e9278cc4fd201536ae8e285391b0b011c2634c319f5612647df4b2f869a0adc18d41ef83de1cc23fcc0df01c614aa3eec06d05264122393cc31172a0d345974725830602f437e46ed88c60faa1bfcf4506823fba0dfc53d099d060691391de82e347e42cb408f9bda38ac0b68e3280eb00b485e92b880e714e433491eb1e3241f403a8073011d01d61bf907d0a721b0c0d4859b0b4205c478c857906da00b405787f900ea43343768727037e060c0c08d89027e3a2a1bfd07d02e23c641b685791b0e1f74039c0730e4a011c0b882e3020e006caa583bf07722622039c1a91e321c9483e86c30a7216842cd8465098605c41b6866906fe361c2bc83ef07223e5c0398d85011d361e6c3813f02663a1a6c3cdab1b0d36161718fa71f1255a433147dd80e6023e6c2813f2a5101ce05780730fba1bb40478727037d36ae09a8db89b0b36ac09a8d84ab0b006c083557b80320f2aa9ad46d020d41f60d486c30a721684a9a859a9c5b079412c47259e3206a436185390e4a04ec2cd9581247138960ce832521ed1c960d486c30a72168478c91c50d865614ac3872502fe061471294a11c591c9636180af1e3205c4abd9585004a0db42bc81bf20fa1c92ac3c1332b0204fc71155858352560cac08d7d1ae704d46b955838a72166aabdd1c52af556068e285390346132425381249c4b06140c08e24aaff143c0b1557d8a721b0c33486b0aaf70fbc940557988c2123aabbc5b10cc555d6204928082e314e436181a902e2166c0238f190cd247c4943833902da360608380dd2aea04fc09a8d80aaeb365c0998e7082e34a6c0d48f1902e205b436185390b36148c6ba813f1c55559e0079566aae70adc18e55718c5e3f82ab7c19f02c155b60d18128aad7012401083b12a9537de03280631bed55a62de954a8e77073c39d46c99bc637743648de0aacf00741e54f1983521b0c29c8f18aacb10dc2474f198df216822bfcf190afd558e2d485f90b85528607294a0aac304a40938097001e0172aafc46907320fb24bec1bb036625f2aaed55d184e06cc4c3555d837606c44e5555b88be11642c1555988be189aaabc04f00a20bc2aaac42f1b85554e06e8126aaa30684094554f81f648929b3c56126ce14a2aa6cfab0dae4942aa5c0490419552635f87c2a21713c48855547866a0b92aa2c0f12535550e330865b09c9515ea2e9456a387188c2f791c2aa8314f4228553f854a49ea970c5ab25c154f62198528aa770124a4e48b1887622c274fc6bf0d450e0e33d8e9f1fcd070e0e181c10a760e0a838c04d20e154e62ed90dcaa6f01b414780a8aa6b102487c41e784b2079c30b5533818a118421d8083002610d2a98c609223954be304952d8b564b32a95c5ab0c315446a88876ca51314d4944477d8f2a1df2a94c1331d01549e8d89154aa4b02dc02b55238a7e1612a90c5b1223d547e33c8e9f20a154767dd8174aa371c849645519a44e524aa8bc3412a1954563f087bb0c7e1622a89c41d0c2d54463ad950ca0cb053c832550f81fe3f42a86c2b10639542e28594e6aa13051c82655078a7a131aa82c0ff097d540e0968372aa0314d435854ff856e0d041765119866e4462a7ed11f04a64e82946c3b9117d1b460e686d125194b9629d92e4a88714eca21527b866e49ea95cc0b1257152f629994bc8a9f013c2a7436184fa0d82954c68325514bde97b9056a9f714e42d051b3a54e0ac48d954f983623f2aa7bc0f520ad53d601c805ca9e7)) (q (ReplayFast.packedGroup 6 0x138c6f885d907d90dae8b48df308ba005401d86fd015202ac2ad8de50f16377c02880e51bb2018c07380c901aa41dc08f8fa906d637bc18b818b0e26480a83bd1691be6117420e801500761bf405480ab0ab637943c58ddf01ca376407480c901aa00741f685c920ee56fc6f751698dfa18b468980e701d2177283bc05100c6062c3a2809305ce1c5c1b5831724051bf637e80bd20ed1bf62ad8de50dfa0bec8b446fd88d203946ec878b1bbe37a422980630192014437e8789290e14542378deea90f114c211455b8ab611c42ad80e901ce344c2ee862d0ab549feae5860f2ba141fe27095ca8ab7005401d855b015602f4054907788c637aa2adcdf301ca37640c4878b1bbe014403180c91ece40f404987af20ee13440728dd90312007400a803b09c237bc6f686b50aba156c28785151bd637a4872932f1edd41de0728dd900c603240c4878b1bbe014481e86fd0f121bec3d8801d20ee37bc83f85cb1be2557c1f482411bd2102c6f5851524fe379a83fc6b50192556283bc01d21bd40f607380e508be11746f78de91f52557a7b3c03b1ece1a2434581289ecf03a40738d132aed1e2e17e80e901ce006c689822b0bcb17842f48662850b37c41178ddc8193032468982851bd21e2c2f28df28f17007400d91770bce183c1628f668bcb1794064428581921e2cb0082c501920074689828504fe37cc6f085e70c223d9ea4395ca8f1710740648273003608ac8bb91048bcb09ecafb45df8bbe1792064cddf0502379413b8de300760054139878b019235b48c787cb9bb61e3609f8dec8f17377c14184711be51dd66f6917d027e376c17d903c8b0301342bd8457017a1dd43c587ca8483103c85c421b88b211746f590771bd1068e3208df0807700ec6f781a31bae57f46b6819b8e0e16046ed403babfa35b410d83ef1ece37ac05e95fb1bbe05f4052809708ae00ec02e8ddd002600f41f38de70b920fcc0cd921f0481086e6f68f671bd6086c22b8def0346375c0cc81351bb5086e10d8ddb2bfe37940d08dd70b0304d46f6419b9ece37ac05e95fb1bbe018c0468dd9033606740cf8dd71bca37bcafa800684373d9c6f580bd0b0257ec6ef817d0436064c0cb8d6d1bb2379403182810de502f605c80bd2c0d16062e48f671bd657ec6ef95fd1ada1c1c6ed9615082610346f88de71bda172c2c08df32c1a3d9c6f595fb1bbe01440be878d2b9a1dd483f55cdabf6584c6ef478d9ece37ac6f4838d08fa57343c65615814a025c1f3801300b9583603280672c1a37827b3cf671bc657f411e8d6c9ecf57f46b68411012e57ec6ef82772bfa35b402e803b0026008c6ee81cd1ece07bc10a561384fa184c6f0561185060002b07c5b10c2617aab06c6131bd1582e8be8d6cabf757f4afd5609817602dcb03cddb0e0e35b2b02c4031bd9580e7b58de6ac030be46f24241848237c2affcded2bfa35b40be87071bb604d46eb819b046608f46ec8ddf1bc6018c028828106de02ec80b55fd9bda45f409f81951bb557ee1198d6cabf318dc6f855f78462378aafac4d31bd957ce29880a9051618dc6f155cb88e20fb292cc0cd1ec948b61c68420a2e7104c6f850f38c72378a383c23304371c1c6f5841104351c1e12195cb1be1086e6ef8707043637840e980c7007601746ee80130046482c2e481ef205d1c1e6f982431be218dc927421b88e2031c03691e7052637940548f65050206640c98dd71bde0ba48b9821b0e0e407492c95e8843743cc6f640098c7237ca003c18d009e0ba400286f7204e410c004821a800b0014003922c8e0b074c174821b0e0a4802a44c0e729111cbe3978056abe3048c6eb55ef89c237ba241c4832bdb18e46f555bfab7e15daaf5c5b128e157a611c8ddc81930324054516f9f0645baaf3c0292bc909061208de2abcb02e402b55e38c82378aae5c641249f08f46f150e780ca493a000c5cb2b96000400390e6abc306346eb84e1294145a68b48ddb213203946ec8189207a37928b4c17f030a37646f784e122d141a629886350c6e37ac6f1828b20f11756430950c82a7480483481528ba317542e8506188161492659ccb30a1a4182aefc059083557764e88cb917be3f2c67155db981e2e6460f8fcb130d4ba6282850b19592e0e9748c2a8e4f1c9c5f18341170528ae5bf8c2d06822f7a50cca19165a0d345c94a19868e0d1458c4a098e4e0d1c1a28b1a93e727cc4fa8a09069a28aa4f9c9f3140e0d0450c41e389b6137c0f1546596625192aeccf4d16fd575e595834d1721387609b813d027e38727cfc3371f3d575627e8aad09fa03fc4c055d3981a261407f8ab2aba3138c33155cf824247a2495d5cf125603ec49455cf81ea03dc4f155958086199c3349594ab9b1e14210559587265652ae5c2830de55636021958c9f3f3e7c0ce8328928f26b407d8946ab9303ec07b894a9fdb126c7f68516ab8f0d141a38b16ab8b15cc41180a8ab8303ac0b054f5819653d2a48c3472921305e5b08bc30682303a5e5cbcb16d60d0460b48ef836e401a46fc4a1273514c6ad7853091bb237427584fd11dd237646e84f111bd466e24c84eb0975246624d80f7097514c68ee85310bde24627e1cf4d1f863d126ffc06900da37fa047d19b011d238e28288e2a94f14f41df94e2a2830ee487148d18a7245020c0c181256d14c629891649047) (q (ReplayFast.packedGroup 6 0x35b400487751bc90026003818d03220a1a003c0071bc201b40008deb031600ec08a80a90526002208ac0011bd6062c2388008800f00046f58241031610546ef8277034635b4b04804d00ca439c37b85c90dc2001c6f38391022a482c0044115834635b40c584151bbe0fbc001400780560fd4af240018482062c20a8ddf04ee068c6b69609009a00ec2318001045e14c405482931bc2019400386f721ce1b842e491072c05001e0008463007608bc29880a9053237940c881891bde57846ec400188c610546ef803b000e060c09582911bc200043c39043022a421a000c00708c605a42e483e7071600046f48241084105a60008de908c600ec003818302560a446f084151bbe074c120818b04ee02f48178731206e1e1412483170846143c0a88168830700046f4806708c609040c584151bbe09dcb04803b0306439c14782128307062c20a8ddf04ee58240008de900ce068c6b682411be6118c17981831be217242418dec851f09040c584151bbe09dcb0480bd00761d1417382e92be1060e6f98637031504ae6f28191030637bc7bb8dda800f37cc0c5840f2bf100066f98241031610546ef8277034635b4b04828f1bca001caaf884507de103c6f8917d000213840c88dee800f105401d902903160a746f9828f0536068c6b680bd0b92001c1ee840f22fa04ac345960e800f10540c58df3051e37941208ddf04ee068c6b696091f0a13440038dd709c237b46f781910a4237c420180008a430a3c6f28f850482062cb0484151bbe09dc26880071bae13741cc84631a263e4405e803b05ee048a147c463034635b40c584151bbe00ec14895f31bc237c420788450b920a3c8178de7204a00ac36e952507f237b2120c1a31ada45f40d18d6d031610546ef80bd0076344c091812505ce13742708ded1bde115c22f845b1bd637cc6f4822f04820e6481484030526378484390250dba549488380231bce50449cc8f6a822b0b9c05e803b022a57c2271c52102c5092e01480570dba1ce41254415882a0a5c6f9818b046a57e220ac4151bd600ec23180a9003214c46f885db081e439220ac18b053a08d4af18df08317062c6f1436b852a47ac249428f882a55920c5c36b03160a3c298803b0b96138c6f94217842e00a4397428f8ab637cc29881a31ada00ec2ae8ddf0b02420c14780a88abb156c6f982890a6200ec2ae45818a6200ec053855da0f218d46f5455b8a6200ec271c28d21150a1eaf78dd68347493c0d182871be5068e1218df10a62068c6f580cb0076118c0549609053a1c1c6ed8293053237941b782390d910a1e12195f88347090c0d1400384ee02f401d86e12086000c143917c89070fe46f3846321b90dee2d585c486c30e742e2422f9be20dac6f1822f1bb6090c3c68d6c845f37b4067960908ce120c1bd8de10dba1ce41b0822f1bbd0dee3838d6d019e119c05e803b1a260dec02b917d004600ac0149099024a379c6ee82ff05ee10542df9253218d0dee1fc8de70bae43721b0c0bd0076409484382e72132375c1748de505320dec1b0448380761f72117c03b2a6e08bc6f0824b1bb9104e1c8906086d708fc6f84295891e14ec249428f9bc240bc39a87af0eca0a2c6f2917d017a00ec092812309a213841738def0d6a41cc2ae87cd062e143c0b4c1691bb10a1e1738122850b04fc6ed4241817a005c00680190a6237c42eb840f2419086e2f3862c842737941488de0800754940018212817b02f40cdcdd70336582a0c5c2311bbd039614b85e704560fb417384d1240103261748212817b032406a801d1a26039407380e91bb2018c10d818b017a37cc146829905260a5c6f18de51bc2377cb04831900a23d9c83f8def24fe37a4901845b0e2502f610d82411bc60a1c1448de11bbe0a1439880bd0b9240ba05ec21b0482378c1448ddf00a2062c0728dd900c60324142903d0dea02f46f5828b1bca0a1c6f0831901ce0cc4053801d07da0f9c7d4840f1bde37c435a85cb17c50a160728dd9043609046f1828b1bca0a1c6f083190512377c0e980c921d109061208ddf01ca376410d82951bca0a3c6f08319013200ec142836d06de07046ed4285ac121cec31b8284848358240c5821b014e03946ec8063003a09046f7845f06d635b420985c90b9645cc1f34413ac12487caf4436b831603946ec80630192086c05380e901ce007468982f307de3e44b028df085e71bcc83896110b9200ac6f890dd1bcd090600e82f308b237ac27082412bf10bceb04821b014e03a4073801d1a260bcc6b686370c7237c46f584191f210bce0c580e51bb2018c064821b014e007427083ed07ca17241f786f28317086c053809901ca376407480e7003a00540c581891bde37947c08df30076344caf984e11be23e3c1f6421b802a00ec37e80a90436376c17991691be64964879421ba2d237cc00a803b003a0dac22f8459043637bc6f58de309c242e4241932f23310dae0728dd902fe0dac8b48df3002a00ec37e80a901561e2c6ef805100c6032437d87b109c6189a1b5c36b1bd245a46f986fd0f16377c0728dd900c6039c064801d0b92172caaf83e71be23ea486e840f082637b46f78de71bd616046b644e381ca37640bf91691be6188c3c58ddf0192005401d86fd015202ac1b58de922d237cc2ad8de501d2039c00e8d1321ce378430a866320d2) (ReplayFast.packedGroup 6 0x12a419b86af085e344aafbc07f020d1fe619b86af22c203c435490fb0ff20cdc5d995f706762fec4ce8c95108206dc64555f7867a2b3217ac33d06761ab412d8315048a1a3417a86150cc557d656889a1176a2ffc646937319351fe6357833d22c257843fc85ab09be0cf435692db2a6957ce15182a72b891f4625489170b3e1f4240bc685102d4d9e25486af0d524d9aaf8c40f21a54d9e2af936722f957be0b59492abdb0e8420a55e9868a4baa9b9c1b7108128ae65c937313a1286650c8a2aaa37579c07f951b0ebd43eea5e855f21f5579e1a2950cabcb2a745df8bd512de4dc45ee5323869a4c8aaf1c1610a5d56d60758166ab270d347f355698cea19bc5b55037998233a2095c0cf02550a060dd903681930a0406453838cf24e0a46fc66911bd10ae21595b4a6cf14cc9b353c38cba4f0aa19c4012bcd2f8e3288be2831f0cf40c750d581a243529e9c53d2865109e2998426916316ac9e941dd83ba55a2230c46111614a663489298a5cb1afc9724df780c237da6d5c4a11b5551660629592a7fb14e426753818ce64e029e1c4af27f93ede33c8fb6a60704c498152998cde4a6261fcc3f28b1475629d91d4a75716b49e152df85864eaa03dc07b25bd52de1c894b6a5033e14940844ca55b185c30e847125593fc60228ff0abc3041c0858047117d574620894f4ab9b004c00e8123024e025c1ea805c8df7013c0c686faab7f0114083557780860e4c21f83caaacb1184ab244e3833e037c27155598a721afc2cb4be38cae197c5f155478a7612141da8448a03f0e4480f5037a926417c81b5537836e4992a69c5492455521e3aa82eca72315249cc46c78c624e422d3c5a70d8d50863ad9572a0b7416c92854158a8a48aa9fac60308354efe852841aa73306dc0c0535b837613fc2c24229845207a2996c53920ed4bce15b8fcca5a7188c7ac52b5876a4a5630492d29bdb18246f6528f83fe49fe77c865d23f149d60d89492a4b31a0c2d485f92ac6494e11693bea49f0e848eb52378c465112916c6671eb5481e34194f2a40714ec89951f18c021f0a8e9c5390b2d0dd631f83748257119c09551c1a38a12848d4d09f1241466607b888ea31b06c47a89183a0be524a8bec171091e165a8bcc0ff02e945ce1e383cd00863df28b4c53708560ebc22751218e621ba495c50f3981e03fc4c350ef885e4a1c2588109008e00fc8f150e98a0a328a64ec61d0c2e312e149862c987f143427c8505187d310ea0a8c4b188613dc64e504580ca4112873c3050215427e2cb909f0b3542662d4939aa12356dc875508b82320bc2843c119195d420e12b81e885ab0ac416a507f829e06c41a09007224255ca3d2c5450f4941de250900d098e41ce023901a8f9f0adc3e7506989523af2321c5a30c86474c30c506183361974aaa503d809e01340a150378a163fca804c3830fde1fd43a4877320ae04b4a494fd5a3823fca7d4c4f124a13e061a290509ecf14146224f11826604d46b84e0981ea03ec4bd4df3a09e0b5c6f8c0f501f625a26f7c4a3085e4a1c26641c3819a070a0c5c5ab03360dec8f1804104c2062a6f6c3b50b8d37ae8f4811f230537a68018de78fde1d6c3d3900882c305840b3819f0a5136a622e922c805f0094016802f1b51379687583e49bc7004400d81089bc302648774ddf8036007c9fa910d079937761719178928f251c07b80f515b9376e02190c69bb31b0c8f8473b86820d345fa431981760dbc18c873a9baf038c9964d6d866e094cad8935a9a2748dc84a4cdd807e4ad22bdc0df0af5330e060803f010532be07a814128423f425f1d0eb07d12c9e33594830cc51f76a3e8b268f9b161497985168f971874137846d240d1ec66608cf48f5f4a54947478f803e0964149927c8f1b16e40cd478b84a60cdc1374787868206c4ac7477589421294a654765a6ee3f549944739867a520c1724735878249c2397c6a708a11c4e0d880f525ed1c1e3378cdd0cde1c1c57a86731986191c39787130d361f643a482d301e203ec8e28caa8e2719bc3388ce70ce6330c28687128e5f19bc3388ce70ce6330c2fa871387ba3162383c6750cde0c145b946fd84d609c4357861308991bd600e8013020d1bce07b80fb12851b4636889a701ea2b5a368c0f701f625022c0d2750b0214142858c9c8d9314146574581a4ea16046634627890a072a2c0d27509fe32822bdc19302c51576318863f0c763c422adc0ff1fd91486345955e89a716c42d5860c89070abca734423894247e220ac0ff200a12fa179c537053719aca7741bf876606fa147c6571c110a1e7ea8fe6850b0bbc2698fe684930d3415b811909f246a2120c12929a508be129861c8427478c1d68207804216e412b819a834704149ca8006833710bc30e418f840e0414172418b810203147da41838d4e112481a844e82d307fc970412b8532463208ac0df02c5035e06b80bd85d21b4201dc62d08da1872004c4292209001e15d954680070e440104001833600040d18d6d000603343e540039bda068c6b6800307fe00246f54003822a13846f78ded034635b46f180071bbe000405580030f1e00246f584570af611f2004cded034635b400080cf0509001e05e803b212100060c580070012375c0c68de5030e3764035818f1bde3e046f980012bd900260048115817a00ec09240098346))))) (q (q (q (ReplayFast.packedGroup 6 0x27427b0c5d321b93bde33686850d32275a6f9c59702e2166c0e08195063e26c4401c4a11eda248218fd5c9035d09ee27286f50816041c23780e11f21073e5a595e903524fba0dcc9c11d3a26bc0d7897282a319bc34c87d90e9237cc0a8831f12d1054633786990fc61dcc3ec875b0e920ac41a2905720122d2caf4906306363d5c07d86d102a206e42a9827b039e200c82248b397ca53e4674434f86e61db43b787490fb644ea0d7d005237906ae76c8ef7183a303474e8f791166053c24d89191f961e4c3cd81ab035e3f1c81f87230e9e147428c950d22560b5422d834f24913bde76c866f01ea472498c8b8a9db325fc4bd8985265624da763c6af0d5a1aa40b8859b032649ca760d0570362547274ed58901ee03d456f4e6da1f6471264cc347068a29e2638d4ab15452d6607a825a92f33ee4373493ba96a52ba373d5d320ae2aca03bc6e700ed1fe677686cd1ded1fae1a095728fa30d141a089608b3f25dc27d8980875706dca4942f585ea3b0431b8ed885eb190431a8ec6850f12a43e8425b83622102065c287061a25e42cf855f0a7e0cdc3fc833d0676096c06582f526260f7464c87eb07562fdc27e8bf8875717b434b87d71ea60eac91991688fd72eac27e8bb087572a549198ad285eb4c4c2f687eb05ea0eac5fb8bab132e06dc8c142f597f20bd45d843ab8bda1fac9b8893a8197096c4bc859f0abe14fc19b82870ff212a435794e1067a0cec065949507562d64989850518e12d6649d930f19321a643ec87e10e921eec5ac8b8929ee2a9a1d5d1d722d60b141d54b5985ea4ec45d842f5a6ce57a48b440cb84b625e42cf85690abe1fe419d82f5038e124406584e1067a0f747d0810b16b2387494842f592f20f5412d87f905ea07f41e7823908350bd6357859f0abe15ac2b495f304b625e417a841b2202016ca1042f58d5e167c2af856b066e15a4af9897907aa096c3fc84a9079e424c021803d2bc60bd4135425b92f2167c2b585690abe0cdc14386af0d5a47b4217825b208239b4224925f081a098c133807d0c36091414b95c49cdb0a1c25486af29c2167c2af85690ad625e4217825b20823dac9978f6126e5364e74e8e6d0266364a820c42f20814dce8f1822304ce0912820c6af21ba103c224425b84b63dc430d49798ff20a1c2cf830d0abe32cc2b494bb02d241041f3493b92ce25e449d89a326e62682a5dc2872976167c2af87f929a94dce1589372a9ab0cf41868cb316b152ee2cf8337050e15ac35691ed0d5e0cdc215859f0ad20f9a8f6c4a90b625554ae091eca84309ac12695c4a6e719bcaf491cb175603fc4b35367952a57a4569533d836e568a989c9a1261f31dc56880ff2be9410614384a9066e1abc356801f003a004c2d695e3293a41048f65183969645a664789a326e231e2820c65f0b3e157c29f8337050e12a435794e1067a0cec35686a90b8a07ac858820b282217048b485ed20821fae5538a9515a62b441a287eaa0830ab48208c9b191a2ed44d08bff036e5352820c2ad2625402699e95e69a271ab42f2830096b347dc6498c7326322b322cfc28709520cdc35789170b3e47a25a5d1831fe52c5ea759178959716ac543c607259929fe4ba8bc326e22f9240bc1bb036225b218fcdf126310a1e3fc833d066e0cec35786a91a26205c143831f162e545c54a8bab12ce03fc9c3930f29762ec218fc4a90d5a2e2487f85ab085e3af4aaa8c9d0ad657049cd4287902e344c19b833b0d5e1fe419e831f150e2b2c1a68bf7154e25e453f80ff0a7e0a1c82b4acb9a264ad419b86af1a2605a487f842b07cd1f463e88528950f12a43568c0121fe16ac2178ebd2aaa097c8a68c9d223a15ac5a5431f866e0cf43fc86af102e0c7c689834114fe14fc5658a872a2d2d2eae085d095970d0415b9009256d29fe25489170a52051c2cf904109ca3dec0f5839908d23e5c2e2840b0b850c7e40b83411a261abc19b833d063e29fc569893b2a1206dc29f91df122e1db40a3942094ff0cdc19e8d13102e0c7c35784a9085629fc29f8529256a1f4253fc34109522b2c53f957295971d7c3b0875b0f761fd43b692b712960dd60db83750b0d0c7e35784a90d522b2c5ac8afd0cf616ac75e9555033614fc0a3831e959712a435786a9159652f42af859726ce167c7b695f092b703acaf1481786760cdc19e87f91a26205c4ad8b1789523af4543d0ff09521ab42b585ab085e555430b825f193a57042e8911c94ff051caaa495b96a62c8c5a28a7f12a64dcc58748178d5e1aa440b8b5316462d1453f8953161e2d2c07f855f0b3606a442048178d5e1aa45ac8b17150e1aa440b895a96b310ac87e855f0b2e12143e8495b8316456c1d083b516b2256c59d84149a271fe419e833706761abc3548d12a6e703fc9b9551798f2268c5698bb716a603fc157834105a61d1c3a4903f0eda545c1b98147036e52f46475509a56e4e643f78acb0eb65424a5e4d139a26546c5a6899d17f62b3463980ff270e4c3c64594bb835252eaa8dd5f9085e12a4294852f21fa14fc0a395fb15122d6c4ae8b192a362dd2afdd2b70fde1d243ad904d153a2efca87896eabf312a4604898317262cb455780ff2aaa051c430904c9a27325461684a9197227445ef8b0316fe03fcaaa9353028e1d1c81f95168ff31fe4689923c863f091c18f4d138ff2) (ReplayFast.packedGroup 6 0xcec35786ad0d5202f42d081a924e602ac06380c1019a05bc0a98e2b1c4635f400080e51c7e0ba418f920082a705341a280f515563f2c55440e58d5a38ac7118e491cba35f40008189009e09e4012827b1cb602cc3e38e690dd61c0c0f1839901c902f619b80cb02ca0cf40858f69011e01a4a99826304ce0994a2c80c5015202f414b861a817b054c05e8ea3025a39c205ec06302d6036473d8ecb1da63ad47688eb9009e0e3401880bc82a738cc7158e4f1c72390c18c8e4882930cf406a815101960cdc19d8ec70d5e1aa42cd8171032e06a408581491d623aa471586b30d6a03d407b814d2b462aa20a4c6af0d52166c0b88195032e05f42cb810b09a205240a786d11c9e0d141a68aab16520c340d54149829a393c711814901b62e3c0ab8347299d053607a80f7152d05267328e230d6a14547348e5b0c263dbc21695331c861214adc827f0b92179c3828e3e81ab05442bc80cb09a20cf419b833b0d5e1aa40a980d51d8e165c2cd8171035205f40ca81972a8603d4401810b2bb638ac7278e231cca05245e98bc30a2a46f498c8e5b0f362f947b7842d2a661d3c342954925ca56e47e885db06022c7a0a4c341029e4804384855881ab054c0a880cb067a0cdc19d86af0d52159c0b280d50b420a2c0a681488b7b1284490431f8e021ba43e3414d836203d460f814f1c56042c25089211b561be46c0414985161abc35480d50b420cdc065856702ca054c0a884d1067a0cec7518063029e05340a48c1f01ea38cc82b810b0e9a12844908dab1f4e1c3c7b19459020e39ec0a28ed31c02038405681b90e260c7c81382e7068216f2145c6af0d5203542d080cb066e159c0b2815302a20cf419d8b9917a606c407a8ea31c66052c08584a1124236ac7b186f928b2041c7698da11c020384056802503720a2a2dec3631d950c7e139827906ce3b2a145c899112a2edc3ea8273091106e6356845d1dbe17747b540d581960cdc2b381650a7e054c0a8833d06761abc35686a9035237842c7927306ce02ac06380c1019a06e444a8bd301ea0a240a580d5238a39746be816f000239245e1802504f23fb413dc4550fa903560a880cb066e1aa435686af06760cf40a9856724e603040dc8bd30a7e06a407a8289029602ac6f083670b1e159408586f5094224846d581071f4a0354070828b02f60c7c3a6874f0e1e1f8c0a28141004a16f47a6827b17c916f62b284d1163e046c34691ef06023e4c2f086e307ce0d0e1f78056863f0cec19b856706ce15947e882d7163e07ac34683012a7244745ef428b81ea1c7c38d8fb91f8e0b4c3258517083a3df45db428982ea1c7c38d8fb91f8e3fd20dcc5671bc20d9c2c781a902ca15940dc8c1f029e03d4a758174837306a40dc80f529da32ac20a83a1039632220dcc1a9094224846d591c5020e03c47d280e103723aa40a7834f19d209ee34295491ec2198a0dcd1c501e2128449082b10af20d04a768b730d1a0c04a9c87c319d21c1c8e5415382a2032c268833d066e0cec35786ad02a614fc2b3856502ca2ad457a88691546219c0d88fcb029e2b847518dab238a37842c79273020e03c47d2918b06ce3abc05580d520fe401c7388ea71d521c6c13c83431f8e409c22a851a82a70544065833d066e0cec35786a91d8e166c0b881a9032a065caa18f7b156a2bd45518fcb029e2b8475491ef18e1054619e8337067605444a58935126e1abc35681b912921a14aa48153021612844908dab039f3e9c13d41b98d5e1aa40e74153a38a5524186815282e305c48444153926a24dc1a283631c9e181c8fb415181960cf419b833b0d5e1ab4354831f0efe14fc0a8833f06c6054c975830d12e5054e35786a90efe0cec19b86ad067a032c18f815106c614fc0a995e90512471418681b885131abc354877f0ace0cec19b86ad067a054485981c10b420d9c145809f06c61a348a3810b0dea12844908dab28225164331826b0b7a0c344e741538d5e1aa43bf856706760cdc0658151216607042d083670532451c77b84a112423d8c30d4151866e032c3bf856702ca159435486ad0d5e0cec19e831f12e216840a884a1124236ac8e286f901e2041c00a80dd01c2054c82b874f0e921f8c3b68ff30512261434295491ec251b2144c3451be6524a0a9c4d112c60a247658ea302a639ea144c2891be736fc0998e8a85130dbc1a38d87129a423c3468289060105462b3816509a2042c7c8815109c237ca0a8c10b1dee0d140a88e4f037204e4aa482431b7d3e467658e331f220d147044971866e032c3bf856702ca14fc35486ad0d5e0cec19e831f09a206a42c79273019a25c40858f911dee524c1a2876b1e2e3bfc7a986390d793e464b589691be237cc24d84bb02224dea4b8c565094224846d591c501e2041c7d280e1094206a429f86ad0d52137c3318f610f863e444b18973266a3f84311894d1a2625c27c8c2b110824f444c2477f8d521ab4357833b066e0cf4065831f1d8e165c0b8859b035249cc0ca8197100613440858df30efe3bde4bf897b1c1206ba3bfc4751696524c1a2884103721dbc74580fb2a921dfc09785ed081e101c4c54df392c637c47118e4f1c56054e1a38152863f270c4ba82b11be6159418f89b1094224846d591c501e2041c16980e10e9e1f8c77b86631ec21f0c4eb8f4d2396258433889d522d6)) (q (ReplayFast.packedGroup 6 0x1414674831916110546570815119550e5e19e831fab9226c407a8ae084e70cf4065804f02de0304186826504e63a7418f853f068a400c3fa877320c618f4925431f867a1a3419d86af0d52166c0b88121032e550c7bd8301046a4b348fb4273818205bc1a2833d0676032c027830d04ca042c34686af0d5209cc29f859b02e204840cb95431c3e0c0411981371af109ce1cb82730a0a0c7c49e427395e625240d88272872f0d141b3d0570e8e1d247a9876d0d7a18cc83142658d1a1abc35686a9094236ac8e285bd01e2041c06e947909ca14fc2b28f6104ca0d141b3905710821d1c3a481a9027e04d47a9876d0b421af483186f90c6e363a1b3c345063e2524286924b127217bc8a083dd15fd0c7e1a281b104e62bcca8c900284e70d140a790070e363d4c81f893a84cb36ac8e28107058a03741328b090a1a2b148648ad284cb4714078857920ae1284346826513ae14344ca90c9134509963a4876d0e9e1f8c3a687210362401c1b98ce90e0e0cfc34b8d130bde339a0e7c015020d071e65589b1029e09ca060c30d018106ae18f85968183468435786a9018216840d58dab0b7a18942d88f6a83570cdc02786af0d5203042d081c71782140c0d58ba6838f0cdc02786af0d5216840e3850d03562e6a0e3c505009d06ae242839681830cec1b381c7009e032c19e83370d5e1ab413290b3018203340d590e7039e05341cb847d089a10b437e860f28f202aa23ed3051c8e18c47254399823e03ba1cbcbab0a0a2ed20d5c5650d1a1abc2508dab238a16f47d386f50c4a06aca088f7d1a260e645d9426584ca0cec0e0436784ca0cec35786a902e1099634680cb0d5e1aa42b381210b2e166c8f495431ef6200c0cb84ad09560c0405590e70466087c11380211ed6439402584851ede098c30e41cf92d214144b9416f86760cdc1328367072e11f435486ad0d5e0cf406581cf238a03c42de8dab02de0b4c3a3874f207e1f8c2ac86b5130a307445b86b28d6b0b4c3a787e30e9a1c843a38fc720b2261c60f9007029e06a42cd853f0a32191481c4559973241647bc447d855a0abc15891ef161505be19d833702de11f45c9416f8a620cec19b80cb04ca471407886ad0d5e0cf40e78367072e16f46d590570e8e40fc0b78559183a1ace619814f2a1a2cc4312d1ef0bc30e44a08455984ca0cec027847d0ab243245fd45598a1a2fba23ec5ed072e4b320b7c5ed067605ba1cbc3670d5a1abc19d8337067a09940e791c5072e03c42988883116e3ffc45d43978b7216ac2d882650cae16f41cb83670d521ab4357833b066e0cf406581cf238a03c46d584a10af2008406e84e51ed652642d090c903523e845c982b120ae1d3423e8721200e260a23ecc1d08ab1c1c81c43998cae12848a0913f01ba536a1b3c33d067609945538423155d073e2de91c51b56128434281cf2a910c7e342954904fe550c18f427f8b3606540b8426584ca1abc354859b0b2e032c19e833b0d5a05c40528195032e550c7bd83670732121413f4399862a1a34a038301044e43921b3c6852a920c7e875840f0c02439218cc14f01fe2c5a145c62b220909fe1ee8f6f1939099602780cb067a0cdc19d86a90a7e159c0b28265180a14142818c1d28362faa132c10b0d5209945c58aa912f6053c07a8273181a14341448be9035247545fb427381ea5524144813f048635d2132c6a904ca261c2818ed9283625da132c6a904ca09cc28285031ef209eea0d8b8684e7126c0a785190f521eac7dc87f304e614143734273a9e2140c552942724822ac2132c49b2b922e6455a81e3829e3eb482b41b9829e126c8fa957282df4b344c1416d829e37a20a8c14f0511052603f83b70c4d039607f8bc081c329e44a680ff16210356551897501fe2f0a063ca8f12c203fc5b040bd983e2ad460790f3035d02ce048908c815707c40fe802081231f444c3834d129d013e065833d066e0cec35786ad0d5202f46d591c50b7a041c37a801501ba038406f80911ce2013c37c81491b2e04cc751404f809e16f425085970b423abc2b385651bc207048408367231602ac0638dfd1d523a9c6cb8279031a009413d8ead240a43240598eb30bba0f9a048c0bd238a0cf46d5810701c203742de815101961abc35480e50292165c2b2809121ba174c46f409186760cf40658151017a47140728de10d521abc06a8dab020e03740a485970aca159c840833706ce1bd400a81c1018e462c07085bd094215e4048816f02da481486483e702a716c446f40918156134420e8091216a18b430888de8123024470c8e1b0c82383a048c153012236cc0dc87c70de21e4423e84010c4a3cea0dccf1704f23c220d5c6af240a16c486495b882db3c1c79986391e5d054e0d5816d08aa054a0d5c189030e3a2a0a9ce931b9a3ce40c3845d02a505be35685dd0c5905b60a98dcd1b7219046ea415380c6013401286f704f61c0c7498f171e1248041a3901682933da440140e5a38a36ac08380e101ba00542de84a10d5e1ab4354859b0b42159c7b186f928b2137c7b5946d0b52407c244827301ca39ec7698da11c02013c0c381b923b503960b68f111be902f60a484e1066e032c0a4856702ca0cf4085815106761abc35480bd21660d9c8a381c10532168404795330c3502f619b80cb0292159c0b28565067a042c06a815109a2) (q (ReplayFast.packedGroup 6 0xa061bc90670eda191c91241d58c7a06dca8a869a81fb52445d440d5867a0cec02780cb066e035454d8a911532205c28580fd0f72075207ec337009e0cf406a8a9b0a160cec54887db0d3203f433883dd153d035606a804f01960cf419d80bd05022ab457681b1200e1c843b8949315f90a0606a80cb067a0cec05e839715560a0457a43978366142c803871f0e461f6c3df91390d3509d627e91bc81ab013c19e86af1286035428384fd127224f48a0894481ab035419e8337126a0cec49b8b4b1295035619e804f12860cec0dd8936817b0d94065833d017a0e5c36840bd867a013c05e836504ea035419d8aa905022b821cbc0bd067a013c1b2827509fe035419d80f7126e0e5c4a542758de62b620e8c00d2af502f607886af201a0cec05e8e08837b0c840e381bd0a35071e20e8247218506f62a28c0e817b03d405e41ad8bf6490a0bfc34502e105566f6899681b317ec0d640bd817a142c02780f10d5e403407d89a8817b0354158804f0196036405e880f13960d143378b4b2bd23fcc2a98fd5201205fc3ec87e30eb6144c3b9831b03a2418c13a80bb208902f6065804f01aa03640e380bd072e207c4b081550d361a642f6867113aa27440d6c6ad292a475c2d4947a82ab0354065804f01b20e5c3f087e30f761dcc976804f0676557206cc2b11012202c4dd89c3068a2d2caf48ff30a9640240d681bd0fb21f8c06c81550eb61dcc38b831b20fa418a1cbc5452bd10e3e2f989c502d2271a0e3c0f10d22013c35781c7201a32ca0e3c1c701ea0e3c1cb869b0bea263a1cbc1bb25dd0e3e07d81c7037603d41c7867120ce06ec33895150d310e3e078838f229e05a44cf438f82d226b20e3c04f01f603c435780f51352128426689c5077e266a06ac0f10d5e403406a40fd866e0cf40278a9b126a2a4c0db84790bea125206ac0d50d5e0cec19b833d01e6032c02780fd153624d454c8a97036e126c0e383a109721e543db81d5a2c62a8a0e3c33d066e03f454e833d066e03f405e80e1067a0cdc42886ad152a16aca3c85c525ba07e489e825e81fb0cdc6f840d58d5e0cdc19e804f01e240340e38df1152d02f6027833d066e02f406a80fd038f13f44b680ff153503f606a84b50d5e0cec19b833d017a03cc02781c701fe03f454d41c7896a032c19b804f0d220cf44b6896b126a3c6424d905307423ff40f595e50b46171206ac6af066e02f407880d5201a25a206ac6af06760cdc19e80bd01e619d4078804f019640345de8bbb036e071c34b80bd067a0cdc0ea854501a90756357833b066e0cf405e80f30c76161c3df87730c7a0de20e3c0bd009e0cdc19d833d0d5e03cc5de81b70fc61dcc8ef80d481fb06dc99a80d481e703c44b18a9101fe40345c540bd8cea013c065833d06760adc0e380bd2baa07541f786990fb21f5c3ca8751072e555c07980ff01fa2aac4298aaf154e126c937931d0f9e0e3c2d38ab083ab0cec19e804f038e02f4aea80cb056e19d434c87d90fae1f843ad87950ea21eecaab839701e603fc07e8aad1556214c552814f093649bc80884792ae60c843e7838f0a86151c2c4834b03aa06d48114397867a0cec4bf8937130649bc82983678b564c5205ec04f01960cec0e382b701e20cf419b86af072e40341738c07180a25ec1b380bc872f1abc19d833d0d22013c33a900d27d22aa41cb87d90d2e17bc23ecc0b02d230221cbc74905a207ac5fb8ded18110d9ea39854502d90d963579226838f0adc1a081c722fe04b47e041c7827604c47ef41ab88da10d20b7c341056e468c16987490eda030609a8372809f013c19e833b01820c52072caa101ca25ca0a8c14f1d81031e0d88174809f0304065833d066e0cec35786a906ca013c58f8b7312c22a3c0a780c720ae05443a691cf0b35031e07891c5018d05462b2853f151e0ac44b08b73029e552482b87471f8e40fc28c831d222a126c1238c170b7a104c7b08618809f0d94aa4816f009e032c19e833706761abc35686a906ce181c0d5853f0ace05940e389d1068205443b681b106e5071e4a58af520fe03dc07881c682a30adc3a4875b05a655cc078814f238a05421b3c3652a920cdc3038bde86cb0cec35786ad0d520d9429f81aa86cb0304aa486af0d520d942de91c10aca180486e4365866e030419d836302de013c19e836503020d1caa48243021604ec09f8d7886cb5524060816f009e0cdc1b283451622182c281949086cb0cdc060816f01960cf41b3810b06c90d9e0708367150a24cc540814f093614643d687ab0ec21fcc49d4367856203ec4aa8b57029e52bc3af87610f561fd49a0851886cb0cdc060833b06c605bc06586af0d5239442b381651c520d9458a894d1622126c1b3876b06e606a48ce8b190b4254cc13190c286cf3d4c7e386bd0d76145c3108677083a441458d436582de030419e836506ce24ca1b2c33701820cec1b180cb1ca2159c0b28e2902de0cf40a7825b150909ce2b395ce838f47140e38ae084cb1abc354846306c9065e0a78ca901fe2bca0b8c37320be41620a8ccab01fe2bd2090caf3200e2522060c0c10d1a05bc02780cb067a0cec35786a9061a09940858273072e05442cb859b02e202740528121032e573caa18f7b060212b4255823329b2087c11380211ed6012ca998c9c82a314fc0a889b10a0a275a0a8c1b102a2) (ReplayFast.packedGroup 6 0x2f40aa833b1596302203bc04f0676039419b86a900ee13ec07986850d4609ec0a6860b0b3d05360a7831929e215f4a17874681e712d4057804f01960cf419d8f79130a053c2ac8fe912f21ea203bc33b066e0cf407286af00ee03ec0d7407789a203cc8de879b0f2a1c443db9417237e1e6c391874f01f6415c16b807712c504868d891bc81cb02f402780cb067a0cdc19d86af0d5203940aa812115522aac49b8aad152206cc0a641218d521abc19b833d017a03940aa804f01960cec09081ac82ab05543e141d5829e0752090c6a90d0a0714351860b0241053627f8fca8243042c090834b03620534719412182422af456c434b8362181c5778fcb15b5055680690e302aa1bd42059498835b0cf40d6952d128906b619e80e50c0e25120aac68509420d2a090c50909fe2ae2072c04f01960cf4057833706761abc0728aa112922bcc0a78ab315f606dc09087b70b0e11d423c8ac315a2432456f849b23e601c48a48b0082432a844a48af3029e2acc57d81b70e3a1e9c0908fe901e2403456f40e5867a013c05780cb15e606b457d40bd815e013c065833d02aa039457d8af3017a06b62a28b08817b0cf40578155066e039455080bd01962bcc0a7833b1566013c57d81b70db62a8455983451611039602780af0196055405e833d067603947bc8c1d029e0d94ae98c0d0ab23fa43d48fb90f2e0b548de81eb27d206b46154559a8de30ca2a3c75d0ebe1e5c39087ab237a45e42be8fe886cb0cec057815501ca30ac2118bfe81cb013c0578155017a0cdc072854717ae0d9458e938717c90d96065833702aa02bc2a38bd1017a013c5eb81b706ca03945f285590e9a1eec8b18509174e43245da455989420b4c156916b17b9151e072804f015e032c0aa80bd02a206dc2a38553908233a22a3c0bd0196013c057815501ca0544289d4eb11dd05460a88cda86cb039402780af0196055405e833706c9116e24d91bd1fd2442425e84fb0a8600d43bd436586ca2f5c5e88bc1036e13fc22d87b722c622ca22dc49b0f2a46f425e84fb07422e9c8eb8bdc86cb415c3a3874d0e9240fc390876d032e053c66d83ab19d1065eaf392c919e9039602780af0196055405e833d066e1abc07880ff071e06dc1b280e5032e0e5ea888cbc871f4034658434b9f4e13920eac3410eb21faa0dec2b1194a2d5c1a09422817b02bc06586a9017a47c44e040bd815e02f406a416f84c6099c2e291310c3902f618680bc81b325a4a4989b0817b1aa419d8337067a013c05780bd01b205bc4a489351266509c1a081bb12720dcc28487710f764cda0b7c6a906760cdc02780af01b21abc05e815512e6257c1588341282e508c91389ae82ab1aa48f840d98d1253cc4e440d582d2273a05ed1f1130902be05780d503aa0ac405e804f0196415c3a38fc7207e055406c816f1ffe40e432286710e0e053c88a851d048e10748658cf282df17d405740d9a0ae1d3c3f180d882ab035405e81d5015e013c0aa838f1ffe272a0aac0d5017a075482b874f0fc602bc06cc5070bea1a6a057c0d503aa02f4065833d0d5e02bc06c90570e9a1eec0b78155037a0d2c8a090e3201a43241dd84a112a62054083801b0a1606eca918dea8697415c3a4876d1fca0d144ca41bda0ae1d243b6874d0e420eac4778c590d5e4504671415581aa02f40ea80d920ae1d3439080af0196055447781bc82ab02f406a80af26d2262c4d581ff02a905be82b874f0fc605bc7a641bda6d2415c3a4876d134e0eac65540d9815e035405e833b01b24da45f78c0921920cec5fd40d981960cec05780d503aa02f435780d9094245048fc8be681b34da482b8747207e3f1c1588c0512f6053c0de40af81aa075415880bd009e032c19d86af072e144c5f68c19130222a48a0814f180e126c06c8b2b20ae0c643a3874d1f8e40fc39087992212146418e8179097a116c0c8834b015e440a06cc33b009e075445680d5017a03646118671056217bc81c4513872e013c06a81d5056202f406585130a8e053c62988ff0e0e40e48e5816f16da03642f78cd88a8f035405e81d520ae1d343cc8397009e032c357898d137645044d4849b097a0e8494a451381aa02f40ea90570e8e40fc02795e70a8e144c4e5454781aa02f40ea82b1072e013c06586af18a61c1c8a091cb0a0a3292289c0d5017a075482b8747207e579c3a68721072e013c0bc807118be035405e81d520ae1d1c81f82b12bce3f1c02786af228245a435783b521a6113c2f6841d279e40e21cbc0d503aa02f402780cb067630844e28cd7029e415c3a3903f2bce33ba0eac397066e013c0ea8bd50b5656945d8439781aa0cdc02781d5017a2ef498c948b072e18245ea439797aa234c5d841d58a260cdc1cb80bd01aa013c0ea84fd29161a4419e95e5256a2eaa0eac337263225a40db81d48a270e5c19b80d5017a0cec9b48b8a892b0e44a4c4397866e035405e833b072e125428992451615144e19b80bd01aa0cec1cb849512c613441738513172a19c498086990fb21f8438e870f01731eec03bc1b3028a05040ba817b0b1202e401480772401144e19d8337072e05a45c944958a0e2e1c8648b88872f032c19b804f01aa02f41cb84950a0e25948648966892b25ac40b8495239619bc4ba44958c8e1a643f087bb22c625d21cbc0d5017a06dc28581d583aa)))) (q (q (ReplayFast.packedGroup 6 0xdde9318376902b13acaa646d7a4a21b5c8cd480f877222c2404d2350cba3af2401c257065d1f461298eab065a197c16081a50fda447a3e7c4a31e9d1f3630b861d052638b23e3cf8522991efe30283b90d461a9c48147918cd251b42618ff083af16bc0eb85c28eff18d43208f0e8eb33c3479b86391e751cf672e86411c911c4e02782688a9f4f842a78aec8e2333842a28cec873f11a41cf8f848e1301840338dfa8e0b053ca154701866e0ca237ec6732ad11bc67a584cc8dcf501c86646e39cfa3a3c1b78e888db7198c367c4b1095e0082365c60511a509fe29986bf09521a142af827f09c906662d081990b2d1ad62d586b385163272312c22f08da447a2d3c5b904a218622cfc1371dbd167609b8eb88acf3d0c30c4565866e094c13640ef82be12c4077455980da4aba2a9c029242902ce04b80a509250246059809112e9153e57e855115c9150e9d18cee8a273ed49c58ebc88b719a4868441f86660ca2202cf4d1eaa4ca21cbd4991ef50e3e28084fd14650d9601c94b08697056c2b5891685ab12a4272427b823224fa12fc25f09da14145b4425f96aa13e45af42119e7218dc78441bd81a2124a0d6c4d127b613cc62e419784a654aa0aacf87232105469ed8c4f0a12331a0a5c65b0cbe17aa06ac44d24ee1122065c04f1372032c33e80d513a5032e02789b9019626bc0a5899302a2272423c81550742382c4eb415580ee273a0a8c33b130a0cdc4b98151068a275a0a8c0d5019626bc0a889c10296264c19d8985009e26e44e989cf02aa05be1d0807682ab17c427486af0d5249bc61884050f3614fc23a863f0ee64ed42ce4151939e052c4d080cb103605442d192dd0d5e0cdc215816f085e066c7be8251049a008424484b102b655520a8c04f1372032c4d7814b132613a44d08499067a252419b897305621b3c3c9890d0315052e4d0804f1372052c33e89d3263a273a0a5c9cf1342013c4dc80cb135e126419e8949066e25cc15883b502961b3c3a393650171052e19e894913420ed419b8973009e26e435786ad0d52168c2e281eb2162097c0c5904f0c4e10744e08747283a2722079c1eb209d032e06589a081cb09442dc94c081b309440f440cba51e273a05ec42f220902c62538106815f129cafb407783fe0dea027c3370d5e013c05780e500ee036405889c912e602f44d7900d037603c442089d6817b032c06c80af0162270424d804f139202f43cc89cf1342052c05c83a1076a03ca0a5c0d9016202bc0ff89ce81e74b4425c40bd815e03640588077017a274c19b89730fe6519c4eb40b986f6273a058c04f015e032c06c807701ca0cdc0588bd70d5e02e40a880f1071d02e666d814f01fe53c43a3874d207e1c840cb40b18196036405780b90162315ca978ce08163032c06c80af017202c40ff8ce0816302c427d80cb01b202bc05c8077036e039423c858919c21edc1bd87950742541205cc0b9016201dc0db80af01b20cdc0a780f30f2a1edc0a58ba709f64cda0a5c0d9015e0cdc5da80d9015e0cdc95a8bdc81e7036405783370172053c058849b01ca03fc8de84bd09f60e845d3929517b902e607280b101fe12d403b81b7015e032c06c833722f21c7c38d8fb90f2e3f1c05c91a514fe116c16a40b9a9e22f42058c077036e02bc06580d9066e02c46548bc1029e0cdc05780d900ee2f041cb80e4816302c403b80af0196036407281b701ea08442a940b181960cdc06c80af17a201dc07284d10d5e055432582af05660ad4058850901e62e9a058c0f5036e06f416b80b101721dc2058c0f5036e06f416b889111263f941bc8279035a1edc3dc871d0e1a05d40bd8141029602c40169201204e153c38087cd083e1b2a0d6c1b7035902e63878721017106f63a687bb035b458c5f2415581ea22440db82d328461d343a4870f0e421eec3b6817502f60de40a580b104f203cc5d38509276205142a180530fa903ce8a08bdc81b301dc07280bd009e0cf419b833b0d5e1aa40aa80f3035a036418681bd04222c449d68bc2842303d428941bd8216071427f92c481b306b407986a90d5e0cdc19e80bd02aa01dc07281bd055e06ec8db89ad12d219fc1a080d91fca508c3a5875b0ede03e47a2875529fe084439e41bd837a0c344aa41bda36e0ac4186894c81b306ec3b680d8835b01dc07980cb0d521abc19b833d017a055407281ad12d60ac44d380fb28460d041868958835b1aa43578337067a02f40aa807701ca013c06581ad17760c3436881bc835b039407f80f300ee1aa419b80cb283606b45cf82b128460d041868b38835b0cf435486af017a055408580e501fe03cc03b81b70676013c0e284fb1c6503ce065804f0d521abc19b833d017a055403b80e5035a26ec6528bcd2836314c28180f319ad06b635486af02aa06b44b68bbd01fe506c1868ba128d6140c09082d2835b1a1435481ad135203ec35181af0a06182c4c641ad829e03d4760407781ca02f4057804f01960cf419b833b0d5e1aa403b8b9118322604612814f02aa301ca7880ff09361d1c3a68fc70e421e64884912b097a107403883a1089e2fe203bc0cb067601dc60d807701960cec35486af066e0cf405e80af183a05546028b8f12fe0394a078beb09f603ceaf6930880ef0cec05780f318560cec057807701e630349478bfe81e701dc35486af067a) (ReplayFast.packedGroup 6 0x28ce06f816693ab3e1c35c46d787b202a2349c3090bde1a4c36b86910f5e2db46148cf90cde28cc4cdc1b10a0a2752349c5f51336223c36b899b07c21a4c2fa8c6516da14c40d88b73094247146d585bd04e603c4a0883cb22b604545ca8305157d2e564208a351d562e8a5b9c5f518ca19bc7b389d496db17bc4e685f5131e266e1ee86d692c3040c01046d78bde1b5c66589cd061219cc2f78c2909f206c44ea46d786121a2c36b89b71826333c113866f03620c1457380f510822f1c52b8961067e0dcc317944692c30b045b683008daf1a2c36b82270bea2fbc3488c6512c2266c160881b067e0c0451a8b6da942486236bcb730dae30b460d84f90aa255c236bc3050dae2db45ca8ada96db0c1436b82270d162db45cac4f90d260f5c11386730d1614c492887d70fc61e743b98b95067e2e6494d8921077650447d2830097331a2c24b86610602044426c4b9590360dcc0d889d097230b348fb931896e7089c34583050dae2dcc56d8b6d18112dce33491612bc216c4a364b6da3ee26ac65c81b109f23d449e8881b0fc20ab419f870f060204440a046d7896a13ac8fb86d696ab0d1440d4a33996a43247d0481b9fe61f8c3b98f570c6e0dc2349c69310360c241828af70bde33ac6108a3309f20f746624a33938a03d40d8863d05011a4e3498309130606ec285863b0c7a4992349c30506121a4c2f78a3316aa1a443d785ef14da3e8419b8253037e23cc9af4a338bea1a4431d863d0c5e28cc1ee8b6c946728cc5f74b6d96da142ca9b49718c7618bc9e546938d2217b434987af044e1a2c2d885eb0c42206c2fa8ba318ca263c337933d111f0c245f7481b8bea316a349c309111e2dcc2f78693139a2e444b746938d2225c42f6868b0b62089c2f5862107ba1a4c5c98bdf178e06dc2a4881a8d2718ec31e8b6d2a6e06dc27886932b46333a5b9c9c517aa33bc2f78ceb07ba33148c683091841223e1848691111e0c14af285ef16aa2dcc5c8c9d113060f741a2910b136d2d565aa8cb496e7223c2f6868b0b62089c2f5862107ba18ec31e8b6d26ea54da5b6cc2d2796304a447c9c5195a17bc675830515ee03fc1ee888f198925c67d0853d21920ecc6f785ef1852273466f8ccb036e25c25aacaff26e22732598c33729f92cae6eb939a895712aca1b4b1b81be042258bc42d03052c2e0f5938895732ae457d816d146a1ebc45e8333054a30dc129927b2a4216c430e82a903fa18a4216835b27d92ae60b68afb161628d455f8ab90fb21d2459e82af05a207aca9f4b0b98ca2ae40b68a350fae3d4c1298b0b254a50046304b0b84a6548431094a325492bee0b68b3d18ca2bec5f78afd8c7a18bc9de4afb97de0d1c7ac86210c462bd6630952114691b567ac86330da92bb61a694e50a8a053c6f34073a38a16f4078807295cb128429c91a9238901ce0ba807302f12b662af82d492c714ec2d0416d82da318a124c34d1ea640fc1248fe6863b0464a8f42498a7e55cc0a3928883ab14e48f5416d863a075459e8ba312c631941a6898f049231342508ad914f2248429c86c3238a39b484f8c550a7e05b256cc34d15b107565f781d512c230dc8ad8a3292c72cf45d1831d18ca0d341249059249631343ec853f186e12843ad8ebd15c90c766318ba3063a31943378b3d157e4a4c991862f1ffd0c76631831d12c62e8c632866f18ca2cf41a68aed0fde4b624b1cc45063a2bd4275831d12c63134299855f21fa10cc1434af5974631948f287d915db1d6c59e904d165e051c1239061186d0c76187831c95cb2bb4ab94abd8a760a6a18ec31d18ca318c55e8ae495db4d4462a4ae581fa2b663178f56863b318c55c80fd17462cf462a82b706392af67b38c6295731a5c82c867516851cee314862b015103f607e8b2101fa1cec5c34aad8c5211a488240fd81fa0d04a488b42954f3a2c551cdbf02663b2a54fcf8522092a6e0d88cae92e313c44b84a979f92147254ac1b309e6421a548c253222128ce53c8a32951f458462a41d59746263c62a8b3d0362075253fcf4b099129e6631850b18b528ce4c78a3318b618f431d953692c3266c4b049d58c7a419a4b0cba318c62fbc4c78c4d1ea206c44ea87e30ee60dcc1a089609467318c5f7898f18b61a6c0db92ee93ab318c4c78c4d157e19cca7449c785460a9c05449c3832a04a24d6c09b014a07024d1c33d2289266e63184f91899265e6c38ec2931b0d040dd8fdd25e5262e110921c930f56dc6f247758cba1dd24c0cde305c925ee0d8908692f349549534975a136447a4b8c54120b525b63cc919a92d306c407a923092cf0becaa84965a1ee14b24b1d2cf18b525861828b3c92a706c418c431d8fb21d6c9a8831c8fa30cdc3e8494f84a64e84117494d878a47f4266421384260f048f14325929a0c94aaa494d885e066c30d85b12189252e75e865d0a6e10bc0cd8e250a5924ee367953d0041081e1e5955502be081a0d6c1f3286216dc36d4151835a054249ccfeb0b1124d60c981c0922f01a408680211e9624361d695069207330c0839033021523bea448124917714eca2648b789e23eca459cf532b2522a645482e4915b14149b748a98cc24a6a44cc53522bd22566cd8e75026e3b0a448d0250dba5492441c50f086921a603380631cdd21461019530903f0abc9be481b89e2416a40bc3b51161)) (q (ReplayFast.packedGroup 6 0x3e2e32b8f609ed316dc7928f8b0c593c46216861c9e0703a45374ef18bba441272dd0f10421366e2d8828b1ed13306818840d08a1150e2a1933f1b351ec666087b1206e150466a4db99572318a6dbd01907f91a4e00e86929b6b10b48614db19e2213926d6c1d129190ffe6d68db087e336e41f883f907fe3c0a1f8cdb707e236d26dccef11b7137567338e5b1ba93e4e284850d13913e4678b83f51e25372e34485d30e7937163448fa287fb372c6e3840307ee0ff46e24f878b6212aa700c48d078e3802255d2fb09560082794c845241645326e8d01b0995372e6e38dcb07f20fc46e84dcb9b960ffc7944f67a8be140c5284f11814a4082748c845089138066e38f669b1b3a4c7488d8c9beb37d47888e009b8f371c7c383f307ea37527c3cdcd07f63cda787d217042a09dc7874f798cc212944b082e49ed3461430e461f9f0a187a799cf8523124532777cce10aa233320a8c15127b63cca6d7c53d089d187e8c4861e9b5b36b46d783f91ddd36b61ff83f11b593d9e55c8c3a9ec300ec30c4f2d813632725d8c9671761096614982589e4b186430d806f2135371e7968f250802371a784c0470e793c1602383cc9de33c147844db19b623bc41fa8ef29eab007400981089e9b118c0de4f4988de41b279dcccd19c2154467d4f338a1213dc6634f31877e1232797c1cd2242565a108c2110eb13c6608c8b768373273c5ee8b7d03723382304c5392a92102c87142ff8c120ee417f47b38f661a5a786d4410b313c1e2828a4c9def066482a4edfabce57bc82b4ed98a024dba769d55f08913b1e1a691909773496c1df95a704161bc25cdcb9b09ea2ee2454c3410fd605acac7477f91de4b820fbd3fd0efe07dc4544ec3a6523b06319944a9d6b07e42e24eb38b52237a758c9fb237a27fa757cde121013a5e74b81292aa655840ca8e819cce375409c8edc928706c44a14e438cbe063a6efce8103624d1c6104cab87d20e6e1cd84c699131984721408d8b52322200bc0171bbd00160468004929f0cdc4a7428f8c0a0a3a215c537085516b62d68caa8e13018c3844ead894a4f4a142c67905091f2e3e5861881af014406b4ea98a6e43ba6f7c0692b65120e33a84829bbf00446ef408b8a6e37ba002c08b0009084e8d782129d4f14dc9434219831a08621c7c38f29013a8e9ee93ec9b8717f46e14e81930606ec4e249438376250a4d4c0f512b9269619b8e80871f52141c78507149513f64d484fd09e22692744c50509f22ee2743c07d25813a0e48689609d033e7c9c94e7b9d163a047438e831b1a09e473ac1cd232649e410a4e718cb250e2737ca191e3d0f263318f8309860f22736c77f12412c9e33584a1238a36ac0819436874f0e9c1db8b269cd307cc10082e314fd396e0978e969ca3394462884eb1891394627a85011945392e335948d286d390e15e89610e6a520a715c5a10b011dfe1dd83a912c23d2c94d42118efe0842714c50b287931b627c8c6c9c4b04648934e238bde27324c5c98b1e95387e15b83209c3344048c04e0f83661622705c6730cea2d9a6fec4a51241262e127898a9bf703a45ad47ed833a1fb26f9c363038a069a6f8c045099d37b6083802107521bc2504c6750ce22dea393ca090e4d37ae33a937e9bd3141465c40ef859203ba600c3bb0752520a5dbcc0106822eda4c0c2bd1301379e2af8ae4995f32bc1344ab98d222ae26edcc3322c1370e2d494d09b670ec415e89609b37338c2a08cce9b2f19bc35c4d858d9e056c6e1496da9e203fc4b6874c9b0350c40034d7da48a2dfa6bac05b277d33a64d6859893db026c155473da8da0422226c07d08991b262f786c88d2712b46584395876233a2074c0e90d2617b44f683950bea17bc07486930bda1cf43498d138bda434a4f6c3b921a51cf61df83b1299a30e22e3cf4b098d0bfe49085c7094a047625388ee81d31a4c2f6839501d2447410182ff15c22b542f784f9023a2b7217fc6930bda447410185ab259a03a42f789ed0a0a1a4c2f6911d040616ac96680e9072a27c408ec6930bda447410290d30b56199c2988227279218841c88f5705fe504419f811d2b0d03a61ca86930bda17bc2d5911d259a07ac07492991a26293a074c6930bda447410281eb0b564b3486983950cce14c411393c90c4255d41c882ff2822532ca3890f1081a03a418482372b0e0cfc39e945d24723d5c0d48f49181d1cf607d85050e79344e07d850526010e56349868d0cce14c42f685ab223a434c67392cd273a23bca9d916f072a0b043e648ef840a07d401042ff8a6217b4970939d040a008208ec2ff023a23ba679c099014e1242675c3af219933a62d483c517a5336e871853519b61392673c6670b5651e266dc1a5283133661688ac693534d844d44cb18d1a5372657d36d04d932ae1d785c0994b171c1d7910c991316b41cb4c5989f2141464f4c5398460352627c5330d6117ce2f98cf88a87150c66b41e783ce186a619c4a30a6a578c06f852e986319742944c23812e504a60fc6690946198a603c3bb009530165cc802097a719a47a59470979b0eec20d8039099d2f1e79887ee97870d741af80a8977b013c1374bb1a9424a824b0c10512c12e862ba819f0a5d16ce29c865d0b662e641e58920973f11246ed844c973336142644b958cde15147d84b7389f243a25b6c4631bc9) (q (ReplayFast.packedGroup 6 0x520c2eb927c805f00bc3e64151800e0b9419e85c90b621e3c0178525220900be0b68a1906c63d9c7758eff1dca09dc0e682152242384421d95771f21008e1878311000a08ec11a82dd05c208fc011802f0b6656440a881e904a229020a8c5390cd63de44b085c70ba20e4c30b402f820a19ac2d8815321a2477401781e904a205442618f8c82a33e140c1408f83620602017cf791d05008e17082dd0bda19ac1668981005e174c2eb85d90e7a198c0068023007e023c2e985d90e7a00fc1388a6e811f072c0b68ffd1eaa03c47548f7f04e2023c2c684dd1ece11d40a8402f85c2260416e866b059a449401781e7a4f629ba017c5ed24f600bc52041cb873e185a017d27b0b623ff429d86b1011e11d42ca802f007e40d2017d27b15f63e8c7fe80f123c63d9c0a8802f1c0e00a46b841518d361f5c3a887df0f021f643ca8407245e37d44cb92b90dd61bbc758872d0da619d48c981ed1d720ae43a082ec811f14ec0e58449007e12ac7c2400586220c3c002808f047a08e414a860d03ce484c3d7866b0432054417291e10cc2196c32f82bd099600f4a4e82710f9905461b186af067a40340a889f31e3d086614a83630c1a079c3d786c50cd600e417094f500ba43445e5821928ca3cf478d429583ce1b1419a82bb000e478401c805d012e41247d3421995f61ebc306850d0eb1079e14a83350576001c01c805d16365022047c311000a0c3c04782f3043207143068dc50a7a0b5485684c1108a15c40f38dd11c86185a10cc2e104310bce188830f0d8a023c19a800505e6001c0fd88f685e70cd410cc1050c1a262c80d82d4811f0c3c0e28311000a1ebc3068cb31bbe3b72002c30f0622001412182390466086414a808f0d5e0b84174c4c9201a1964a1d408f861e0c4400282430472086414a808f05ca198426484cb0a7a00f46d6408f84320a548f081c502da0d8c362803905ba53d402e8095012e023c941902111be0544611928905d251942bf8e8c85d30d8c2fa8e6e852b07141b18cb314323b2210cc6c5066a0aec003803900ba025c472808f81be025c0b190491635001618783110432071400286af1c9500161878311052a086400281c502da0d8c362866b0b62434424682d5215a0744ab382e90722008446f896100864584ada808f1f261434a328df8811f0d8c04780911e2e36fc2008f1e85d305441c8812712c248e214ac219000a0c4414a82d5215a559c1c8912512c2360216ac48d07fa36e214ac33506220c3c362845a84330014188830f043232cc0b68363038a28647898dbf1d963ff409c8e4e84330c4465980051c020c3c362866b224a0cd415d821903e608043588295088236dc6dc42958d8a32cc7008fcf1f0e36e46e380b3217200747d3421986220c3c65980050cd60aec19a80071eaa3ff47d18db91b8e3d340598463217209144728f970bca037c0b1852305a9063e08a88e4800b1724188830f0d8a19ac11f823b046a063c73d8cb31cea0cd415d80071eaa071414a913305e600141388219007e3fa46e583e4852b1b1433585c91cf639d40e28007066a0aec65986b11f9e001410c94511fd20a5451a81c51ffa32cc6ef8ed11daa0fd46d042199f462a9a002c1c51ffa3e8c18b8cb3067e3f2c1958b1b01be138c0b1803f02fa02cc22583f107fe36347c282771ade0ba410c84d1000a1d141b78f0b08ae3b5273accb3059a0d8c50c8eeb1dfe3b946df82771ce939ee0e2853d1316392e1708dc5a01a13240a884a7024e48e24c5c53d0d8a19ac358418f847608fc1878311091a063c65983c71f82262c551d27b1481262e1b18a191f21063e7f88a410476478411a823f06220c3c3358aa3224a0aec0c7898b25063e32551c1c523c217241668363143237140a88127154639ea6e2d1e10942371480181d104e2010c72550039132175c7b791049b8b128433582dd1b893ff67aa8f04838306640e085a09feb55b409481950b35314e0828e6c80db16e40364b8998462592591d4a50555171e08285c6879b431c1e683c6807700ec10e81e88407080c9704b0f961e0d341a38b88961f2c3c1a28b22879b0f3432b878e922352b462941e783ce0e742db891080db01b484d4ff1867a29021cec84503ce0e741ef8c9c9fdb1b3c2954feb8abe24ea5b9cb7328c93fa605393429fc332d43118cb897b3080c1bd478f8f1e3c421a0cbd9184e0d045bc4bcb8132026c31647dd8fba2f2a5c6c67b0d72521c3f847dd8fba0d34a3e8b8c9f87462430b4f69ab5609a21e9c3d307ae327260bcbbf18123f0c5ad42878abe0a1a588c66b189d027e60b9473068a0d1c588406d80da027c7b442598c3a096430b4f3d9e7a30ea7efc6c511ed3f7678f8eff0c823c5a5b9cc0304be0d1c5b948e991d233ea612c1b3036230926f9d553146615b46f94e6d9e9639b278cc5770b313a362b68cc70f623c647464fcb95f62fcc5a0834718d53c4e7898dbf07f63c7a7e4c53b22e936ce32f8db30b8927b605389ec9f233e446df41e787ce482c42280a703cd3f0657d8c3a962f0eb458b845a9f67007429a84332bc5084e1098a409f5b028c04b82aa9f4f058c4724fa3a93e41ac1954ec99bbe3b2a75fcebf0c823b22488c3eb2936187a47bc45b148106e60dc8cb6904710ac29b8823004123a62f78cf891bb2374474891109ce23da636c50518d9) (ReplayFast.packedGroup 6 0x25206cc0d912c10256301830f07ae0f6c04a848b23ba258406c85b1044207a412a941e812b465c2488245012a08844b0418f890a1b1486840238d8a1ac200bc14b0cd60c3c188800505c2005c0c781ed19ba0b8c0788a4104de060c123829d0432008c64941ed8b62121475484870d8a47743588df308724ab20c7c3dd0009052e16e80050cd6063c081810502960ea41d984c30bba482401085a71481063e187801705c20b8c2d88005062219ac7aa814b0742011c78483cf02121a247548015031e3a1c3e58247049a084c34483630c060fbc1ed85e30bd202a41228df3053a15e40f6821984be300c1bf8e89179213b45e04213813e1f7440a946483db36fc78b8ee51e4211642a9418f802e3d5402383cf1d5219ac2d88f090d1219646f1831105c20b7417180050c060c3c12c8219087a10a412286b11f5a2c8c3628577252d052e9fa800480471bf434c87d90eb61e5460b84bb2376192c3ee831b1765005e16e82e3000a449400b814b004605461d48960829716c40a84023802e011c017912505ba16c400286030cd63d546f18f0916360f3c59586592aaa0b8416e82e3061e19ac7bf85e5048a3eb40c74017805e0b8416e82e3000a180c187841b004609141108016806704cc7474017a24a16c433583d707ba45dc2f289611efe48d452040058622005c3d7860d061e0b341098005242608f411c8233000e060c0a5836313e63b9c7298e131e023bb478a8033039a021e0f6872d0dd64ae2002c311002e084c6dc8087000a07ec19e82e50cbe072e42285710c2d00161888017042636e4043800503960804132d44f238a40620e5c00702970e74a27408784260c4400b87af0c1a0c3c04381fb067a001c17283630cbe2864143884508c63272043c14b002e00140e58087206a120400983e68397290429d8e908297005c188830f04ca0c4400b860d000a0a340fd833d0296072c138428d82962902143cdc11e2a0fd478d42138622005c002866b05c60b741708213242600e47ca94f500ba025404d82871ffa130c8f0909b0b32198c26f868e850f21141f383eb08964cb47aa4213802e00141098f43050e21142b8861a850f3d0c14385bd17c6187a143cf551bc60f9c053822a84270b8c18880170c1a0014122821300d2436c01f825d054656a47b0853b0b6e16e44b08ffd29bd084e18880170c1a0b8c12282e1000a0c3c1438dff04de09441098ffd07222582109c78b02da183410942878c1a09941098ffd008e14e480d8b172b71099655c8fcb17e631ac633899303620552109c14b0397461c1fe414b8a7621142274017802e08cc11c823d04860014188830f2426052c0c1c33d04e1052e3358183000e084c330865b029618ac71685c906c628643fc81cb02d9084e00392130cd60b9435486af042600f417483cc842716c410982651ce21332132c16d06c6286461f81cb1e3d084e0b683630b6217243448663155a286426d917d089e583c3fc81cb8bea29ba0c1d2130cd600e47ca82dd05c253d402e8095012e060c08781cb079a130c5938599288230ccaaa939e8397026c04b80950cd6072c59388bf1e31072e2d88f551f2e1cf20c1c8e51636045406f821281b316c411080d88047034487693ff0555005e0c18005002e008c0e58264843316c47af85df0c31072e16e81530cd60a1a0c1c005002e14e401183110cd616f40e5816d04320b740c141cb8b62001400b8539224a0aec2678e690b8e05461109082805f0aec89285b103f649ec88f8253054e3e7c39d401783960c3c01783630622054450c8023000a19ac2d88295051a0f1c2209459086e1874123801703f60cf413882e50b1a0a7433082bf02c237e44b9895f06fe261200bc5b104b2366c00b428d83960c3c0178363062205446318a1900460a341f08a6f03f6477439c804b00fe324a14ac31102a2318c0118005052a196c16c82db14de0ff46db8013008645cc13782710462583a14ac1cb13460a520e5c30f005e0c440a88023000a19ac17182dd05c2072a14ac31102a229ba0e5cc6306c628647fe828d0d120f8c2d883fd0e7a198c01f84a909b613745198a6f0b1a09c413781a7210900be1888151005e001c0fd8a6e805f0c44011815118c63d547fe82e3005e08c40f34151800a05440e5802304cb471429c866b25360ba432c8661045a379413282e4843313342528aad07c9072e187831100462bec0e58363143214342fa8f1e8397072c0a88007040240620e5c151061e0c4457d8023043228640e5428d987e3c4a10cc66b224a0aec00383fd03e608047c384631f0a37942f1910482a319ac16e815102a60864143c4c31f0a3bc210cc2dd061e05440a9831115f6008c002866b03070ff449084630cb237920a8c2e105ba0c3c1888afb004600147aa8ffd07fa060c19f8a1906560ca47d1802f04a63d5485c85e915b215ec0a841838622008c1878afb1ffa060c0e5c3630a1a3c4a0c1c66b061e3d540118ffd06222bec00282dd05c20b8c017823124f63e8c57d8ffd07fa16340a8c5f51ece525a017d12505ba0b8c1878245005e0a341fe907921aa094c7cf402f8b6252a488f89ec804708d411d823f000a0c3c1888023005e4a6c25291c50a4a2a7a017c02f0bae001c8828a9f1ede10cc2998286805f001c0a882d90cbe196c33085c90cd64734017827100fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13c42838c5086d30da462f4229858608a21c9c4a1201a2e6437a8cb1020d0da627a8cc8868300144f0433d88f22e5219ac0ff285a543a197c0f122c1045608a8a2c865310bc91a8537045e327423980a512c90c4619b82530f95072e1bd85ab25c254c40e5430584a2169c861862908690bce357827085cb56b4021878a85c310bc91a8c9d1796119c06a42dd8a1a141462442db8d86313a16cc5ed22390b56299852a857f13cc9d942bb99aa26e45e48aed16d10aae04b940a83d3198c0f48f4a852b2114905861a851b3e7c0b1428797ae2f042738bc884bf1074861425d8a7252e212acced139e06dc6154241939226bc27389b8844312247be40d984a6036210cc46f277d084e5c18cfa8407333465b915519d908069118d8a83f709447b441f7996e13fc67641f385ba0f220f6c0211bae037427241b9ab5a00fc3c541ad88360f6424841a7894610bc7539160834711cc64e418f88f21dea0c1c5ef16f505463f581511e890016182800482cf0d04ae395d682a3091c0a390608077309401d81bb139104562838a3e81df143453c40d9865e03b408a403b984a2612017c3b32a81005e0dd8938800f43fc2178c9c800b00141018bd910a216ac0e54005802e001418783110cd600bc0038a6f067a00ec36290d1192500ee6ff833d03f6478401d4007800e005c188830f01b207ec19e80ee807707dc16e810518a6426c2d38251007503be9f3815101de30a45bd8bdb139a2bf43c340d9861e005c0038a6d27ce29c42f786970fae3d4c4f99190805f001c00b830f062200bc0fd80d919ee33eca32833d23221fbc3fa875b0ee630ac5ee950116f90366017833d03f60c440038017061e4f9c06c815191d230b45ef86970fc61dcc3ec875b2a022dfa06cc017005e0cf40fd8007061e0364077c5ef0c4628647ac40d98e4e03649f386970fb21f8c3ad877318522deca808bda805f0c440038017061e00ba06ccc29196a141440d402f94de00bc53893e701b2059c71140d9948227cc9258f59009714fc3108808800f001c15d830f03f6094c93d82a31349001e00b80050096036418783350576052c8928151000e226407783a92861054625181a30a6a0aec19a912506220c3c33582e30206426c331868f21c605448418257043a042206cc04b061e0cd48928017000a0c4406c800703e608047368fde81b30aec19a91250cd6040c0828fa7213603b412b8f4b12c2198c1ea868e80970c3c19a8017062219ac06c804b030629bc017c02f14e1060e003820103e60c3c19a82bb02964494188866b0a6603bc0d68feb0d1d059e2f78c29133632d2017d3e7005e3c1c34c402f805e063c526404b809629ba0a5d49f11ca0684195404b8d8a29c4025816727ce052c3eb8f530306063e07b892e8307329c7f0900b19590366002818314820aec19a830f01b1060e538866b066a0c4418786c501e2005c5378167a7ce052c025802e82971a64364869681b3121404a8b1b11ca0cac1978097014a1df48f38598812b011c01f8626805f3c1c3eb8f530fb21e54017404b9f9e2902017ca6d144e495c7584027804e04fc09a8d88804f367409b8e76802f005c002802703f60cf48ee82e50cc200bc60084ca805f02542f3802703f6005c19e82e5057e00141ee8127012a0c4430182bd061e00bc8ee85b10cd60f5c0108059048a0a9c06c804b18b2324a025c04b0c2609bc6de841b08c2163491c404b86c6187412e804b0742084ca3a40d9867a0b9432d8661074e01fc02540958622009c0fd8017067a0b9415f82bd0cb60ab4330830f005e47742d880050c0619ac1ee85eb220a0f5c093820f046208cc0108183008601fc20d8f6f08c2162c299858d0a56051c91c8b7304be324c37e8e890ea60bb2013c005002e009c52085b10c060c44187866b076614f475690c927fa226426691dd19121b140e2856d0cb2129c868812728620cd41b18167034e0364315873b265e01ec22486f10bce025206cc5b10c323d7c2f540279482052c315830f01b20d8c00b85c9000a0fbc18883dd0bce063c11c8237230a27cca2b8eeb1c9e3bfc6df8ef5004e2244817418f800a16c400b80d9029618ac1878603043216c43c791dd07ba0c3c3018311031e520c17286a90d5e33041228f731c5606e20a5c14b148103460688b22829703642d880050c06441430c814b1ebe196cb07414ba412036400b85b1000a180c3c79235220a18647af960f28b6052c8c2943101460594120414b800a0c4418782e50d5e08640a581ec843310442438211964609120f6ccc1037309147d694a51ee604a491c418f876e577a084c32901da0da206cc0d9148103b6194819d065d036633585b10576005c0038201224a07cc255831128ae19ac2d882bb002e001c100912503e612ac5d8823704720cd40028603061e0364242853b07ae50c410885dd01da239419780970c26035206cc1c52471025630981e8802f001400b809506220b8c16e82e101b2440411e810881b30c3c33583b30a7a063c224845123ba10b406c9030812b005c11e82e3012a4404084c1831481025600b95d1000a005c206866b0b62001400b80590e7a196458d95550d12042411e805b0c060c441878095005e396c0a5cb7318b233ec77781b8812b042404086270b02396a00bc2e105ba0b8c0028311061e19ac0a58017031e) (ReplayFast.packedGroup 6 0x2f5ea8c8f80978f03d40d994ec94633134518839583fe072a1c3c68b0cce0e541608386977f180474f4bb18ee61d3c3b08ede973b1a5c82c867118d12e6e19b8253219d2e0ea638aa496e7082c0fc802089fb195c32f94c2848313f41204b69869a0fc2597c6af260d2cae02483b904191e8609a81371b49190e87283fc841b0764002820c85c314dc19482e08aa73aac32f822e889719242a98642886b430c21a918480830ed41bd85ab263a3274861809b08fe112c020925c89ab126433b854909ce4e0c3f887a109a91bb67c286ed289e112214cc3370b56065c12992dd09563a8c9ec82990b652c9e361922c964705a42d58328930f261c1f241bd809e06f41384b1b8fb21f5c3d38f53073d2c5e0e48bcb25e218b2553d2391c3a2a9c981813b1b052a9e70e8d731aed009e0138aa695f7459c1f586ed19d12b666ea8131027a363a55ec6bf157929e60d8923686df1b8c1b781331b7529b626584cf0cb21a9c35141f38cd607ca097ce311b3e04bc73c4a3f8e8a0fa2519c271148127ce29e8a409373119c31649a58e5a0fa24d1c0ef1925266e0748f58928f0c7c311894683a701440e942f585ea3b5c77086391d8909f667d82130e0a2f720e9c1d304fa41122ddc667075e0f0c2dd90cc932f5254010820b1949262e10583c306f526062d78eb492f31bd490849658a8a3f6c8de46c7a02613c4363495f8a6e4cea2bbc57722c5253607286670b5601dc96e8cea8aef3f648de4199890a14ec8e98199016215da1ccc2c50731252e2d582e0927716ac7b049178a6e10bcaf1490d81fe454c2e949038742434a47bcfbd2379237e2fe94cc915b45648a64891883a3cfa428c5fd0b5216b4a65481b8b564e9208ec45924fe04748fc48158c4220262d592348ff315243e6c5831c2e49023e5c46925591efe0dd8aae89bb128c29a85ab183e13744a694108f1f31942a28c548f0327443c08b028f0f0ebc1e194108f0303fc65c477d9f7605ea3bdccbb01fe274a3acca5101fe24c23a9c62101791d1637a94b68e7b053c5794739829e5432396c6f51d591206a2986ba81cb0b0c07240b1813610a424080d4812b06fc04a80b08ddf42ec1e584ca86930d2481146eb978e4e0a364c2c122311ad67c29281089d0e5e2db839681cb07c4072468f9d7a48d40cd95551846067c2ac462b9d7a10bc0d1461f885e3ed48f18259002240d2309c42f1f6a11fc64e865d2aaa3af40cf94ac873312b41cc45f38d9e3af22f5c261089d109e29d94e1084e02a2058c757016206fa057c00507661d5c0df80af0c4d17a610681d9214d068e0d186168bbf094c2b284ab231e3a8a2eed49f09c9176693e861904ae00822e9c14f2349158619b825300d215c425585d282a3054491a87610c421582103cead0946226439a82068ba70b240554069866e094c93d878b095601a403f93d91d463fa41f145d18f1615ec03f93d880974ca402592b68b67094c084444d8b6214dc19285b3085e10ac145910503360944010809d0e764cbc22645c7a6ee277a2dac53b239a47ac32a865106b516ce03f83b723c50ef63109520873f402c1cf83bc864b10bc117894f0cba0c921adc25322321894154835a8ae3094ca90862b0211067626680452156041a0bfd0ad2a95058e20e83bc81df00140e58acd192a15c407480ef03962fec4ce8163191606dc0bf8bb3058206745204571839603bc5fd899d02c6322c5a68c9526e231cc9c3939901e215148b08c8282c700140e58acd0ae203bc0e58bfb133a16cc5a680e920b216540b18bb28b6716d41a380f101fe16cc6398c7d22c2320c2a8942b02d606022dacafd248d16ce07880ff238a31ca26fc2c709bd0a167a98751050916563ec87e30e921d6c3b98ede8ac31fd4994419d836e0cdc337905902e24bd43ec833f053a1c7490c8271028e4d520b1c2c114821e2cad68eab223249ec1f1800f033a058c7df86250ac210c4618457ba2323fe493d4553848e51da2a3c24726490a362d98af681df00142bd81cb051a03a40778cef160627445bf8675055e542a077c28d01d217b42bd81cb0d2216542a3855301de0f74714418381d2060a2d9c9c5238e2dd22cac66f051a03a40e5854706760a9493d8269048e1a643ec875b17662cbc5a6428d851a15c60e58c94851b151c1528571000a15ec0e58acd24f60a322c6c0051599162e311938089f313e42414581a63237ea2bdc1cb0ae207545204571800a072c1ed8acc8aa70a9419d92e71c3209a22a3c1cb148114b656d8fd116b513ae2f98c6489c703ec4bc40d7852e035a26fc5b9210513762518fb2813b003c04e42298b6a08a2255c5b71e211166252890c851f0a3c3df44578942336a220c0052145086e01f891681af11c410d40318062035a04ec09d1b0910f601f8902887301ac49d4325864a252a21ac0a70d690ffe07f854687e319e4a6943e3818637ba1edc77718e50a3682c87d71ea61f643d38749191619bc4ce8bb320ae03c48b08c83201615148328623202231f464883dd186d06e612995ad05ca06e4007801311320f5c32f828d1d550f5e117862508690f3e4b788ad177d075633481d487930cfc3108b3080d701ac037852c860b199c2d492db07620f241828394879b2e6c2758b9c879346bc2519470874f1a3408f84ad28310e7e3109512873b087c841436986d2)) (q (ReplayFast.packedGroup 6 0x2afc1e482951746263c94985d5146a30dc0a7895f18a90f26632834d17460a560a88bef06660a541738ab918c628d461b873f12be1e3c62d429582a22fbc1878abf18ca19ec4c78295188a543c3a38a351ea6564c7f386b707922e8a14ac15117de0b9c55c8c63052a2e8c1998925186d0a560a88bef061e2afc4c78c65069a564c3f787490eb6415cab980f1029e2a3a0a8c15118b60a5459e8005131e2afc6329399270e1e3c07891612525054614a8ab918c6054451a83370e7f3f2461b4151852a2e8c59e816d18ca28d461b898f117a31842d8815118aa053c576873f18b628c40278fc8852b001414a48bd98ca519c3fa800517622afa14acabf18ca28d461b829515ee2e8a14ac36d18ca22f41608337064a1b241298eab01da315419f835d15ea12ac0a38c63285619945188b9b0036003c7c3829495ef0d144b4898e95eb3194074866f0d2e1f5c7a9833f1eb246443108af493d32bdc1ca89e8995b2f0c3644bd59696284a2d9c3370b651cfe1a6942a864f148c193472f8af60b920ccc3b32192121449081990e5e128c39f904b1e19265e2d68996977314f45dc4a1397aa072c0ff8a12994b17d481d47c78c421f1a64bc53322e93226704893698a30c246154c05828e154a5dfc3b91a252e46071865d23f92c6e93e83e495f31a0c5df4513a3c6128c44c85132aa923461dc853911a2011407140e181c20b5a541cca90a06315a0e3c005158503560a781c6818714dc92f80d52062030c1224a098cce4262471c45918091eceaa9940d24e11cee39d95208c770014541419991e606622e6d1891cd5163607b80f5150116060ff82e48af716ac11781f9041656c421980208ae3126c58d4513807e4ce21edcafd02e105260a483cf8b1a00140a48adb160614143378ff30fb21f843ca87bb23ee41748dd84bb097e2bbc57384970742456c2898af682930b340a483cf07b647dc2c043db82920f3c3d982cd07b61a446f4850d25d214ec2b885cd23d6566c7ff80e90c7605b4242810b1a4d15c66f48149079e0b34348836d068a314418a41498f660b341ed857b1bd2143497488e30b6a17342b881490eee31122b8c25309560cdc9ec8ea3067e3144034857103d628222bdc7b3172232e43378ff30fc61dcc16691f715f24c0418482c103d615ec2e64581a48a16048e847b38eee29322e7c6710f66173a628c0e918a117365578777181116962d285cc94132824644903b0d2e2dec3eb8f5323222dfa644c5ef0c7a060c85b8c28849702dc1254c7d8a7e13923b4c7692ac6012485740339b8200cc7674a4b995a0e545254c67829e4132629c345133531464cd90590fc61dcc9a7459d8b3a3662627c53b01dd30be64f84ff198919fe338867e97432e842b64be1801e0b2475580809703143c7b1456fa1f222fc2b740e38216041c07184c6960b34ac3584a7383d6447221ac4352239075e2fc81d6886b10bc21a49d3800a2b6a21cd363031616ac0cd8257078610e2491c1eb05b120562d688ef19491b6e0c585ab0336094489483c30d9d075e34386650ed24c742d483c30f0e198c36d81d727851dee34186a2888f07fc88e85ab256a07fc0b486670b8a08fc223804f289d111e358844704e1071ea7887471f8e40fc88481c722290d6667b8a7306b22f844918c1f192d1206a528cae86b333f41ac8c4e8757205435c4359859a0d6482787490eda0eac6788c970a7612021acc359185e0d144e990bf0eb61db41d58cf10eba3ee482b82cd090214e43bd49d383d6091c53982cd09021abc9b58359185e0d141b8876d0e92415c64b82cd090214f43bd43ab86b230bc1d589d289030d646178345160a274c5d887f50902415c42087470e9206dc81f876d19e254348318147029e3394a5e94530c661ae2240c0f10ef6403466884810aa245846724359992e0d645c08be114e6248c67b85ab25ba446412984ab27b10d665c08be114e60d6467b8253127530060d98c00970333f44e98a7319ee0cec1848b81192e16ac1948ce515da2c9c678477d81ea471c0d9877c84bf091c12f851c989f00145824b85886e3d8cab290ad078e559c8ff916095f326ac5ad848315b51f9614b8f431ec119fe33f867717091016760840485fb15244b886c685f315243f2938285e34efc10c8ce883c30bc40f0830d05fa0be2389d54925ca121410c42f9800a2bfc0028b03155e2a241a393110e261daa10ec7ef2651078600282f9045a08d488e8b00821308740f081088dc72ac40dd8af885f30be417e836f800a2c0a17ec22d046a447217cc22d05f2001416c959c85f300141788231046608b411a8c4f05f20bf488e8aaf000a0dbc33786970fc61dcca49911d153a1b244f5436f83520dbc37181331b81313e88e8aff223a19bc34b87d70e273d4c557925715110bc61168235223a0bc220fc0112b090bc61848f43062608c4116820f000a2c045448deb083e1a5c3eb875105e20464573871313d5107e002959c85e30bc417582ad056e0cfc20f8a9c989b143c2b64c3f992e490464d4c338eb227ba618c41d0c424532612cfd320ad307e2d592dd0cce0cdc1928253223e08bc6da8ea327b25684755835b1f3e15c47a795ea982f1804a4c47bd893a15443de42e58b56094c1bd831103360b92601c2af068e508a600c4ff0aed2f6e303954897b316a42fc868324a5) (q (ReplayFast.packedGroup 6 0x187e86291470c35008e1c9801b0c3e00140858669098a0ee4aa5804f061a0c24011461f8726001408583b30772184a15fc2bf0b96030a309c0ef061a324a1c9c2c5000a042c262815307251376a4b87a109b9167e267803d14fd1676267803901c513c627890c08b1b148c5cc9339099113c623790df0bfe1f2226ecd8f027e39f224ac50908f2383a249c4952ace42b424944d58b1a255407d89328927124ca4744958942452c24a84e487cf1bd408583e7293212846d84493801e004ca3f8122889b14ec934443587d2513c90843fda89e0ff21f8c47118950ede19d86a90d5e013c14d8375935a1d141f2427d999a09f467040af876602ba0ccc4a7094a2dcc0e540afa7fa02bc0cc430ba0ae284a183c00513d10afe2ce8e728187369c2cf8e7e817b413c509409d90de0c1c1ba8549017a0fc4061873f013a10d43f795930615027626885790a6e10bc30982e1076e19740368ebd013a24444af8c2881871cfc05e83f10bfe0dd48ee85b1062e0afc217844d03363d7c6cd861f0812030a15fc0bd07e20c1c24990650f4e0afa249c5ff0d061a8c3608c1a87e302f41f8849306ea0024268830702a211e427782f90c422c6a249c86f060e152421a87ef2b263e04185cc2906162dea21ac86f060e1e9c8328cde87e302f43328375060e0c5c26885790a6e10bc1f882e10cba197c32b8ebd18463dd40d38b9e87e310bc29b86650b620024341868f0cc2128c5cf849301662e2205ec37510de0c1c17e84d10af20d642d883f1086a14dc21780bd0d1e188432986590cc2128c5cf92c308ea0be21f8c37510de0bf41ac830707e210d621a82bf8f6e0afa21ac2fd0f4e419467043f1a3ba1134537430786ea205c26884d50a9219e426883070fde1f1c35b430786ea13c41a282fd0e921e9c832830729e2415c82780f103d6496c1f88be8860f1e9c832837509e20bf418b8579086a1e3c07e8307170510d618b830f15862aec4af843482d754340b5905687e33104623895f145d0dd61f8873f06e90fc61f8873f17f50fc618983f086eb0fc4268837506262f9c26ac47909de1f1c17c437587e215241ba828f09aa31d426e8efd17f913761478c75061646e45a744d587e2137426a84f1921a414226ac28f069a0d145a2830b17ed0fc617e84f107e20dd41ac84dd09aa31da26ec5490cf2139c26e87b70fde4d2a26ec795249e3eaa1f8c4f105fa236418b85490af21c4c61d8f3d09de0fc42c1834d068a1edc5a88bff0e921e9c345830f20ca2b4464394f109ba31da278c2fd192513561ba8317251a135483287a90fb613c49dd835889ab15244918c8701d21b1a1bac62328061fbc3f887a70fb6419427884d506ea321c649928d18ed0dd631194030fe61eec26a87f50ee61524189888f06ea2fda447c28f17f60dd61a283748e2724943898c3910df2434a014713924a21bc18b85490cf2404423c871309de0fc446a83590b060d341a287b7169e2ff43a48687061e324456784dd29e231d2437c925111e21ba492c99f0e262622447c549029e41948bd87a70c461edc61c8479111d248e2a48b49175e2664ac9890d8fe61eec15f44f18cf213c44b88694911f13bc2c1486f990a30d4389c4ef0e2512062d5861912762f2c2404851800a2b720c9c9ad032510d62d584350bf20b8218ac005062920b632387df81d21a5a3e0c6751f721f6c9bb89230d2d038e07184ce829b053448647a3869a4fc2171c2e32b7d1cbe14e90628e2711e43fc412182423f42314d5af0e5d064e0c98eae8b6b403c38945a581ee30022a3d31d10a10e5e2d88396816314ec058445783aa16d21e1d4a717710476a53811c813b006c04e40098c5200221cec1cd1e1d0c161df8304870f16f422b41f7a5d207da036c5b100d90b7e16f8db286930fbc7b3431d81ea4eba188c31d0c961e8a14fd5bb201903e61e48151061a151cad780f9053e307c51c429f853e28e4ad785ab03fe1cbc188429f80ee28e207cd5af0b560b04333839d039607fc10281f50dce28c451d80f921a617f443740f98612072c0f580e92b5e16ac33382c10dce28c433986970fb21d2416882b505660b5c3f187730fae3d4c3ef87c1070e20b44178a1b146e4904311919101f20a7c0c885550b4a0d221ced5af0b560b04333888f14621a34673940711de0e741bd83c325f9223e268885110df134479947758476072a2a3c30d10de223c2a388c5132a2ea43ba8c4912da28c451d894d18791dd60e581ff124a1dd22a3c88f072a0a5418487d90e92151c505895181e64b822a3ca0b147603a42a38c531435151e31086232a56151c5f8477581d20b3433382950d2e2e7446286730bfa16a49708a310eea51e40fa956b124124963ec87491416413c45ec1eb0395223e5d38993111e311c51c8c3b01aa2c8c62b488f94724a3c61d486f8612223c0748395141621bc0f592e1173a1f5c7a98a3b1436519c51b488f86121b1451c8447187521bea348a3a8f1f31746358ba713262fcc39fc1b717ad0f260a883c92a5a27da1e4cb4310de17b43038b4120b21f643eb87491ea62cd44a883c903d627dc2d582e50db63be45868b3901aa2cda1e4c95110de0b5c07880ff166e2ee44fb429581d241620a8c295167a05444474295852a0b9c55c8c6302a22fbc51a8c370676249214ac2e71572318c0a88bef061e) (ReplayFast.packedGroup 6 0x3f2440040bf8096022c0318067017e1ffc40e880b22ae07943d687fb0ee61d8413082c122320cfc7f240bf8116012c031806700c2001405f89091172219c0db8a970936127447588f900b61df443f40bf809600140318067011602fc889871b1f8e455c0de804b00be232c60f8900817f012c045806300ce214c45291570f5a1c8c18e404b817e012c44b832511b502fe025881d0096080433280bf03ae14d448986bf22c203c40d694ef10cd075e025806300c223ac0eb875f0e4244ac0d340bf817e444c38d903f03af4ac40eb426d800a21620ebc04b034f001443340bf8116018c03087ff000a069a025c2010cca022c05f804b0ffe075c29b8325085e220404e88a30d0a12a484a891701d6198c2d588ae83af012c045889c8097018c03280bf04da444c38d903f22ba3d4c100805f04e60c94025888d10d616ac0eb832884e7221431488ce84db09b41928629102509b605f87fd04c21d6c3b683451fc902fe10086650116018c03080bf0ffe22ac35f853322660a6c44081a790a64ac43af8721225609cc44f40bf840202fc19b8325192e233205fc201011609b43fe8a130d7e14cc13f829b1112213c33c81a7068e0c3405f41a7834e2212139c32f02f1069e0318061034e221c895871b111a3d4c1d5426d80c60184032915d0ebe1c841368273102244ac52581a7119909ce031806522ba1d843fa946707a20804045827f201e2d644038679257a188454f426d80c601948ae87610fea519c1e8820101160c1c35f853304fe0a6c42d8679257a1d4c42b42618116018c03287fd22ba1ffa115c2010116220444e88ab25622af442942238412558a100c8470402235c591891a8403241440c808b116a018c030820102ef06c40bb42018116018c033871b1f8e442428e884711ce127409788f483f714e4a7d93fd253651647b1859b0a461c220f3c3bd07a107961a3806300ce455c7f194e4817f21b41a2886a810b10ec04240a980be02a403180651bee420405f82fb1b25070e0028852837b018c032903f037a2294484915d111506f681f8fc700c6019c03291570a3a454444b41ab8fd62132045c313108e022c19d81d511ce06ac3af81bd1126115c46b41bd80c60194958832110c60adc181887c8357206404586c300c6019c03087210f5644ac884886316222412045c0050356022c189890510c6249c031806722ae1eb4391831d103106b643092b081170c4c40c808b000a218a045c847035a022c47341ad80c60184895871b207e4ac4449832511ad022e46b832501160efc48d41ab8626243a0d2c253129e154c3f6861a833f443c7a08147083a154a0c9cd271a4a18e46964165861627a20a9d5af16e607ec010412f80b60c5208fc201025d034e027845b012244dc83b40a38e7a2a82048c3dd0122034c1dc80052192016c6498acd1f422d3492380f51339024602784a10cd21a141ec809103e207941348f710b4d024602780d307520eec002831300b61824a0d86a7201a073c342840b081a0f648648669020e07b40e28fa501be51b43e880a3212a183c30a8f69045a0242051c1c50ae6028c115862d01230d8c26e80270e4e059c04881b3057d034e00285bd2296034c022810701ba0f7445f90c9047208ec7b781ad1f3a2f2c7bd861681a7438c353941b219203bc94a8c9280b7034c01182c5000a041c02d40d980de44f2069c05b008e011401f8dab01a6432429e8daf08a210a40de40d3861a008c02d80450cbe47f44d1405ba2c2008c02d865f25b6128439a8f6f0c2e452c024841301de0a7c649406d8c3206ac30e405b8046197cac880230586483c2f080238612008c8e291ef0b6e16e40a9868d009e1284334914b217601b408f80d3235a03bc01083bb038a16ac246830d0076134c3d7805a81a746ac8b7406d8046471418481c5229647bc1cb840d154d016e79e8ed6804747bc01185ab00da128402380452a0e184a011c309023e47bc011868d0b56016c1c384fc80b716f408f82c5094219a434691e9117e11bc02d86930bca4a74180405b81a60b1425084c723de541c45f811f0d1a3dbc8f4846f0b7a452c18681c5009e0f7406c861b02ca0694148805b1f4213720b2c11f058a013c346830129b208cc13884450835036694f861129b209a2069c4a12a0e0c3411d89a2802b339c06986692126047c3468409002a003c1ec84ad07ba1394011839901b21aac32886ad0d4a067c0d182e12b2a11ac0b285df0b41036667380d3023e102c20680230cca3c0c56c8d2a81a7047c256802307321a34272819f01a6047c25680230732339c007801b002a0074866868d081610241ec840d061213940cf909301b2110402789c7154e064c0e28f7d0c2a09b206cc11f073203640e28aa681b30c340cf915b01b203a45538165000a070c93d892b1cce389c09b8d7e81b3067c8ad8165154e070c0f340d3a38a45841d340238726047c346840b0046552406f94bd095a09cc272840d081200541ec83dd058a001408583b305fe3dbc18480d90352088c36b919f1482271c06982611345088e111830106ba187a06cc11f0d1a037c01194bd0726001408583b31ede131400a82ff08165524256827309ca102400d83d907ba0364aa589a281b31a34002810b0cd20054a3c80df297a047c162804f138e036435885910c3e5364134861105e9)))) (q (q (ReplayFast.packedGroup 6 0x20b4412409981321fac958827e8133213c9bb886a81131d6c3a4806300ca191c19082d1109d0206002808901022082044c089010206f43eb8f53000a094c045836d00961a44097885b10ce19cc100833f068e1b244264089800a02043ad808b00c601940bb40818eb64ac404088290112020416681bd0eb602640f5927f03cd02663ad92b1059a12d43a482d701e207ec0f3408981021d6c9588884810306f43d3874904da022404081eb05ae0b44078864b1132018c0338098810302041304089810209b40de80890396210a044c04b059a1d240f581dd26ee210c1dc8825274a20bc41c84f50112012c07485bf00c2386a040c26d00960b340de874900c2019404081eb26ee02a41e083bf076617a410688792aee03a411d8e0c815306f43a4808103d60b5c0788ead05a2192c02f853d099a226425388ef045102060de853d0e9202041e0837b1fee02a421782298f4e0a42054c53d0e920f047fb87a71b5e00fc44c82908133147441d4081837a11643a481bd04da0adc14d805f0526020412b8021055e018c03380df01ba0264825903101523a8443481331b2902a63348615039651b443c868d0a41026602f82570042037c045836d00961a443848615062a2f4c9d2955e81030abc324805f057e02640408df701be00840e582c48133017c031806700ca3a9430e80df2135020602f8429087e0dec43c82290042037c04090150662026405442bf855e192429e805f24b60afc161843f0de20b1611488788587019c0328ee3059e390215fc06100ca381416780008453012c074805f0036137c2dc82290bb2083c1e886210b9d0ade13681bd0e920b4c078829ba4b6210a149c661055a0b4c0788ead0e6a4f62136c08b037a1f8c3b9874900be094c13684ab0ba20cdc192853d0116094c033806503d60b5c16880f1055a3aac88c80ed067e0dcc1b8829d0aca1f3c98d84cd087e04b4742426d8e9206f4025826d0fae3d4c02f829301de07ac9ca82d1055a3aac88c815f067e25d43108d97123d0a4e025829303d603ba149c749037a09b43d382d10c960a4603180670a3a2402136c2e503d60b5c16880f1055a0f0c0e1c6291ad906f63ad805f038606f4463826d110e307c470426da56209b20dec7d71ea6070c3d3871d00c6019c0309109037a0a440eb800502f244ac405429180c61c74030800504e7215c895880083af0c9400281d710bd06f603380630f4e44240e1875b0096017c00281bd03160b940d681d70db6219a0dec00510ae232c9588272831707e410580050b56017c60f81ad037a1b3c0c5878722d618aa0e1c83501a6018c38e806103850986077804a82ef213c8ae88668117012c04581770fbe1a5c2f785f507a20a4455c804b1ea20982148c04b011605dc34b85f50bde0f440b4882f0116012c0bb86970bde0f441ee804b02ee022c34b85ef07a24c74464808b1ea2012a13fc005109905de025866f0cea05dc43f426187ba23c20ebc75b0e3a018c03092b103ad08ae43c937710bd079e959885e835b1e9c3ad806300ce05e40f392b10359079e3d3875b110e4ac40bc41ada212222a0bcc06300ce06b2045c08b02ee05e20dec75b00c601940f3884d1c3e213a0bcc7d9037a1d6c0bc8879123e0984115888c84031ae48c8820084c3018c03283228457204c3ec87a70e921c74025806300ce0184002885f22564ddc47081eb03aa03bc485832522ae2402100c6212a520f420bcc1bd0fae3d4c02f800502f21884100884d10ce1e8c4278c1f10ad08060de87d903ce1d2402f8c1f05ca15ec0f593c71ad9079e3ad92b10e9221ac45e937683cb094c60f848082f316ac0de87d90eb6079c3ec875b25621c74031806103ca44ac0bc80f1223e07ee44283c3110d079e002806300ca213443381970646213a0f2c1970ff9075e89587fc837b210c41281bd0395070e89587f6837b1f643d3874900c6019c0f581bd1076442441a883103861b0c4259157107d070e29e833926ee20820dec7d71ea620c42d5804b101214dc0cd86210526461421c93fb109506b642c910910b905de184808a817f042c3349534811720ac05f804b02ee1f5c7a988b901161b2419f899b2322079a045c1770fb21d6c0454177809602fc14a88b8817f070c41582cd10da012c02f88af0f821d740de82991139022e00281bc8097022c05f804b105502fe02580bf01a7001441040bf817e012c100806300c206c407a81730e3e3ee48e3830d104902fe3fb804b8096022c031806700c205dc484881d117202fc0eb88ea817f080405f817712261afc40e804b1212018c03380610a72034c47c849d0a3a2a5c3d681a90e4605e407881fa82ef02fc02582010116018c03381ad02ee22ac47e81e5149608ac38f871b0eaa3f1c28f851b0a3a4aac476853f0c8a192c342805b09ca21dc088911a845702fc0bb81ad00c60184025817901e20794525890b078623320f2c8fd011622ac031806700c2075e24d81b1152d05de1008acb009624040d680bf02ed06f642992b1110105de100808b00c6019c0bb889d1f920cdc027822b11461d7c3d5851e82ef018c03081bd0f5a1c8c0bb41bd80c6019c884851f037a013c47841bd84021afc33286b11f9214e446341ad817e20440d682010d7e012c405806300ce442428f8805100e14e406941ad8f5608043af8261066e) (ReplayFast.packedGroup 6 0x3f435f92a902a1061607c8303146d03f607e830d000d03f6003831302a203f45f6897716422fd418280070d061994ab18185170e02745768a3117d612a45048f89000a0b2c075955517cd061607e889b14360a645f340fd800a06145628c5f060a26545a182af118a0db400381b71476054461e9563183e07ac07e874a830b0c1417f800702a2061411189f685ff0c1400382ff146a558c0f5830b000a277a185c7650c664e3a182c15101f2001c5658a3681f303e417fc2ff000d0c0e8d0833703c90bfe565815081f328d417f8a3b0c4628ec00380050c0e277c07c8a730ec90bfe00383131435071ea338bb10fe905b69f289e8800f001c0a8414d9f0a4ab42d88be2800f05b417380f902da00144ef814d158a001c1848aa4800f2a4c00381990fae3d4c62994670c424f2456040bba4ae02ea0b6c007000a061433a85ab02da1a5c34c85ed0bde4b3451b8a2d0b564b346e1945e82db00140c287d90e92072c0f581ff0b8d0536ad78c1f156d001e0e38993029a31ac0038bf317621fd4a33835902a205a451c414d974e0bfc51c40079472001c62e8151089a30ea003cc6b13260c3c561830302da311c17f8ba7029a315c00384a90ad63af461d4303932628c404e830282db05b4181c2ff174d05b602d8b410af2264c18b8aed02da315c2d580070a6a4b6c61d834b2b4e208a003c4a918765554ae081510b56282400342ff9182054460f8c3a85f740ec5a642f58472090c2e142e5840a072a16ec2c71005019e0f5800500ce27820c7c583031e4382167c00513cd0b160cc87d90e92072c136c1eb04d90b0e60f81c2857f1e7408c84d8831f11dc0c742b781fe50d214dc0ef03d61d24566904f17650a5658c91c712dd0a4e07781eb159a414c5a6426d84da2782148d30113c107260e48f6480d701ac7f640bd817a27a20ebd5af053106161e48a7c81774ca495b845f068e0abc3b9874f0db20dc41b993771f5e02ec0c281d684ff332c1ca8a5884e748848e34261943e11f41308623181d098612f8261061a3032130cc0f04be266c19f82610582446450f42619716303c604825f01d2001455488bd28d1097e6048a1f04be2b2c606425f943e097c6058b251142303c8e18c091716307c5fb425f981205a450f422b84be08ac16086670d1643ac46f422b84be08ac0cc87d90e9209841398951079909ce2a38261045606643ec87950e92072c0f5904f17562eb47d583a1039607ac82780771419098611581cb02d209cc29e826084e706643ec874903d609b68278a0c84c3097c11581990fb21d240e581eb05ae03c42d494b90bfa532a12fc16903321f643a481cb03d608ac168864b0bf64c743ca93bb21a60e8451e8c6d097108ae0028547041b05a44f042018aa24f046188f3e833303a482c82010fbe19cc66780e90d36416410081991ca21f7c338867319a64c7464041998fbe03a482c86730402297466787df0ce203a482c86730402334c47d869b060a06649dd892106d10806100805b01d2416453882010846080402d80e920b22912100c2010fbe19c40749059041a0e5467c422999ce2dca106c0e90d3641641ee82dc84031f7c33880e920b229d4074869b20b2294c28083dd147507ee0028ae08047008c37d4031804600c20f3c0230e490776011907083af008c90f41bd80464652049c023012506b601186f68017008c00541ab80461f4a0d3cbcb1372119cab286b2824b41b40528124832f361c44a418ba07e3f1c0a7825f222905e6a94835882ef329c4de937101fe1152069c9ff018722f481d40a999be403c66b409994ca0e54671408baa9e1e7c26c408981f64aea040c64b09ad019e82989f880cb549c16b406398b23332030c67b257d017e65b850302a1012e0618135027e3642011c04b00461f6402f82951096012c01187d900be1f7c33883d10ce603a434d829511f2016c475850107ba230a02fc05f00c6012c03080230fb219d434b85f5109654bc461405f8096022c03080230fb219d434b806305b207ac02f87ef068e4ca43108637032e42dc06940638096022c03080230fb219d434b85ef07a2017c3f788432a424de448f406180be21e42c0882480bf017c44b81a700ca012c045887f1e8a1d743e0891e80bf008c3ec804b00be416403180650116012c33792bd00461db431b906280bf008c3ec804b011621ac82c87ef26521db431b944a8047001405480810096017c0f5817700c2019c14a87df058223ac339802311f1019e02f81eb0152018402580ef01160db403440618eb6022c031806100ce06ac427406780c2017c0f580810eb6012c958886b0cea1a5c16c81e680c3017c0f58177015202043ad804b052a1f7c33980612562225a030c85900b6216a02fc0810096019c02f809910e21d2403080990112017c0548081009619d49bb86970bda217c2d5862929920f5a044c85926ee21ca02fc089013202a43a4808b06da017c14c822a813302043a4804b052a1f7c7a3886681130204025806780ce1d6c3a4808b00c60262033c0890fbd01860bb871d00ce05e4031806104e505e625a80a90316075a033c06700c61e9c88484b501021d24025817912124ddc14a887482ef019c03187a7221212d4054808101160db402581cb04c2075c0d68909052a01a2054c843039607ac00280810e92012c410937705a2)) (q (ReplayFast.packedGroup 6 0x17d40348005155d01a69139246808f011c062806901de07ac2e482e70d2223a417d836e80d3031402385c90cea1a4447486970fb2001406282e71606035c4e880470b9219d43a4875b26ee3f440f580f10f0201a40df8a1917be13ac0b5912e81af03145384047818a29c409582e7018a035c67c8531000a1584023412b818a325206bc0d705ce40ec0f580ef248e19d434b87d90eb603144e888a917be01a453840d786de031633a834715fa1b52042c085066e280a042c66f165a280c1298eab065a197c19f911f0c423d6431e922880c717bc96940578cde17bc31e862f2452365c5578b2d17261fbc157875b171a1b3418d404794322c0c6168b7f17be17bc31e837f06e21b343b7875527d500de206944e8047008c02384110cd219ac08580370642566c0c9404d80ae051201bc0230472566c0238023064200dc0268d4f1aca10443208d6080af0224385404d8486008a01bc02304860c84356803704e20bfa01bc665030a011c01183210cce1944356866908e201341118d25196e13b403183dd0c820fc464e8d2704d200da026c023008e1aac35686a50cd219ac582843d251634fc09a8d38808f0614011823924260c843568271059500ae3798a4a8047008c01582232b36349a015c63f0642341c19082231a4a04f46a74023864204ac01185ed0056341c12280470bce18dc688404782560c8401185ed0056341c1228637008e3442015c0230bda0134042812b00560c840628d4f00ae1b943e2824502fa19940a883590642199c47480d70c46354a0bec3ef0cce19a42e483dd18b217da0a8c65101d21f942b340c58c7a008a042c409009b199c332812b134604ac19080230bda199433382450f5e179c01180070bda04ac19086ad009a562c165850304e23434ac68084809b17b4328850d1a1a185c21b8084808f0a5c4dc4023808e008c2078d648047011c026840f00461aac35686a52b362c148238386809b343c207804782560c843338665018a18342e480471a0e340c0a88d090bae176c6888d052b323cbc3988cff0f0a55e402641519a1a0c8400386670d5a199433483c7088609c41a440478256001c0a88d4307f235041b48047060505463338665018a0c8430685c90bb605441b4958d008e566c0de8d2482a3001c3338665018a18342e485d70bb605441fc8651044a06b4abc861682a30c846a78d671a920e7479787311a321e14abc958d1aba36a46ac40c59a1e07dc6b2405787de0c843358057027e08b469e813d087a3492011c1950256199c3348151081e001c0118d031a860fe46a083911e0a0c0a011c19502560544333840f000e176c2eb84630b9219a4011817d091e0f1c06281dd044b0c8468383f91a9905f600383210cce19a40be8d0707f235341c88f05027a34920bec195000e172435586670cd205f435a83e12b3606f478281dd835a0fe46828f2f19fd06f66918f2f000106b66a38f2f1a2d05f6abc834a809b36a46854023864206540958151081e175c2ed85c91a1a353c6aa8d671a92013405b8279242e3cbc3989043203a34643c295792b1a35746ac838d08ba10940de81ad0046143c6b1817d1a6e138483d4151864219943348d0f1aa235146ab8d65016e00a40fb83ef07ba015c37286d302a223741228741044a179c69f86ff03b905466a280290642354405b83ef00ae1b7c37484850d561ab4352959b160a092c6618150849735141908d512572346a0fbc6ab0d5a1a94003832306d2011c14c419583ee04ac0ca8d0f1a8a0c846a88d651ed60c8c0ee83f10496352a0eec3211a1e35446a28d571ad235ac05b802904f2064422f81dc845b0c8405b80ad1a2907de09583211ed600ac0ca8d5b1a1e35446a280b703ee3ddc2c783ef00ae1b7c37487792572346c2308d5f071a0e8c35586ad0d4a19ac6b284b7087a2c120fbc321032a3544687812b016e3dac0158d3f045a1b9436981f6845b015c09f808483ef0c846a887411aad06563338665081e1832015c02b1a1200d4681412b870a04ac334866b2b36042c694412b86720ca433386690cd604ac11191f71a0104ae1908669026e06541168ddd01ba34cc69882770255065609f813d026e347468f81950542199c332866903ee121464942a181d20d541ee8128825704ac3a186e1220e04dc69a412b816e14c432786550cca0a841b68637062a0c0409b813f1a7604ac697433986521aac35686a50cd2103c6878d6506722c146ee80dd070f04dc69c43398652103c687813d1ac90ca611d800706720ca46874339870e001c1fd8338870f08ec0038d09064635621c2c04906d3199c334840920310d2e328861686730fdc6864329810a0c8e20183f91ab502166ac83fb1ac900ae01580291a8100de01b80848643199c334866b064208f408591f71a3e340409f8d28864308c43328385062a0334327865521ae1fa4180431da3aa324a182c3dd000d0c0eacd8d2085ff199c332818514dd0b2e333866514dd0a66acd8b04844719a4335810a830b19a4333814882a304fc69f40fd98ee2b444d08415176903e69cb93572591001e00280070626088c07e80f917e2054419f8347068a2cfc5d286c9146d054607c8bf1132203e414c8969174a06140a84285868e0abc24c82d30e8e1d341428799097503f600380fd0d7e481c07c8c68853303e45608223800e) (q (ReplayFast.packedGroup 6 0x36a038c0c702fa02a402b80530016026400381b10eee05ac9d68b57076a066431387d900e24d32054c0d31836034c4bf8005155603d4005805300ae15e43838007039607ac46893010a0a0982029c00b000e034c02980a90186306c30288d31439030e061800b0152014c0038057022e3a7c34389fe8187044c0d8800b000e015c029900f013200149d683470185045e3028a60822724b4054c00b000e015c0298113137a001406980570016001c807809901522aac57881b102aa0d1c1868a848153034c02b800b000e044c35f80990af202a460d81c7179e061464141138d7e18140ff912280a73384531800b190e4ad4003400b8226014c67080530226002c0ff8a628017014c089800b24fe321a089c113018e03d402b85790e0e143408b81b126020d3c8338699090653a4a7382790fb21f5c3f082b3056a1c743ce870f207a05140a0807500aa06340b981570e2a1c6438b87030ece024c08d83570aaa48ea08bc0570af21c1c0698c1b01b722f498040c7800a2bbc002839513cd002e0898053000a015c2bc80d30da2002c5558af315ae06c4383850d23321a6404c87d90fc22d2c99a871d0e1e031c0a0818701b6533c0ab400b8226001436880570af2034c08b83a100161c1c28680991fe653a43ec87952a0a09845dd81b101323fcc3f1877306e60cfc2418b570fb21c74063814724362922005c1170742044c00286d10216014c1f780d3183a2a0c65481b1270a022420a9505055e0ad4385879b02821c8c063818702ae1c54381920109a238cc4d6800a822f014c08b8ce100ee298a08bc50d000a1b4402b85790e0e4c040f5837b02d5044e4de81cb03fe24b2029c053137a015c5ed811301a60fbc57d805682272be402b405380ae014c08991c507de2be421a411380ae014c29c83ef000a2be451f8685061a0f9a029c12b00ae034c0a8830d00a62ca440f8c1103365522029c12b01ea001408581510a060c3402b81b100a6552411a823b047e181c71f8e391c92073408982af16dd044e169874d0e4201d40bd4053800a0544281812b01ea06c4069810b1c6626b4186800b035a2d8a005c50301121c2c07a814500a6050481e83ef23b246cc9be8113022e1e6c159872322f2055c38a800b07160f920a8c12b01a6098418681ad16ad04ae186800502a200140958ae3150a046427b80570d7e0fbc3518e970d0617c457841518c0e2bba095c005061a2a1404c80572a92034c0028aab128206c41a3860101870554578406381a6011c5b740578132064c02b80d301862e3c0028aab12fe02746088063183a4dc41308c1b000a108c0958395058a0542031c0d300ae306c5658a2280af026402b80051282030c54c819315de06dc1a2815515e205a44f340578326030c02b896b01320d1403189c102e225640bb81bb18060554078817d137e180414f4177931a26ca0b8c0c30326015c031830d1381018e061819300ae25ac04c834500c6442c4df89b302e2141c1824171868a3d5c5aa863324d5015e04c81b7032a015c5e88a11037a4dc417e8b151776016c5e2405785620d142ca88410e9607ac02b82d902e2298c0bb8c8680af034c0028ce10332015c82c419596b228445658bce832700144f480d30186284c60c89bb16b20262061c0c3032600144f4819501a630640d6d3ad0131030e0ca819301860264069800515560d1c0db9391272e0554571877115e21eec24a8304818702640c981950186034c0d6860703ba160451141dd855e06dc1a38a730e9506b60c9819501a64eb460d4193832606b2061c1950326034c00281dd155630745948c1926e2011c12f812b0185077604c81ad03ba298c2c08ce083bb034c02381bd0b02297a0dec347036e0f6a0d6c9ff0b022dba0cac19301a625640ca89c1008e16044964195937a2b2c4964193832624b440682c1058626f20c9c0d30582064c4538a230586306a0c9c19319ae064c52f88ff05820b0a0c9c193058206b40ca830d14c506b65308023106e0cdc0db80990582034c3648eab04a60cfc1ae835f219e05547a7800f003a57ac66f419b8c0e306a0c9c19314c206640c989bd0fc60b040698c1b1522335a0c9c2c10326065641b82c2832700144f3809914be24b49b882fd1492206c52a41858046480a0bec0f501f6269a069c30901a504d62d380d881a70c4c0698ce101a60c4c531831301a6321c18980d316e227040028af302ee026433d813482ef03c407f83c3195104d6189800501a62bcc5b882af120e307c5e8834d026a091ca95862126420b4a09ac34d184a2bca069c0d3072a04d2095c5f50255054607781eb000a2b2481d8b4881a7001406989e70eee2922069c135000a034c0038bbf02a227fa069c5f501a60b3a0a8c0c313cd04d65b78a61000a2bbc09a85f5000e05440b5c777194d054604c809103aa32fc17e8cd6826b0cec0028aef055e02640bb903b248e07ac07880ef0a7a403465f82fd19ae1b0c7ae929a82572efc00340d7869a0bb2034c0ef03d606643eb8f530fb21e9c3a4806914e2299c641839f0c96127466c4069866e1b2412983d706be0d7400e90ce808f01a40238bfa80d30014023898300d2304c27c8aae818b16e400d8257058e0b740cd935880d3011c4c1867500d209840028aaf055e03fc8e590390a0217bc00383dd185101a629e90c9000e) (ReplayFast.packedGroup 6 0x314202fc9cf01ea017c67d853303362f7482b87490eda49d461580bd14dd066e53783251925017e005805f17ba29bc6498457185605d600a8cfa80bf32dc4e780f50632254c0d781a91856017c361831c82b32f741588ced1926273c5e381b301ea002c1698537085e1d3439087990f7605d424a8147000e42540178202815714243d2401586da143c0d28bdd066e14ec48e825300ae12ac0d6819b053a09a42b281eb03fa01f405587651d462f8406f815916fa0d745e1814709121cec214917b0892333400a8264835b0cfc1a386c916f9066e129891d06e248a43b686470cf619e49ae874905a22df4666819b001207ac16086c907c62ef20d2c3170016273c13e8c2b068a04bc65b814f033a067e07f85d4833b0014580419b80121b242b2807d1785065e29d80bc832b3bdc2d0419398260e54510418da01e09fa011c0232121061e011832682ff008c7cd417d80462db20bcc023130d05de01195ea82e7008c7c7417180461b9a0b5c0231bc9055e0118dd882a3008c358412b80460daa08dc02328f1045e0119406822b008c94240e580464b7a068c023226502f601191ea815f008c8b640ad80463d6a02cc0231f05012e0118662805f0014057802e80771754509402f804601640df87570cb21974a9a8045094e107c10d853d07661674189803b21921ecc2528661092e03c4479828f005e36bc23a841d012a42842ff86a9015a083c2f382312a5209c47af81c5001613740cb80bd13d2153c9998637009502f600580bd055e3f443a3875101a2039433d8a5c81cb1d447e3800b05da0cfc9db832a81a31a0484540bd940250945b340adac1e091413780d0812b182c8374059800a02b401d90c9015e016470588f31c52001400583b30a7a150c34c87d90e921e9c04a4059800a0164056c3b30a7a131c5c881be80b3432401d80af00b10256714828d1f6211d4224841d0a2e3cfc3258ae72a1626da03dcfa91f8a067a02ccb0116fa33b46668a95139d00ee01d81990fc21eec3ec874901d214f41d994e3000a4324407805908ea121c23f84850a260c2403d800b01ca32b404a8005076614f40b280bd01e207ac378859f00fe301a04ac8b712fa38a42c4407b807601642428475101e06643f087bb0612377c533850b0b11016686483b30a7a112421694e3005e01ec02c8ed280f71984a08803f24e10166011853d0766538c30183090d16089c224960f0b6200bc33184a7012a07a402c807b00fe084204ac2e3037d00ee00283b30a2606fc01d8005076614f48648095007e038a04ad55f089d00ee0118005037e107c39690c90a7a0ecca718309061a0b9c1f785c90b621a2c1138bd306ca02542b687b1008a00fc01d81c51b463aec75b8e03015a085a042c2c1038501b633789e90ae24044005853f0be5019e042800500ce0454069853900da0f146f841158dea0972036c08501a6045c2d58067022a046c8b0806c823756bc29c81d914fd0456011811701a6046c0428005022a16ac0f580f12a6a19b4148411b810a07fc06941158a1a001a033c0d3010a07fc08b8115022e019c0694117823a0212089c6b508c64f5206dcf970bc611a48a640d383960212061c537001502a633786950fae3d4c2d595af225212c4257877f05c1024e100800a810b024c0428047165902160548a0301261a4400280c3000e011c4ae8a8916fe021458c85951fe613d40694085808e1a4404280d3825e2d9a042c04716fe13d492887d90f4e0694042841d169a051c192851f0015030e0498007000a011c4ae8a891db22d6a054c0470127001c05480c30126143408d87d901122932049c0070a1a02a4069809301b6002c06180a91fe61f643eb879d0226491407891c51f6e295a089c749004614e46ec89a926a5024e0618a03000e02a406180db00164d14089811b0fc21eec3eb87511ea61f643d38675055e555c5338a710a8a3fec2a294e520162e548b1835306a2556c23d81e701261e2438b909d22ae146424f84208227046c3ec87491afa415c922800b16ea2c649e885450666192c1568f2281b702a400380db268a046c3f087bb022649145ba849512b9044e18780c3022603c406d934502361f648d78207022d046e7f995d8822f02a406d93450e92034c08b87d71fe5045e14a89a90492034a06dc0a90d86379c06d81170fb21d241979352822f001c28686fd263d044e251853501de05fc0ce40db804614d46ec40c796fe2dd417e8b66818702a418780070186031c07781eb0526141c6528b74818f030c054830f000e4d140698ff3018e1f643a4828c81a72dfc24189d0818f0cf4005866f01a6128c06340d3a3ee28ac06d8ff30fb21d243ca852d22aa4dc413a89b701a6002a06dcb75138a400452540d38cde12a4063d0110a7e3af2061c0a9000e008c2fa86c306761ac462781eb0a760bea054c023061e001c54486750a1a4c7c3ec879501520cec06181d505b6251456d89190015030e5448675160627a4808853f0a921514573800b09523af456640a9861e27aa035c56302b601aa04cc0fb223a4b2c86940718be2001a031c509000d015e310862302f1014e3eb87e31ea61dcc9a78d968017015c002800b000e014c038809501de07ac4688063137a2bbc91f819880e3014c06380710eee31ba038c0c702fa014c02b85790e0e01c44de89a70a0a))))) (q (q (q (ReplayFast.packedGroup 6 0x42fa148caed01550a36100814904222bb4069404782d20a0200ac0470029015e023805681fb011c07e4289808e0aea051c04701450a1e0238c328503011c1ac427d808e30fa13ac04713dd09ce023875884db011c1434265808e3cf212fc047148509760238a6e84ab011c64940b9808e02e2125c0471d39032e02380ca8493011c8b2422d808e50fa115c04710c9089e0238ca0844b011c5e44223808e331a10dc04715d1085e0238b968427011c63b4211808e2d42107c04715a1081e0238c7e840b011c5ff4203808e3232100c047134107f602389c883eb011c49841f1808e2aca0eec0471541072e0238a8c837f011c56f41ad808e2d7a0ccc04714a106560238a688307011c514417b808e29da0b9c047109105660238b768293011c64d4125808e2f92079c04719a903be0238cf481d3011c65e40d3808e2ed2063c047142d02be0238b1c8157011c5e040a9808e2c2203dc047140901d6023898480e7011c4b9406d808e275a034c04714b5019e023894880bb011c4d74053875e0d82023c05300da019c0298069023a0174160806d00d2011c02980ef106607d410285ab1e964e940578f3280db034c034c0470152014c034802f035a001c0cc87d90e3a1d240368a27125e03d40d882d7217a05ec03a850d050101b6023806c80d3011c520405d808e014c02e8067035a203c520405d80a6017408e80a903321f8c3b9804714e2289c0df8a1480bb06643ec87490292011e002805d01de07fc034804703320a6c3ec40478152017407781ff008e2d32034c0ab00a614d403d85b70152017407781ff00e6014c348812f008e001403480c680f7002c054805d01de07fc0398253066e014c348812f008e07f475183d7067e16c40c18c8b00f64be466740ab80e60cdc0548691015501ce039805d01de07f40f88053000a14e48d08ded14fe42a406f8eaa80e701cc029806703321f643a4805d01de07fc00280f3159901ce054805d01de014c0338691025e07f40f88337107a3d2c074944f00e6131a074c05300ba03bc0fe81f1066e019c41e8f4b058202ba039c0a900a6017434880ef03fe04bc29c85350a86077464a405d80ba014c0178007035a14340fe80e9000a08ec11c8073292e3e94740407380a606b4017805b0a7a02a4002837480bb014c29e81ad005e016c35a800500a6049429e80e302b2017406881cb035a00bc05481952aee376c039415980a611640d6802f00b642e2092c053035a00bc02d853d00fe1ad202ec053035a080c11395c304020f041d694110d52056407480a9000a017409284c31f4a561c3f48173047e13720b9c22702e60912092c053035a00bc02d95c304020f041d694110406089c02e86a902b2072c05486ef094e0494ac387e9154d0176029820107821aa40ac802f00b9080e029853d005e06b402d86ec8403014c0d6802f00b614f47c2844908b242e20fbc4a30015072e08e805282e30b040254149800a09b407740a9861202a2069c80f00a502a60548053101e019a054c0a900a606b452040a980a60c240d68395000a019c04881d51c520a4a029c053072a0522029c0530eee294c0a480d3117a072c7f987d90e92014c7ea82d10c920ab40548007029216ac17295af141e024c0b8822b148e162c52741cb8292014c0e581eb20a627ea069c50d000e02a60a488171479014e02983ce80db00144f54053872a02a4184819903d200141a089dd00a60d144ed82c100da024e12b94c480db00144f18817000e16ac17295af03321f5c7a987d90f4e07a403681710a7608ac4f2894b012502a61a085ab05ca56bc0f48005102e001c06985f503ea41643ec87e30eb61dcc4f189d91252140403684050a7602a44ee800b02ae319c4ed41e9800a0dbc1ca89f083cf205c56941dda5ae3242079c0ef01e62eca070d377209e03820dfd0630c66314a039c1990fc21eec6ef81bf00b638a42a1858500e506fe6ef800b25d206fa0e1c53b02ad06feaee916300e504d609a914c837b190c00341ad805e019a0bbd069001502be0578176834b14f4a7186f0833f09443c6419d8a7a4e9a035c00f085e1b3c035822100fa109a0cdc529001505d6944800a82c70b9c5878bb682b33a1c07740bd805e2902055c6c502a101ce6108bd519dd017e2748006802b017c0ce81590336005467d800b000a2c044e7805f19da169465b8a6f0122016c0038b7d04e602aa02fc00500be2c0200aca6f000a2c04666801518560c245be82af03363cec03981d5139e46e465b40738016094c67d867919da01cc310861b083a447c2d187bc80e712749c1917b0fde051c3d381630aa500560ce8a6f002a01cc0ba8253139e02f4005836d19f633b4388825527320a245be8147104d005667d80bd00160054649417597ba02f41b68cfb034a29ba05ec19b06da33ec5ee8213017a33340ba8ced04aa2f5a0bac679139e00145808bb10fea1aec29f819f05aa051c0ba419f939e2c045d887f50562125c251864d196e53c43a3903f089505d60cf85d52a8a32da05eccfb06da2f74109819d06da01cc2ea8841028e52f412a407381ea273a02fc9cf00be14e405e800b00e62f745378157185605d46494073801603d482b814f29da1d1c3a681b11f8e1c846158073199a3cec7eb40bd80be273c07a8cfb03362f7482b87470e9209243b68b7d24ea) (ReplayFast.packedGroup 6 0xb5c0f5837b223a024c2dd40bf99ce00640cc81730e9a1e6425e83a111de0dea027c29b0032013c0fa819900f605ec0c1950f068e1d1c3a48f530eda4d3c994404f809e00640bd80bf01e6097412f85ab02ee0a2c061821b043e425c86181a30d12061a05fc19904ba097c0e18817032a0e3c0488964817b05dc145853f1159028610980ff0401013e14d827300330064027801481230aec0ca405b84de10fc30e404f80b64474027914f03fe0282046cd7b1cba0ad4730405b809e4034027805b0b7e452a02dc019009e453c12f804f238a453c00c820303ba016c0dc828c809f108c00c825f03fe02f4027808d0122438caa183b125c2526205ec04f011a438c1d884a101223acc06d94da809f49fc05e804f014102f605e83bf078a03741d88153003202f41df825e817b438c046c09100b6131404685c506c2195c2d785a9234225841f3408da1b2023429e80a0811b024404684c525a9006e00d82c703b60764076957e8123024401780a184be006600c900d0d4e0a7ca0d86010141006600c80bd020602fc8394103817a0014342805b21c60f9c35391f0817f128429e8b992a0e1a1400280bd003202fc27292a3020d02fe22c80bd293218043428459020614f405e856f09422e640028397017d040e02d8685017a1afc74f8c1715c902f600c80910179028691e914b00321a1402d8492803307cc1538019201a0a7c8a586af21ba0f141d885bf0142305200cc2a703e60a3c34284a1020a040c9d5804b057a0b7c00c920c854f07cc147868500b60f9c303829e83e7108c14786850bf216a41f0829f23fa17042e181f3039e1e4202dc30d00b6108c153405b80b6097a02cc05912f10a9e186805b04b90a96a9782a084d301cc07f80aa84af0dec1378269054e36f2125d0e10a36053c02e41ed824a284c97f80aa803f006c00f85b90042095c792861d08da220a0eac2ad27c506960f8822b0531037e06f957e832f029404d80a10f9503ce002831300c2065c184853b0d860544199817f0626075408782a5034a1d1c3a8807b03da03cc140806926fa3f340d681e39b860972079cf5303c603ca0f6c10f0a761b0c0a8833303da44d417d41ed851604520f1c67f0ea206949be8fcd035a00bc15981e305160b6a079c0f31d8e08920f1c49d057d065e125817f86261b0c19d817f015a08020bfc005062601840f6810f0d8605fc7e882d3032e06141848210832f00140308309034905fe00280610676043c36187470e9a40fc390817f032e072c12a81e30b02034a0f1c7390712401a0eac313000a0184189830306020c2429f810f0d8608441008fd10e8e3f1c0ea817f0426072c24d90e103c6146420e8c0501a50c0e189825f06030c4c1848301032e01ea180c53b0d8605fc0028313061214fc08781c300c20a943a3817b1166031a17dc1f529da031a152c1a505a50a6e002806084970c4c12f41ed83da16ac93041ed86260a9412e410f8626043c002824a82bf1544040c081070504560e4819a821f043c07886c30a72133c2d0859b0df25604553410f870255f205fc0bf053d02ce2f68f6b06021a0c74f82fb0812057c23283030bda0c047b586831d3e14c435180b3091a2e14353857505360eb484b84a1053e0454087415f860617b41808f6b0d063a7c29883912aea128414f81ed1eda02cc0729020822b057c08a43038bda0c047b586831d3e0eec1e0848c860300541df8f6b02d2097a17fc1dd03350be615682f885fb13cc2a4834706210bee1dc8f3085db03c4172c1f703ba1322171c00515610b860178254819f163c067893502e9096614580c304b20a640cd801b2add05c6346817085bb152415693b085b707dc0cd42d987de0e92003c407000d0b561fa800680ab015400342d18802001a167c3f9000d0b2e1f98006858b0fec00342c38a06001a15dc479000d0ad62018006856713dc00342ad89de001a150c4fb000d0a7628784b28537143c2b9400b8a56002a14cc52f00150a2e217800a84eb10c4005415d82ba002a115c4330015056e0ad800a843f15a4005421b8ad6002a107c55f0015057e0af800a83e312bc00541df8962002a0eec5350015072e299800a839312a400541bfa7520722054c1df0151036e06d8f28833f56bc1614135a3ba1cea097c4e70dd504261be91708153087c08440a38a7a238a04ed5bd06b501ae05386b280cf56bc60f4061845609d410780150b56307c96e80a9013a018403589e880c3002c0ee850f045609d41078015013a16ac4f48067089a028c0f883450e0a086c09781bf026a442420e914d0c3a18841238061257a072c33b811b050217f44cb4135868a1eb43d587610fe64574a5782470c8e015c35c406b8a7610bc170842b051601aa04ec2750456005460f81dd00ce16ac96e8135013a002c10d8537085e067c17086cf212a256c14c4135853a072c033829b03ba027410d805b026a06fa14ec06705362bb40ee41358b5607742a2822b00ce2bb42e9809d03961eac10d820f0fe6262c08d9241132e04d42eb82808537160400a429989521a24025406b833e01ac010429783ea06dc0c141ad81d206b41a680aa852b042c0e28ddf23ee38ca0dec3fd000d008e011920a834b0ac415780ae818b41bc0de403b807627a2037c337018a01bc03f843f0042069406f8be085271d6c3a4904f1616)) (q (ReplayFast.packedGroup 6 0x535a034c05b008200bc0394065808201a40324073a7760952032c06f0612016c020800904ca080c06980410032081c0a48211055a2da2004c00900c901be020805b00d601cc29e802f234e00bc2d882530c4a08bc04e84ab05524f64037812b033901ce035805b2a4218840208019040609549dd82070292099417c406b80b601040f1825e80bf017c020405b8082016c034c80f05c1019629e801903ee0a2c5d0805c80bf047400a405d8516013a02dc04100320fa402d85b707a6016c2db804100323f0a02dc0410032557a027c1f705fd011e27688f71f6d010612480150b56011c2bc804f00ca01a4033800500b60184035804104da4b0c116824125c6062c0f5874700bd01061248015008e15e4027806900b601ac00280610b564b74033806500e6008408d805d25c601040f5841d01c21d1c7e381ed049615142be80e9063201b202ec5790e660a8459d829100b901ce1d7807680d716ac96e806a80d301940278047002a0a941094065809e011c00a806904260524032854500e60e8493787931ea605a413e40738292151400a85ab0b8a07ac104806100e6034c1178201083a156a039c1af209e04043a3874d1f8e1e643dd818f24dd019603481490426013c0238579002a16ac1248065040e01d42e281eb0416082406d806101a60ac482787470e9a1d443dd807b0b0616242a5854d00fa2dcc08d820100e6028410881b503a646d406b407d8b5608ac8a6861d07c20f7c625407b849200542d585c50416036c06981eb0412018482787471ea6052413286310f46084467383d516e501d61d08069009e005412480750416082406d80fc80eb013c00a911d00ea09d40b490dc80eb0054209914c80cb01a40a48213008e12642a48065074212e409787950c623852032c047009e084c00a85ab0b8a07ac104806101420192039c0a1059a16ac07e8c2507420d342e28229042101a602780470af200542d5824925ba016c034806b81860a2c8a6861d01da01f401081df01d6066c025847317421a2464e4069802a013c002806100ce011c034806b015609a44b2812480d70014030804700d601d43ae875f0f56092c2a28073029e0ffc07440738f2e3ee400a804f000a0184033805d00e649ba03ac04700d201ac9e68015009e016c00280610b564b74033807501b201ec02e82270e72046c0d6407b802a011c034806b000a018424d93f700da062c15b4075808e01a40358015000a01842d5861d048e44540a7805d09364fdc036406b80d20054027800500c2019c02385ab083a1874123806b0ebe1d3488a814f0a2a0174a028073874202e40f5805e80d70054034804f008e1e643dd85830a8a144403b83a1097203a2034c015008e205c15d405fa09e09a416b405b80b61aa4223404f8536011c2bc825f002a205c048838f009e0a040bd87f90f9a01a4029c53f0a8a05da027c04f002a0c2403d82af008e15e412f8817071e0b340cc930d07420a1c9c2404f8332011c00a804f0c7e0014030818304be07d4039926d00d1013e14d81830332011c02980c7009e0a5c139806923f60de2029c183008e0a5c13992f6808f0054124804700a60cec002806100be019c593806b1495017e023805302fe080a029c047002a097c0ca8199117614ec087815700c201cc063806104be06640fa801500d21264a7880d50e9a0a2c3cc954700be12ea023c04702f6011c12f829b04e6066400a807300d2014c0c182850a8e01ea039c1f50b56013c06380d503920962029c047032a0a6c0fa81830502014c02780c7038e05ea029c28104be02c400a85ab00d205ec33e8623193a107414593490aa24c9a023c29b002a0924042804701ce014c035c1fd00af284c08180d50185011e00a80850292034c10080470409014e1248015010a01ac073853b0b56015c0398075019601b40ff805325c644740578525229902be1a285ab25c60dec898829304e21db4397405b8b5626040fc825100b5015e24d80150b564b7404282490206049410b8107095654ac30e8057083a10a407f802116e6260497183a122620cd45de826b015e0a740728f7081ff03fc00a811706ce0412083c249002a040c07f849b0b564b741288107083a036408b81eb06f60e8425e833502261e4a08bc0150b560b5c1858747022702bc7e3811b26920892083c2510492005408185ab25ba4534310807d004205bc082c0ff093600542d584bd066a1e4c3cd80af1ea61d3c08d82d3044a191c9dc407d875e17ac029406b8a7616ac96e828b00d6453430e825101da01f40b081f1004101f629d81df02b6066c110807d0ab1040e2d592dd29e203543a3828b207e18741238251222a051c076c1a50532077c01040e7802a0214074826100ba02ac023c1c7008d036e2d5819f01b608ba06ecf850892025e089848c81070724504407f810a005203cc2530e020b1c1648b31129e11b419b832d234201e404b815d010601fc06c40838106004c441409784a61c041648b31129e11b419b832d026a55fc7b8828b195d01e6129870105920cdc196894f012e01e4abf80db84564f62037c42d00dd021614d82cd00ce021406d80670291036e1248061066e094c03381e52a52095c102862103d61d9410840bf8296039c091409381860a2c224404f80320a6c1398173009e0b0412e825f0b56045c0b88497017e) (q (ReplayFast.packedGroup 6 0x28602c81c4812b016406681be80db016487a4031827e04f4718401d800a27a400a80590d7e0c34036809d012a4284a0d801d068e064c08c84ed1d2655b44e18598803b0054305830d151618ec2768f3703c23bcc2e58f392b9611c400e838b26624efc0938e5d04723a4c0188ee8813f016464c9462812b0054036830d0129027602c8261068e2a0204ac059021601ac1618e5d01ee13541a38c8880db005402c830d0d7e01b4aa4941b0486042c03582c31e2e373472e94510fd204e476a408f85862b6a036c01500d601b4161830d02163c5c72e89671d2601ee07b827b09a901b600a80590122182c35f90a100d60c3408581c1039601b407b84d5127e0464276815e80db005402c830d1cc2393472e81e11fd241d42768e3d1cc6172c13f406b80aa24f2034c0591851018e16180631495019e9ec824f0e010176052809b014e1194035405780323d240344041800a00264f489cb001201546778025922a29ac647806700ad002602c89cb0012309a00bc0030032513c655400980b2005400480192aba010407a8017199201743a6870f02820464012405d802a471c012c30d16f1005e00c8041057603d42c480172a6e149c3db87b904f2062438e87490e1a4c2c8e382d7217a415c0a2802506ae1cdc3b140418566018c66440098032002402081b115d6017403682b300f602844d2809c80f7005402c81c50d7e14e44f883b702a101b600a802f051e2b3202ec00915a600246e18b028083016455a8009811e006408e8ae700b2023c08e8aaf00ba00540478009023a01ec35f830d0a7a01b404a858d03620104a228963015a0edc4ec406d802a1afc8bd814f153a06144f5405d8012023c0d8806d0a7e154402e406d802a06043118af9061a2a2a004c08f00f627a40518549055a02ac16e87b70f6a1e9c7a993830c42002404f914d00da2bfa055c059055a152415d806d05f2160c55886210f6e44143d3809e8147005400c8ae7077e21ea04fc41d1e7e0a2a004c62113d2152488288910011023e047807b013e028602c801915f5027e047807b003205b424689e9158e152415691671e690276246816d1da9023e1068acc80f70054186801500b201ec002828f155d01ee03d8005002a0a3c544407b802a00641a3807b000a27a435f900f011e14fcac181a9012a15440aa827e812b005402c80030d7e474c067859a80f74e6429f854502ea0b940a380f101f1015603d807500aa025402c8a4b04c206dc9c8809d055a445c04f8b4516b6075c4fd409d94960164130939116b600543658b44812b01d45b08055149601ec54a81fa80ab016400a807500f61afc02a8b61000a2b8404e860b1d3e195c04a809f14a62a1c0c28c94813b00145708b6100b21344130946112f5025615787e7238d015602c8015000a01d41308055201e02545408a7915b9025600a805900aa182c74f865704c24eb404a807505ea2d6a04ac01500ea16d45a24091802a403c305809b091635d202ac059000a01ec33c826100ea02445408347023206c4159808123be05542aa85570ede1dac38687551ea6050c17782eb2652015415c82830355024600a805900ea01ec2688261275a03d4048860115f50246002810b09a202145ae862300e21732042c0150d7e1dea03fc6bd0c62161a03dc01500f601fc1868b5a80ff005403d830d159627ea03dc05904c201ec65c93ad13a501ee02c826100f6001456a93ad194501ee02c801504c206c403d8347275a055442885f92a92292c1ee806300fb0aec00b407b802a2b2c5294075861a0052039d0d31481013616a804c80a7014c246406f8c160052036c2bb0f9901ae814804e80c34f5c246405f80be0b441658dc880bf373c1628f2680b30c4c00a404d81f60132009c0032aa65034264401189e613b45254003802a1a9c29e853900061a8c32c8059002600445204013802a1a9c00186a30cb2016429e80190026017c1478a408027005435380030d46196429e865705ea01645204003802a182c00a86070005003e3008014800727cc0018013094a006401e40038a7a13040e89567215a003c0014059801e004c00a84c50a72006418981c500c2182c303824300b22a9a030c0150a720c34262853d0032018437c8015062607141558129154d018600a86a70d46195c341804900be065c9df4049a20208e45974013802a006426395070d4e00144bc8013007a1a8c34180c522022cba01ec0150c1618041f44013802a08e411d86a30d060312008c015051e1232007c0150032004c5cc86a7001e42841dd84cb00720252007c01517321a9c0098019001e132c01c90b907d2180402f400f973214e4008800d001e028c2468b990092010c179803d0d4e006411f805f802a1a8c34181bc80b3005429e83cb2ace049c002868705ee016202dca1313d226d45ac8cc8808307dc14c91f9170a541a00ac005002a01ac0b4805b0082017c030828100de01b48c887f5040a2ec4100406f80d6017c02d807f01a501b602f804100b60d141024041802a01ac020928f029101a67c2804e80cb19e435d853f0aa205d202dc0f300820064184806f00ca016c144822280b701d4034806500b603bc15d81d5029e01b202dc07500d20194184805b00e605641a6870503f901d6034804100320194037805b14260894092807385760ab417c93cd0c42) (ReplayFast.packedGroup 6 0x15e401980cb0032015c626801f0afd00ce00d80570486005400c8127055a15042bc8c4d1db600cc73281391ba500ce00a8019024e0ab4aa982431d2a04cc6e9401b81ca000c00a857901960064263866103ee090c626801b024e0ab42a08dd31e560b540be8f34803705f42bf4015803604a429c8033002a0082019c01b025214e400680390075006e019801b0077054c00b401b8076006c29c80148077008400dc01900360354002805a8067006400d802f006600ec0108c7a8077000c00680398032046c2638659094a00f40764033819601bc001800d003203b432c84c9098e554c08d80b3082e00ca00dc01b0072103c001800d01da196420484c68073006c00f800d006303b406b8016803f00640728003003e131c330817c803f0064aba401582da003400c95751bfa005200dc01b003e054c29c800d02c2165a00fc01b02a63e640af401b80420c1c01080cb059a007c0188039003615440328f1d1d9a1fbc3a4813b02c900e60018021001a00640a3803901e252dc26784c901fe52fc20580a507c900c6010817505ca051c078803880430034a7d401f8032313429f82cd003619e435d87ef0e920bb40b2401b8082203c677400d81ce00c4407802f191601d400d80cb007600c4006811b0032004c074801f004e008411e80d503763afc7674021804e13cc11e8fdc803f01d4018802f024a006e00d823d047200c4017880f1545006e018800d07520eec03a80050d4e038400d812b02be007c26481cf27b216c4025401f806200341d483bb005e1aa433084a703ee52cc00f8020803700c400683a90776001435486a701d24f749ef933905ca132453f801b0f9e019c054812f048900ee0188409001b00c4017880f0d521a9c07480e7099e00ec0068bcd007e01141558cf320f228ca01dc6a7000a038a01cc57f007500c601892130466006400286a701d2005c35a814505d200e483980e28063005c0a280970136006403a8013030e1a9c07480e701c2006455384dd20e6131c0b181f70062017a04dc0190d4e039c8d380dd013641b206ec6a701ce037204bc0190d4e039c04b414581d200644079243299205120c8c1bb06ee450a0c7c20f02ed063615787ef0fe21fd43a487550ee60b4ca819126831701d40379180831313fc015411b875200640a983ed1ed6437c08d8f9882a7003c0c4414f829e16b40a9418981ae03b40c3c0e7014105360c28a02817f068405f80ca81fb0cdc07e409b813602940a6418381121db40bfc7b702f74fe431f914282472d7407d8a8a8227042c05080cb022647dc0918e2e82e72dd498b8cc482e30c7c26a834700b203dc069416b82560faa018c16b0061045615087cd0a7e1514422811482df14fc2a881cb02db039c2cd4159808203241a38b7480db0414036409f813e31c4062412582b204945a9416b8a821544020416781ae03b20b1c003098e11bc33084db02d50586237815f800600641f690a50735016602c8c8882bb016417140bf80b202fa0adc0590529056602c816282af01642b0401589e200520a9d259002905467e48014829f1da400a414b8b6a0052054c0590151052602c86e2828b2f6400a414380b22c5a0a0c0590f7d04fe02c85b2826f01645fd413580b2289a097c0591f5904ae02c8fe8825301640b3412780b21f72092c059161d048e02c8dde823f016449a411da836005208dd5590029045e02c8de08227016450c410f9d3e0052083d5490029041602c94508207510c00a4101a01e005207fd3c5002903f602c88e481f345d400a40f58f860052079d0a1002903be02c885481db1a8c00a40e98d420052073c6bf0029039634f801481c31a7400a40db8d0e005206cc6850029035e341801481ab01640c940d380b20982067c05917f1033602c8936819701641b140c980b23082063c0591561031602c8ab4817301644fa40b780b229ea05ac059165902be02c89dc812b0164512408d80b22cca028c0591859010e02c8c26806b0054aa4818c8063333c2a28cc4805300c472380c5002a016401a80190062391c1868e5d046a08ec30586010c0e090c71e8e371af6014413b8029016e0b3c0578e5708a611bc7f4902b1cbe393402181910faa000201ac015006a02347308e5d0c16180400b8c42811b005401a85ed011a08e404a840d14da4b1c72e8011185d00d600a808d012a403c11c8e372abe00dc72c8e57071a00d405a87310ef20b6205ac015011a025480782331c7a08e471b81cd04863984186924d1cc6572c23895cd1c42032483a8e4c812b08cc71e82391c6e07340188e470486398490980010c6e398c04a95990b92462204ac02d03dd023600a8d7b061a02e2018c01500b208fc11e80310d7e552404690a105e100c611f8e610a6208c471e82371c6e073411e80b50dba40949268e6308e200c471080c91c9a463c08f40319cc214c46bd80950062397205ac0c7047e3984298823d1af602d471880951c4204dc72e40c7846e38dc11e8d7b005208fc1a1808c818b18f473040b99cba02e409b8e20817339744e18030816301644f640af9cba0b3c86e8e5680ab01544d540ad80aa2552053c015061a028e02c801d0af2071402c800500d6028c00e80ad126e24cc1a380a6815b06cc07b8e30814f001400e806b09fe15e44a1893881470014085409d92ca2a0404e867b2829)))) (q (q (ReplayFast.packedGroup 6 0x4e0018001063e00a40188119003e041c017801302de0202018c003003e041c000959f15a900be00182c305662b52009c01f020e00a417389c302a6004c5838aeb00e204640b58e8e8027000c014801f020e054c000894702a606a4009944502b9004e17389c30352004c0aa80d480270464009401f8142000c03189e90052000400f802f03763b72017c00300c627a417380d3018a00b415d867b01aa028c029922a803f000c03189e900520b9c0008531005e06ec06980c5005a0aec038867b01aa028c0a48141282a123400f8814805f0004001806313d201ac07b82bb12720162016cfef025a445a014c003000201d426a400d8c6e18d40c84001801a001403a802f0196027c000800313d2042c0508e2f003306ec0d980cc8003000c03a8005001a00bc04f80cb00320e54083810b1ca62b34000823303c2052c06b8aad02f1000600c8005001a0e54566802d00520914000824d022e09ac0819212805b08e40838151029614ec13386b48003000c03a8005001a00bc04f80190216032c71d80291c8a38d412281cd006200b40008263242604047c5810e805b00b4043403182a2012407c4029800601d4002800d005e027c0658019047a0a8c11882370062039c0858e351af2394c71d91930e521cac81286df249a50cc72a802902ce26e2018c005003201d401783950006044a017c0030032001403a833704a600bc11e82a3046e04fc3c5865f05923d84086815300f202fc553402f8032094c19b80750aca00bc0a88caf020a01e2017c01924f608e40028075005e15941298337234201d403c8105025632bc0ab9074805f000c19b8b31017e01b40858aa6804b000c0698b5b05fa327a00cc019000a00344f54021800a01d405b811901a900660028075001a0064010802f020e27a40188003037627644f1818109fe0092018c00d015d00be00680af001a01d44ec800d13ca008400c800d05fa27a4087865727e62782010c019001a079a00cc00d13e2003400c8021020e00bc0018475223a053c11c81bc805f000c00680190042041c2bc801d0006434c2d5814f034e44b2010c00313d2018c15d91430f6e1e544f18903097d00660018075001a034c07780c5058600644f482bb014e027424680c3102a02ac06a801f022a031a00fc1df0186020c98680eb086e0a6200cc003001a03140698075016e041c06a8119008e072c01b8013029e031a009c5c90c4601c48c48e9a801b01d40098019001a041c06a80b9000600c406940198006004c069800d003e13fc03a80990169004e0068021003200bc009807516ca13b48d98a1302e616045004013802600bc010800d00ea00ca01bc0e71fe900ce4fe84e303d64474501401381ce0084009800d006600dc0c28075168d00de03a8b1304b6255a019c02f001a01d4018c0e7236600c429d844701a22c62018c395169900be0068075004f000c05640258aee14fc00a4021820e006400fc00d00ea2dd41ca8a00803300340018075003213fc0564019800601d400c876d011202b200cc00300ea02b400bc08902fd004e001800d002e041c009807516c22de427f8182802f000c006801700ea2d8200bc013001a005c00c807516a6039c8d98a07030a2c7a00cc00d0031005e00b801980ea2daa00bc4ed01121edc3b682cd02f600246778817191d004e00680750119003600182af001a034c00980d502321a0424c84ed0115004e001800d055e004c0698107008613fc9c283a121a60142009c003001a034c0098747285100560e4811d0d4e006a009c0030cf60034069879d002a004c08380d50232499a009c003002a3d4c33d800d01a60abc044812126fa4e143db80d50742005c03b813701860a2c0bb80930a7e087c23a80610b06004a00bc073017a04d200ac003001a034c27682c309fe035408380138192033c95a8094801b3f443a387490ea21db40068015001a005c27684ff002633bc01289ca8027039c0838012802f00340018fd10e8e1d443a4876d002a006400b94608033000c7e887470ea21d243b68015020e018c00bc0031972205c63c4015a24e0d1c060400d9fa21d243b687471ea63b0c001800d002a3f443a4876d0e9a1eec651810702f6292a00ac0031fa21d1c3a88119224e2a6c4d8400d9fa21d343cc87490eda1eec3a38f53254e005c00680e70029005e7e887471ea61d343dd87490eda1e648de82af270a4e3424b83a10ea20b9c06c810701da1a9c00b8019003614fc9ad88b119dd006e06c85dd0015006606c9127256e044463e4017802e3b0c0204017837601348a140159d86004e6408ccf088e2972006c17b1d863322001c00d002a059c00f80030032008400d95751241000e00980030036131c00c80368027005c013801b002a006400184c9005e004c9df402f8036000c2648027005e004e05280df002a003407680db0256029432d801b0006131c00980fd066202c4595818a805f009c00d8003098e2e04006801501da195c0178f2d0921009e00c80272abe013a013c0150032057c02e81bd002a006410c401f82a6006c00c8003098e046ca27401b802a003407f401580de003c00b401380ea005400985790141004e00d8013001a03cc0b04013803600540658019002600c42bf801f004d00c600d802f0249007e001800d0832105ca2a80ec80370034018801b002a) (ReplayFast.packedGroup 4 0x634994912701761d543c1876f06e218dc31c80068027000c000800b01f6034c00680110026041c0aa83730ede1d54042800301f6034c0918e2504fd004e001802b00c601f2008c003001a002c00080fb01a600440158fe503761dac3b881551ea61eec828807f0a7e151400a802504fe05a4523401180060034005800101f6034c0808027031a251c994400d800605c4000400b8006002c000807502e1002e000802905ce004c00c81a9003e270c006810f0cda008409e8131005a004400e800b047a04246c4401d8c422752005c003005a04c42bc800b0aba0072008c00301a613b406a400b805a043c32c82e70122270c0a981a90b26163c005802f00220352005c11f001500be00184ed0aa22b743118e98805b000c57084ed15d5008600f8013001a024400c902d0026003400c802905ce007c4e181a91d1604640108aeb0023055401a400d803200a4173801f02a600044f4801100da050c0168f1f001a3c8200fc019030e03d200cc0030002007c0838019031201aa00cc013003e041c4f480290002000c173831f003219ec77d853f0a8a005200fc0030052000400f89e9002200b418f806b05fa567a008c0030312004456a402d8006034c062802d01a9007e009802905ce00040808003063e01ac03d894701ee24fc0b784ed2891)) (q (ReplayFast.packedGroup 3 0xc06980fb00ea1d1c3a68f530f324904953938d237a14fc06a84970035004e008806f0013001c0288003000e32e403a800d00122dfc07d881f024232540c78cce8013000c0068007197202243b687b702f60022008c06f001a0b0c00180071972000c069800700ea2d6c1a3818d24ad0036001800d0016001c047400d801a07a403a809f000208d40658eeb04763b940e6823f1dfe09dc1218dbf001e039400591930e52409410a862300463c82006c00d0006001c0ad400d8002001c07489eb030a2b32005c06f0001001e3ba8001800a01d40018001063e000c006800b000203ec0698011002604b409c813b004e) (q (ReplayFast.packedGroup 2 0x273403a8b7b05864eb40044013802201a400780008023000400a80110006001c6394011800e005400986230022003409b800700ea022410e8b4c802b000c0038055001a004c3118011000e03a400a806f00ea02243b687ef002e519c8c89329163205340ac40158006001c03a80d3016a03eca1481210186) (ReplayFast.packedGroup 0 0xb000a001c000800f000601540098011001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33054 : (runProg 6 (evenMask 217) (s33054,get4 s33054 0) p33054).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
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
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h56 h64 h78 h84 h92 h99 h108 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u76 := (R u12 Z546 12)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s33054 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4079 u38 38) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z904 84),(R Z5215 u22 22),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1837,(R (R Z5607 u38 38) u127 127),Z1837,Z1837⟩,⟨(R u84 Z2701 84),(R Z6942 u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R Z294 u78 78),Z4371,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u7 Z1146 7),Z5317,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2058,(R (R Z5724 u38 38) u127 127),Z2058,Z2058⟩,⟨(R u57 Z3034 57),(R Z7211 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z460,(R Z4627 u50 50),Z460,Z460⟩,⟨Z1393,(R Z5406 u50 50),Z1393,Z1393⟩,⟨Z2256,Z5958,Z2256,Z2256⟩,⟨Z3424,Z7703,Z3424,Z3424⟩⟩,⟨⟨(R u7 Z710 7),(R Z4984 u78 78),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u92 Z1644 92),Z5501,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2472,Z6748,Z2472,Z2472⟩,Z3656⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4191 u22 22),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 Z947 84),(R Z5238 u22 22),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1894 u38 38) u53 53),(R Z5632 u50 50),(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,⟨Z2825,Z7048,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z326 71),Z4432,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5338,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R u121 Z2112 121),Z5759,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u92 Z3115 92),Z7301,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z538,Z4703,Z538,Z538⟩,⟨(R (R Z1472 u30 30) u61 61),Z5431,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2325,Z6114,Z2325,Z2325⟩,⟨Z3456,(R Z7793 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5010 u38 38) u78 78),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1712,Z5525,Z1712,Z1712⟩,⟨(R Z2506 u108 108),(R Z6789 u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4228 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1015 84),(R (R (R Z5262 u22 22) u38 38) u50 50),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1961,Z5664,Z1961,Z1961⟩,⟨(R u56 Z2897 56),Z7112,(R u56 Z2897 56),(R u56 Z2897 56)⟩⟩,⟨⟨(R u71 Z362 71),Z4508,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1274 121),Z5358,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2167,Z5794,Z2167,Z2167⟩,⟨(R u126 Z3303 126),Z7439,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z4944 u78 78),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1554,Z5452,Z1554,Z1554⟩,⟨Z2402,Z6370,Z2402,Z2402⟩,Z3546⟩,⟨⟨(R (R Z805 u76 76) u78 78),(R Z5034 u78 78),(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨Z1756,Z5549,Z1756,Z1756⟩,⟨(R Z2607 u118 118),Z6854,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3784⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4295,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R (R Z5286 u22 22) u50 50),Z1108,Z1108⟩,⟨(R u71 Z2007 71),(R Z5693 u50 50),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2963 121),Z7165,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4567 u50 50),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u92 Z1326 92),(R Z5381 u127 127),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u99 Z2233 99),(R Z5826 u50 50),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3353,Z7488,Z3353,Z3353⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4965 u78 78) u127 127),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1600,(R Z5472 u127 127),Z1600,Z1600⟩,⟨Z2429,(R Z6674 u108 108),Z2429,Z2429⟩,Z3596⟩,⟨⟨(R u65 Z851 65),(R (R Z5197 u22 22) u38 38),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1805 99),Z5579,(R u99 Z1805 99),(R u99 Z1805 99)⟩,⟨(R u99 Z2655 99),Z6889,(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4089 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z908,(R Z5222 u22 22),Z908,Z908⟩,⟨(R u99 Z1845 99),(R Z5611 u50 50),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u84 Z2708 84),(R Z6967 u108 108),(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R Z298 u78 78),Z4387,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u71 Z1161 71),(R Z5321 u50 50),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2071,(R (R Z5731 u38 38) u127 127),Z2071,Z2071⟩,⟨(R u121 Z3058 121),Z7246,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4647 u127 127),(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5417 u127 127),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u12 Z2260 12),Z5998,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3430,(R Z7723 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4991 u38 38) u78 78),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1656,(R Z5510 u38 38),Z1656,Z1656⟩,⟨(R (R Z2480 u46 46) u64 64),Z6755,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4199 u22 22),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z958,(R Z5245 u22 22),Z958,Z958⟩,⟨(R u117 Z1900 117),(R Z5638 u50 50),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2863 117),Z7059,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4441,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨Z1222,Z5342,Z1222,Z1222⟩,⟨(R u121 Z2121 121),Z5766,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3203 126),(R Z7366 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R (R Z4921 u22 22) u78 78),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,⟨(R Z1495 u125 125),Z5435,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R Z2342 u125 125),(R Z6154 u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3488,Z7810,Z3488,Z3488⟩⟩,⟨⟨Z758,(R Z5014 u78 78),Z758,Z758⟩,⟨Z1740,(R Z5531 u127 127),Z1740,Z1740⟩,⟨(R u121 Z2535 121),Z6798,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4248 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1044 u22 22),(R Z5269 u22 22),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1971 u118 118),(R Z5671 u127 127),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z2946 57),(R Z7124 u108 108),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4519 u38 38),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),(R Z5365 u38 38),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2185 u108 108),(R Z5801 u127 127),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3318,Z7456,Z3318,Z3318⟩⟩,⟨⟨Z602,(R Z4950 u78 78),Z602,Z602⟩,⟨Z1562,(R Z5456 u38 38),Z1562,Z1562⟩,⟨Z2407,(R Z6434 u108 108),Z2407,Z2407⟩,Z3564⟩,⟨⟨(R Z809 u76 76),(R Z5040 u78 78),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1760,Z5557,Z1760,Z1760⟩,⟨Z2613,Z6860,Z2613,Z2613⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4312 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1124 u118 118),(R Z5296 u22 22),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5701 u127 127),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7169 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4584,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1358,Z5388,Z1358,Z1358⟩,⟨Z2244,(R Z5837 u127 127),Z2244,Z2244⟩,⟨Z3373,(R Z7557 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z651,(R Z4969 u78 78),Z651,Z651⟩,⟨(R Z1604 u127 127),Z5479,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2438,Z6702,Z2438,Z2438⟩,Z3613⟩,⟨⟨Z859,(R Z5201 u22 22),Z859,Z859⟩,⟨(R u99 (R Z1815 u67 67) 99),Z5588,(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,⟨(R u99 Z2659 99),Z6895,(R u99 Z2659 99),(R u99 Z2659 99)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4095 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,(R Z5227 u22 22),Z935,Z935⟩,⟨(R u99 Z1851 99),Z5617,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u117 Z2758 117),(R Z7005 u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z316 7),Z4413,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1169 71),Z5327,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2080 u120 120),(R (R Z5738 u38 38) u50 50),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3071,(R Z7268 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z493,Z4668,Z493,Z493⟩,⟨(R u92 (R u84 Z1435 84) 92),Z5421,(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2306,Z6026,Z2306,Z2306⟩,⟨Z3439,Z7732,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z725 7),(R Z4997 u78 78),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u99 (R u65 Z1689 65) 99),Z5514,(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2490,Z6763,Z2490,Z2490⟩,Z3696⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4211 u22 22) u38 38),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z5249 u22 22),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u117 Z1911 117),(R Z5646 u127 127),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u56 (R u54 Z2881 54) 56),Z7077,(R u56 (R u54 Z2881 54) 56),(R u56 (R u54 Z2881 54) 56)⟩⟩,⟨⟨(R u7 Z337 7),Z4451,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),Z5347,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),Z5772,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7392 u108 108),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z4935 u22 22) u78 78),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R Z1499 u125 125),Z5441,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2347 u125 125),Z6182,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3500,(R Z7837 u108 108),Z3500,Z3500⟩⟩,⟨⟨(R u12 Z770 12),(R (R Z5020 u78 78) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1746,(R Z5535 u38 38),Z1746,Z1746⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6814 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4260,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1056 117),(R Z5275 u22 22),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1976 u118 118),(R Z5679 u127 127),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2951 121),Z7142,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4532 u38 38) u50 50),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5371 u38 38),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2189,Z5809,Z2189,Z2189⟩,⟨Z3325,(R Z7464 u108 108),Z3325,Z3325⟩⟩,⟨⟨Z615,(R Z4954 u78 78),Z615,Z615⟩,⟨Z1571,(R Z5462 u38 38),Z1571,Z1571⟩,⟨Z2413,Z6526,Z2413,Z2413⟩,Z3572⟩,⟨⟨(R u1 Z821 1),(R (R (R Z5046 u50 50) u78 78) u127 127),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1764,Z5564,Z1764,Z1764⟩,⟨Z2640,Z6876,Z2640,Z2640⟩,Z3837⟩⟩,⟨⟨⟨Z247,(R Z4327 u38 38),Z247,Z247⟩,⟨(R Z1128 u118 118),(R (R (R Z5302 u22 22) u50 50) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5710 u38 38),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z3020 57),(R Z7184 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,(R Z4599 u50 50),Z440,Z440⟩,⟨(R Z1365 u28 28),Z5392,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2248,Z5845,Z2248,Z2248⟩,⟨Z3380,(R Z7608 u108 108),Z3380,Z3380⟩⟩,⟨⟨Z663,(R Z4974 u78 78),Z663,Z663⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5486,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2450 u127 127),(R Z6727 u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3618⟩,⟨⟨(R u84 Z891 84),(R (R Z5207 u22 22) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1829,Z5593,Z1829,Z1829⟩,⟨(R u56 Z2672 56),Z6899,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4115 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z942 u20 20),(R (R Z5234 u22 22) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1863,Z5625,Z1863,Z1863⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7027 u108 108),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4420 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1175 71),Z5332,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2086 57),(R (R Z5746 u38 38) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7291,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z503 12),(R Z4676 u50 50),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1461,(R Z5425 u50 50),Z1461,Z1461⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6086 u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3447,Z7788,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5004 u38 38) u78 78),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5520 u127 127),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2502 u108 108),Z6780,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4219 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z5256 u22 22),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z1952,(R Z5658 u38 38),Z1952,Z1952⟩,⟨(R u56 Z2888 56),(R Z7091 u108 108),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4467 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1250 57),Z5353,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2157 u46 46) u58 58),(R (R Z5778 u50 50) u127 127),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7419 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z557 12),(R Z4940 u78 78),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u126 Z1539 126),Z5446,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u126 Z2386 126),Z6226,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3517,(R Z7845 u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u12 Z775 12),(R Z5027 u78 78),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1752,Z5542,Z1752,Z1752⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6835 u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3760⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4275,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1070,(R Z5280 u22 22),Z1070,Z1070⟩,⟨(R u7 Z1987 7),(R Z5686 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2956 121),Z7158,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4548 u38 38),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u92 Z1315 92),Z5375,(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R Z2213 u35 35),Z5818,(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨Z3339,Z7482,Z3339,Z3339⟩⟩,⟨⟨Z637,(R Z4958 u78 78),Z637,Z637⟩,⟨Z1581,Z5466,Z1581,Z1581⟩,⟨Z2424,(R Z6614 u108 108),Z2424,Z2424⟩,Z3589⟩,⟨⟨(R u65 Z843 65),(R Z5193 u22 22),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u99 Z1796 99),(R Z5571 u127 127),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u99 Z2647 99),Z6885,(R u99 Z2647 99),(R u99 Z2647 99)⟩,Z3859⟩⟩,⟨⟨⟨Z285,(R Z4347 u50 50),Z285,Z285⟩,⟨(R u7 Z1137 7),Z5313,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u56 Z2047 56),(R (R Z5716 u38 38) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z3030 57),Z7197,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u12 Z454 12),(R Z4619 u127 127),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u92 Z1372 92),Z5398,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u12 Z2252 12),(R (R Z5856 u50 50) u127 127),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3386,(R Z7663 u108 108),Z3386,Z3386⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4980 u38 38) u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5493 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2454,Z6739,Z2454,Z2454⟩,Z3633⟩,⟨⟨Z897,(R (R Z5211 u22 22) u38 38),Z897,Z897⟩,⟨Z1833,(R Z5601 u38 38),Z1833,Z1833⟩,⟨Z2694,Z6923,Z2694,Z2694⟩,(R (R Z4056 u22 22) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4081 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z905 84),(R (R Z5216 u22 22) u50 50),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1838,Z5608,Z1838,Z1838⟩,⟨(R u84 Z2702 84),Z6943,(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R Z295 u78 78),Z4372,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u7 Z1148 7),Z5318,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2061,(R (R Z5726 u38 38) u50 50),Z2061,Z2061⟩,⟨(R u121 Z3046 121),(R Z7223 u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z476,Z4631,Z476,Z476⟩,⟨(R u92 Z1421 92),(R (R Z5407 u50 50) u127 127),(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u12 Z2257 12),Z5974,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3425,Z7707,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4985 u50 50) u78 78),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1646,(R Z5502 u127 127),Z1646,Z1646⟩,⟨(R (R Z2475 u46 46) u64 64),Z6749,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3660⟩⟩,⟨⟨⟨Z35,(R Z4192 u22 22),Z35,Z35⟩,⟨(R u84 Z948 84),(R Z5239 u22 22),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1895 u38 38) u53 53),Z5633,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,⟨(R u56 Z2830 56),(R Z7049 u108 108),(R u56 Z2830 56),(R u56 Z2830 56)⟩⟩,⟨⟨(R u71 Z330 71),Z4435,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1209 84),(R Z5339 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2115 121),(R Z5760 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R Z3118 u108 108),(R Z7303 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z4704,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R Z1473 u61 61),(R Z5432 u38 38),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2334,Z6118,Z2334,Z2334⟩,⟨Z3458,(R Z7804 u108 108),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5011 u38 38) u78 78) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1734 u38 38),(R Z5526 u50 50),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2507,Z6790,Z2507,Z2507⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4231 u22 22) u50 50),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R (R Z5266 u22 22) u38 38),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨Z1963,Z5665,Z1963,Z1963⟩,⟨(R u57 Z2939 57),(R Z7114 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4511 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),Z5361,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2171,(R Z5795 u127 127),Z2171,Z2171⟩,⟨(R u126 Z3306 126),(R Z7440 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z4945 u78 78),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1556,(R Z5453 u127 127),Z1556,Z1556⟩,⟨Z2403,(R Z6386 u108 108),Z2403,Z2403⟩,Z3547⟩,⟨⟨(R (R Z806 u76 76) u78 78),(R (R Z5035 u78 78) u127 127),(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1757,(R Z5550 u127 127),Z1757,Z1757⟩,⟨(R Z2608 u118 118),Z6855,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3789⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4307,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1110,(R Z5290 u22 22),Z1110,Z1110⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5696 u50 50),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7166,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4568 u50 50),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u92 Z1328 92),Z5382,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u99 Z2235 99),(R (R Z5827 u50 50) u127 127),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3355,Z7506,Z3355,Z3355⟩⟩,⟨⟨(R Z647 u78 78),(R Z4966 u78 78),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1601 u127 127),Z5473,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2431,(R Z6690 u108 108),Z2431,Z2431⟩,Z3609⟩,⟨⟨(R u65 Z853 65),(R Z5198 u22 22),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1808 99),(R Z5580 u127 127),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u99 Z2656 99),Z6890,(R u99 Z2656 99),(R u99 Z2656 99)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4091 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z909,(R Z5223 u22 22),Z909,Z909⟩,⟨(R u99 Z1847 99),Z5612,(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u84 Z2712 84),(R Z6978 u108 108),(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u7 Z308 7),Z4391,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1163 71),Z5322,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2074,(R (R Z5732 u38 38) u50 50),Z2074,Z2074⟩,⟨(R u121 Z3059 121),(R Z7261 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z489 u76 76) u78 78),(R Z4651 u50 50),(R (R Z489 u76 76) u78 78),(R (R Z489 u76 76) u78 78)⟩,⟨(R u92 Z1427 92),Z5418,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u12 Z2261 12),Z6006,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3433,(R Z7727 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z720 7),(R Z4992 u78 78),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1659,Z5511,Z1659,Z1659⟩,⟨Z2482,Z6759,Z2482,Z2482⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4203 u22 22),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z969 u67 67),(R (R Z5246 u22 22) u127 127),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1902,(R Z5641 u50 50),Z1902,Z1902⟩,⟨(R u117 Z2864 117),(R Z7064 u108 108),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z334,Z4443,Z334,Z334⟩,⟨(R Z1232 u120 120),Z5344,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2123 121),(R Z5767 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3205 126),(R Z7373 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4927 u22 22) u78 78),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R Z1496 u125 125),Z5436,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R Z2344 u125 125),Z6162,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3489,(R Z7812 u108 108),Z3489,Z3489⟩⟩,⟨⟨(R u12 Z759 12),(R (R Z5015 u50 50) u78 78),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1741,(R Z5532 u38 38),Z1741,Z1741⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6802 u108 108),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3739⟩⟩,⟨⟨⟨Z87,(R (R Z4251 u22 22) u127 127),Z87,Z87⟩,⟨(R (R Z1046 u22 22) u53 53),(R Z5270 u22 22),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R Z1973 u118 118),Z5673,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z2947 57),Z7127,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4523 u38 38),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1282,(R Z5366 u38 38),Z1282,Z1282⟩,⟨(R Z2186 u108 108),(R Z5802 u50 50),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3319,(R Z7457 u108 108),Z3319,Z3319⟩⟩,⟨⟨Z603,(R (R Z4951 u78 78) u127 127),Z603,Z603⟩,⟨Z1564,(R Z5457 u38 38),Z1564,Z1564⟩,⟨Z2409,Z6486,Z2409,Z2409⟩,Z3566⟩,⟨⟨(R (R Z810 u76 76) u78 78),(R (R Z5041 u78 78) u127 127),(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨Z1761,(R Z5558 u127 127),Z1761,Z1761⟩,⟨Z2620,Z6861,Z2620,Z2620⟩,Z3830⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4315,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1125 u118 118),(R (R Z5297 u22 22) u127 127),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u71 Z2018 71),(R Z5707 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7172,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4587 u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1362 u28 28),(R Z5389 u127 127),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2245,(R Z5838 u50 50),Z2245,Z2245⟩,⟨Z3375,(R Z7601 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z653,(R Z4971 u78 78),Z653,Z653⟩,⟨(R Z1605 u127 127),(R Z5480 u127 127),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2440,Z6710,Z2440,Z2440⟩,Z3614⟩,⟨⟨Z864,(R (R Z5202 u22 22) u50 50),Z864,Z864⟩,⟨(R u99 (R Z1816 u67 67) 99),Z5590,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,⟨Z2661,Z6896,Z2661,Z2661⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4099 u50 50) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),(R Z5228 u22 22),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 Z1854 99),(R Z5619 u50 50),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨(R u117 Z2761 117),Z7007,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z317 7),Z4415,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1171 71),Z5328,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2081 u120 120),(R (R Z5741 u38 38) u50 50),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z3079,(R Z7283 u108 108),Z3079,Z3079⟩⟩,⟨⟨(R u12 Z497 12),(R Z4671 u127 127),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u92 (R u84 Z1438 84) 92),Z5422,(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2308,Z6030,Z2308,Z2308⟩,⟨Z3443,(R Z7772 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z733 71),(R Z5000 u78 78),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1692 65),(R Z5515 u50 50),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2495,Z6767,Z2495,Z2495⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4212 u22 22) u38 38),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5251 u22 22),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u117 Z1914 117),(R Z5652 u127 127),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u56 (R u54 Z2882 54) 56),(R Z7078 u108 108),(R u56 (R u54 Z2882 54) 56),(R u56 (R u54 Z2882 54) 56)⟩⟩,⟨⟨(R u7 Z338 7),Z4461,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1244 57),Z5350,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2131,(R Z5773 u127 127),Z2131,Z2131⟩,⟨Z3230,(R Z7394 u108 108),Z3230,Z3230⟩⟩,⟨⟨(R u12 Z551 12),(R Z4937 u78 78),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u126 Z1530 126),(R Z5442 u127 127),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2377 126),Z6190,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3501,(R Z7839 u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u12 Z771 12),(R Z5021 u78 78),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1749,(R (R Z5536 u38 38) u50 50),Z1749,Z1749⟩,⟨(R u121 Z2547 121),Z6830,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3757⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4263,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u117 Z1058 117),(R (R Z5276 u22 22) u127 127),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1977,Z5680,Z1977,Z1977⟩,⟨(R u121 Z2952 121),Z7143,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z386,(R Z4535 u38 38),Z386,Z386⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5372 u38 38) u127 127),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2196,(R Z5810 u127 127),Z2196,Z2196⟩,⟨Z3326,(R Z7475 u108 108),Z3326,Z3326⟩⟩,⟨⟨Z620,(R (R Z4955 u38 38) u78 78),Z620,Z620⟩,⟨Z1572,(R (R Z5463 u38 38) u127 127),Z1572,Z1572⟩,⟨Z2415,Z6530,Z2415,Z2415⟩,Z3574⟩,⟨⟨(R u1 Z823 1),(R Z5049 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u99 Z1792 99),(R Z5565 u127 127),(R u99 Z1792 99),(R u99 Z1792 99)⟩,⟨(R u99 Z2642 99),(R Z6878 u108 108),(R u99 Z2642 99),(R u99 Z2642 99)⟩,Z3841⟩⟩,⟨⟨⟨(R Z268 u22 22),Z4331,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1129,(R Z5305 u22 22),Z1129,Z1129⟩,⟨(R u71 Z2023 71),(R (R Z5711 u38 38) u50 50),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3021 57),Z7189,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z447,Z4603,Z447,Z447⟩,⟨(R Z1366 u28 28),Z5395,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u12 Z2249 12),(R Z5846 u127 127),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3382,(R Z7623 u108 108),Z3382,Z3382⟩⟩,⟨⟨(R Z673 u30 30),(R Z4977 u78 78),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5487 u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2451 u127 127),Z6731,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3619⟩,⟨⟨(R u84 Z892 84),(R Z5208 u22 22),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1830,Z5596,Z1830,Z1830⟩,⟨Z2674,Z6900,Z2674,Z2674⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4116 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R Z5235 u22 22),Z943,Z943⟩,⟨(R Z1870 u108 108),(R Z5626 u50 50),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7032 u108 108),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4424,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1177,Z5333,Z1177,Z1177⟩,⟨(R u57 Z2089 57),(R (R Z5752 u38 38) u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7292,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z519,(R Z4687 u50 50),Z519,Z519⟩,⟨(R (R Z1469 u30 30) u61 61),Z5426,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6094,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3451,Z7789,Z3451,Z3451⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5005 u38 38) u78 78),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u99 (R u65 Z1700 65) 99),Z5522,(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2503 u108 108),Z6782,(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4223 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R (R Z5257 u22 22) u127 127),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z1954,(R Z5661 u38 38),Z1954,Z1954⟩,⟨(R u56 (R u54 Z2890 54) 56),Z7098,(R u56 (R u54 Z2890 54) 56),(R u56 (R u54 Z2890 54) 56)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4468 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1268 121),Z5355,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5781,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7420,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z4941 u38 38) u78 78),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u126 Z1541 126),Z5447,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2388 126),Z6230,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3519,(R Z7851 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u12 Z777 12),(R Z5029 u78 78),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1753,Z5543,Z1753,Z1753⟩,⟨Z2589,Z6837,Z2589,Z2589⟩,Z3762⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4279,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1104,(R Z5283 u22 22),Z1104,Z1104⟩,⟨(R u7 Z1992 7),(R Z5687 u50 50),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R Z7159 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4551 u38 38) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u92 Z1316 92),(R Z5376 u50 50),(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u99 Z2226 99),Z5821,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3341,(R Z7483 u108 108),Z3341,Z3341⟩⟩,⟨⟨Z638,(R Z4959 u78 78),Z638,Z638⟩,⟨Z1582,(R Z5467 u50 50),Z1582,Z1582⟩,⟨Z2426,Z6622,Z2426,Z2426⟩,Z3591⟩,⟨⟨(R u65 Z845 65),(R Z5194 u22 22),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u99 Z1797 99),(R Z5572 u50 50),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u99 Z2649 99),Z6886,(R u99 Z2649 99),(R u99 Z2649 99)⟩,Z3860⟩⟩,⟨⟨⟨Z286,Z4351,Z286,Z286⟩,⟨(R u7 Z1139 7),Z5314,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2048,(R Z5718 u38 38),Z2048,Z2048⟩,⟨(R u57 Z3031 57),(R Z7198 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u12 Z456 12),(R Z4620 u127 127),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R u92 Z1373 92),Z5401,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2253,(R (R Z5862 u50 50) u127 127),Z2253,Z2253⟩,⟨Z3388,(R Z7674 u108 108),Z3388,Z3388⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4981 u78 78),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u92 Z1638 92),(R Z5494 u50 50),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2459,Z6743,Z2459,Z2459⟩,Z3635⟩,⟨⟨(R u84 Z901 84),(R Z5212 u22 22),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1834,(R (R Z5602 u38 38) u50 50),Z1834,Z1834⟩,⟨Z2695,Z6926,Z2695,Z2695⟩,(R Z4063 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4083 u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z906 84),(R Z5220 u22 22),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1839 u35 35),Z5609,(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨Z2706,Z6947,Z2706,Z2706⟩⟩,⟨⟨Z296,(R Z4379 u38 38),Z296,Z296⟩,⟨(R u7 Z1149 7),Z5319,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2067,(R Z5727 u38 38),Z2067,Z2067⟩,⟨(R u121 Z3047 121),Z7232,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z486,Z4643,Z486,Z486⟩,⟨(R u92 (R u84 Z1422 84) 92),Z5410,(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u12 Z2258 12),Z5978,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3427,(R Z7708 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z714 7),(R Z4989 u78 78),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u92 Z1649 92),(R Z5508 u127 127),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6750,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4195 u22 22),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z950 84),(R Z5240 u22 22),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1897 u53 53),Z5636,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u56 Z2834 56),Z7050,(R u56 Z2834 56),(R u56 Z2834 56)⟩⟩,⟨⟨(R u71 Z331 71),Z4439,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1219 84),Z5340,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2117 121),Z5761,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3200 126),Z7337,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z4707 u127 127),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,⟨Z1487,Z5433,Z1487,Z1487⟩,⟨Z2336,Z6126,Z2336,Z2336⟩,⟨Z3471,(R Z7808 u108 108),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z751 71),(R Z5012 u78 78),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1735 u38 38) u50 50),Z5527,(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,⟨(R u57 Z2521 57),Z6791,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4235 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1019 84),(R (R (R Z5267 u22 22) u38 38) u127 127),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1965,(R Z5666 u50 50),Z1965,Z1965⟩,⟨(R u57 Z2940 57),Z7119,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4512 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R Z5362 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2180,(R Z5796 u50 50),Z2180,Z2180⟩,⟨(R (R Z3315 u120 120) u127 127),Z7442,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R (R Z4946 u50 50) u78 78),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1557,(R Z5454 u38 38),Z1557,Z1557⟩,⟨Z2404,Z6394,Z2404,Z2404⟩,Z3550⟩,⟨⟨(R (R Z807 u76 76) u78 78),(R (R Z5036 u50 50) u78 78),(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1758,Z5551,Z1758,Z1758⟩,⟨(R Z2611 u118 118),Z6858,(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4308,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1116,(R (R Z5291 u22 22) u127 127),Z1116,Z1116⟩,⟨(R u71 Z2012 71),(R (R Z5697 u50 50) u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7167 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4571,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1339,Z5383,Z1339,Z1339⟩,⟨(R Z2238 u108 108),Z5830,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3357,(R Z7535 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R Z649 u78 78),(R Z4967 u78 78),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1602 u127 127),Z5474,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2432,(R Z6694 u108 108),Z2432,Z2432⟩,Z3610⟩,⟨⟨(R u65 Z854 65),(R Z5199 u22 22),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z5586 u127 127),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,⟨Z2657,Z6892,Z2657,Z2657⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4092 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z915,(R (R Z5224 u22 22) u38 38),Z915,Z915⟩,⟨(R u99 Z1848 99),Z5615,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R Z2713 u120 120),Z6980,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4399 u50 50),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),Z5325,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2077 u120 120),(R Z5736 u38 38),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3060 121),Z7262,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z490 u76 76),Z4655,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5419,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u12 Z2262 12),(R Z6014 u108 108),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3434,(R Z7728 u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u7 Z722 7),(R Z4995 u78 78),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),Z5512,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2488,(R Z6760 u108 108),Z2488,Z2488⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4205 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z5247 u22 22) u38 38),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u117 Z1903 117),(R (R Z5642 u50 50) u127 127),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7065,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u7 Z335 7),Z4444,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,Z5345,Z1235,Z1235⟩,⟨(R u121 Z2125 121),(R Z5768 u50 50),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3206 126),(R Z7384 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z4929 u22 22) u78 78),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1497 u125 125),(R Z5437 u50 50),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2345 u125 125),Z6166,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3491,(R Z7813 u108 108),Z3491,Z3491⟩⟩,⟨⟨Z768,(R Z5016 u78 78),Z768,Z768⟩,⟨Z1743,(R Z5533 u38 38),Z1743,Z1743⟩,⟨(R u121 Z2541 121),Z6810,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4255,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1053 117),(R (R Z5271 u22 22) u50 50),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1974 u118 118),(R Z5674 u50 50),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7140,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4527 u38 38),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1288,(R (R Z5367 u38 38) u50 50),Z1288,Z1288⟩,⟨Z2187,(R Z5805 u50 50),Z2187,Z2187⟩,⟨Z3320,Z7458,Z3320,Z3320⟩⟩,⟨⟨Z605,(R Z4952 u78 78),Z605,Z605⟩,⟨Z1566,(R (R Z5458 u38 38) u50 50),Z1566,Z1566⟩,⟨Z2411,Z6502,Z2411,Z2411⟩,Z3569⟩,⟨⟨(R u1 Z814 1),(R (R Z5042 u50 50) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1762,Z5559,Z1762,Z1762⟩,⟨(R Z2634 u35 35),(R Z6874 u108 108),(R Z2634 u35 35),(R Z2634 u35 35)⟩,Z3833⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4319,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u118 118),(R (R Z5298 u22 22) u50 50),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u71 Z2019 71),(R Z5708 u38 38),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3018,Z7176,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),Z4595,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1363 u28 28),Z5390,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u12 Z2246 12),(R Z5841 u50 50),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3376,Z7603,Z3376,Z3376⟩⟩,⟨⟨Z654,(R Z4972 u78 78),Z654,Z654⟩,⟨Z1606,Z5481,Z1606,Z1606⟩,⟨(R Z2448 u127 127),Z6713,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3615⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z5203 u22 22),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5591,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2666,(R Z6897 u108 108),Z2666,Z2666⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4100 u50 50) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z940 u20 20),(R (R Z5229 u22 22) u50 50),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1856,Z5623,Z1856,Z1856⟩,⟨(R u117 Z2764 117),(R Z7012 u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4417 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1172 71),(R Z5329 u38 38),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2082 u120 120),(R (R (R Z5742 u38 38) u50 50) u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7287 u108 108),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z499 12),(R Z4672 u127 127),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u92 (R Z1443 u76 76) 92),Z5423,(R u92 (R Z1443 u76 76) 92),(R u92 (R Z1443 u76 76) 92)⟩,⟨Z2310,Z6058,Z2310,Z2310⟩,⟨Z3445,Z7774,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5001 u78 78) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1694 65),Z5516,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2500,Z6773,Z2500,Z2500⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4215 u22 22),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R Z5252 u22 22) u50 50),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1919,(R Z5655 u38 38),Z1919,Z1919⟩,⟨(R u56 Z2884 56),Z7086,(R u56 Z2884 56),(R u56 Z2884 56)⟩⟩,⟨⟨(R u7 Z339 7),Z4463,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1245 57),(R Z5351 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2136,(R Z5774 u50 50),Z2136,Z2136⟩,⟨Z3231,(R Z7407 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u12 Z553 12),(R Z4938 u78 78),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u126 Z1533 126),(R Z5443 u38 38),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2380 126),Z6202,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3503,(R Z7843 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z773,(R Z5022 u78 78),Z773,Z773⟩,⟨Z1750,(R Z5540 u38 38),Z1750,Z1750⟩,⟨(R u121 Z2548 121),Z6831,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3758⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4264,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u117 Z1062 117),(R Z5277 u22 22),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u7 Z1981 7),(R Z5681 u50 50),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),Z7144,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z387,(R Z4536 u38 38),Z387,Z387⟩,⟨(R (R Z1312 u28 28) u58 58),Z5373,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2210 u35 35),(R Z5816 u127 127),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3333,(R Z7479 u108 108),Z3333,Z3333⟩⟩,⟨⟨Z621,(R Z4956 u78 78),Z621,Z621⟩,⟨Z1574,Z5464,Z1574,Z1574⟩,⟨Z2418,(R Z6586 u108 108),Z2418,Z2418⟩,Z3575⟩,⟨⟨(R u1 Z830 1),(R (R Z5050 u78 78) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u99 Z1793 99),(R Z5566 u50 50),(R u99 Z1793 99),(R u99 Z1793 99)⟩,⟨Z2644,(R Z6879 u108 108),Z2644,Z2644⟩,Z3854⟩⟩,⟨⟨⟨(R Z269 u38 38),Z4339,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u7 Z1132 7),(R (R Z5306 u22 22) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,(R Z5712 u38 38),Z2030,Z2030⟩,⟨(R u57 Z3022 57),Z7191,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u12 Z452 12),Z4615,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u92 Z1369 92),(R Z5396 u127 127),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2250,(R Z5852 u127 127),Z2250,Z2250⟩,⟨Z3384,(R Z7656 u108 108),Z3384,Z3384⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4978 u78 78) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5488 u50 50),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2452 u127 127),Z6732,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3620⟩,⟨⟨(R u84 Z894 84),(R Z5209 u22 22),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1831,(R Z5597 u127 127),Z1831,Z1831⟩,⟨(R u56 Z2683 56),(R Z6913 u108 108),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4119 u78 78) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z944 84),(R (R Z5236 u22 22) u38 38),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1871,Z5630,Z1871,Z1871⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7038,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4427 u38 38),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1182,(R Z5334 u50 50),Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z5754,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u92 Z3104 92),Z7295,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨Z531,(R Z4688 u50 50),Z531,Z531⟩,⟨(R (R Z1470 u30 30) u61 61),Z5429,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6102,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3452,(R Z7791 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5006 u38 38) u50 50) u78 78),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5523,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨Z2504,Z6784,Z2504,Z2504⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4224 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z5258 u22 22) u38 38),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z1955,(R (R Z5662 u38 38) u127 127),Z1955,Z1955⟩,⟨(R u56 (R u54 Z2891 54) 56),Z7102,(R u56 (R u54 Z2891 54) 56),(R u56 (R u54 Z2891 54) 56)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4492 u50 50),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1270 121),Z5356,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5788 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7430 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z561 12),(R Z4942 u78 78),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u126 Z1544 126),(R Z5448 u50 50),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2391 126),Z6306,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3521⟩,⟨⟨Z778,(R (R Z5030 u50 50) u78 78),Z778,Z778⟩,⟨Z1754,Z5544,Z1754,Z1754⟩,⟨Z2596,Z6838,Z2596,Z2596⟩,Z3763⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z4283,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1105,(R (R Z5284 u22 22) u127 127),Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z5691,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),(R Z7163 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4556,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u92 Z1317 92),Z5377,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u99 Z2230 99),(R Z5822 u127 127),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3351,(R Z7484 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z641,(R (R Z4960 u50 50) u78 78),Z641,Z641⟩,⟨Z1590,Z5468,Z1590,Z1590⟩,⟨Z2427,(R Z6658 u108 108),Z2427,Z2427⟩,Z3593⟩,⟨⟨(R u65 Z847 65),(R Z5195 u22 22),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1799 99),(R Z5575 u50 50),(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R u99 Z2651 99),Z6887,(R u99 Z2651 99),(R u99 Z2651 99)⟩,Z3861⟩⟩,⟨⟨⟨Z289,Z4363,Z289,Z289⟩,⟨(R u7 Z1141 7),Z5315,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2052 u38 38),(R (R Z5719 u38 38) u50 50),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3032 57),Z7200,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z458,Z4623,Z458,Z458⟩,⟨(R u92 Z1375 92),(R Z5402 u127 127),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2254,(R Z5868 u127 127),Z2254,Z2254⟩,⟨Z3390,(R Z7678 u108 108),Z3390,Z3390⟩⟩,⟨⟨Z705,(R Z4982 u78 78),Z705,Z705⟩,⟨Z1640,(R Z5497 u50 50),Z1640,Z1640⟩,⟨Z2461,(R Z6744 u108 108),Z2461,Z2461⟩,Z3653⟩,⟨⟨(R u84 Z902 84),(R Z5213 u22 22),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1835,(R Z5603 u38 38),Z1835,Z1835⟩,⟨(R u84 Z2696 84),(R Z6928 u108 108),(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R Z4067 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4087 u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z907,(R (R Z5221 u22 22) u127 127),Z907,Z907⟩,⟨(R Z1843 u35 35),Z5610,(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u84 Z2707 84),(R Z6955 u108 108),(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R Z297 u78 78),Z4383,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u71 Z1158 71),Z5320,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2069,(R Z5730 u38 38),Z2069,Z2069⟩,⟨(R u121 Z3048 121),(R Z7244 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z487 u76 76) u78 78),Z4644,(R (R Z487 u76 76) u78 78),(R (R Z487 u76 76) u78 78)⟩,⟨(R u92 Z1424 92),(R Z5411 u127 127),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2259,Z5986,Z2259,Z2259⟩,⟨Z3428,(R Z7719 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4990 u78 78) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1652,Z5509,Z1652,Z1652⟩,⟨(R (R Z2478 u46 46) u64 64),Z6753,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4196 u22 22),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z952 84),(R (R Z5241 u22 22) u50 50),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1899,(R Z5637 u127 127),Z1899,Z1899⟩,⟨(R Z2851 u53 53),Z7051,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z332 71),Z4440,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1220 84),(R Z5341 u38 38),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2119 121),(R Z5762 u50 50),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3202 126),(R Z7349 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R Z4731 u127 127),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨Z1490,Z5434,Z1490,Z1490⟩,⟨Z2339,Z6150,Z2339,Z2339⟩,⟨Z3472,Z7809,Z3472,Z3472⟩⟩,⟨⟨Z754,(R Z5013 u78 78),Z754,Z754⟩,⟨Z1739,Z5530,Z1739,Z1739⟩,⟨(R u57 Z2522 57),Z6792,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4247 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R Z5268 u22 22),Z1023,Z1023⟩,⟨Z1968,Z5670,Z1968,Z1968⟩,⟨(R u57 Z2941 57),Z7123,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4515 u38 38),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1279 121),(R Z5364 u38 38),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2183 u108 108),Z5800,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3317,Z7443,Z3317,Z3317⟩⟩,⟨⟨Z599,(R Z4947 u78 78),Z599,Z599⟩,⟨Z1560,(R Z5455 u38 38),Z1560,Z1560⟩,⟨Z2405,Z6418,Z2405,Z2405⟩,Z3563⟩,⟨⟨(R Z808 u78 78),(R Z5037 u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1759,(R Z5553 u50 50),Z1759,Z1759⟩,⟨(R Z2612 u118 118),(R Z6859 u108 108),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4311 u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R (R Z5292 u22 22) u50 50),Z1119,Z1119⟩,⟨(R u71 Z2013 71),Z5700,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7168 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4583,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1341,(R Z5384 u50 50),Z1341,Z1341⟩,⟨Z2243,(R Z5831 u127 127),Z2243,Z2243⟩,⟨Z3372,Z7537,Z3372,Z3372⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4968 u38 38) u78 78),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1603 u127 127),(R Z5475 u50 50),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2434,(R Z6698 u108 108),Z2434,Z2434⟩,Z3611⟩,⟨⟨(R u65 Z856 65),(R Z5200 u22 22),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R Z5587 u38 38),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨(R u99 Z2658 99),Z6893,(R u99 Z2658 99),(R u99 Z2658 99)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4093 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R Z5225 u22 22),Z917,Z917⟩,⟨(R u99 Z1850 99),(R Z5616 u127 127),(R u99 Z1850 99),(R u99 Z1850 99)⟩,⟨(R u117 Z2757 117),(R Z6988 u108 108),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u7 Z314 7),Z4403,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1167 71),(R Z5326 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2079 u120 120),(R (R Z5737 u38 38) u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R Z3069 u127 127),Z7263,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R (R Z492 u76 76) u78 78),Z4667,(R (R Z492 u76 76) u78 78),(R (R Z492 u76 76) u78 78)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5420 u38 38),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨Z2295,Z6022,Z2295,Z2295⟩,⟨Z3437,(R Z7729 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4996 u50 50) u78 78),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1669 1),Z5513,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2489,Z6762,Z2489,Z2489⟩,Z3691⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4207 u22 22),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1000 84),(R Z5248 u22 22),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u117 Z1905 117),Z5645,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u56 (R u54 Z2879 54) 56),Z7073,(R u56 (R u54 Z2879 54) 56),(R u56 (R u54 Z2879 54) 56)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4447 u50 50),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1239 57),(R Z5346 u50 50),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),Z5769,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3209 126),(R Z7388 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u12 Z548 12),(R (R (R Z4931 u22 22) u50 50) u78 78),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1498 u125 125),Z5438,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2346 u125 125),Z6174,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3498,(R Z7833 u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u12 Z769 12),(R Z5019 u78 78),(R u12 Z769 12),(R u12 Z769 12)⟩,⟨Z1744,(R Z5534 u38 38),Z1744,Z1744⟩,⟨(R u121 Z2542 121),Z6813,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4259,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1054,(R Z5272 u22 22),Z1054,Z1054⟩,⟨(R Z1975 u118 118),Z5678,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2949 121),(R Z7141 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4531 u38 38) u50 50),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1296,(R Z5368 u38 38),Z1296,Z1296⟩,⟨(R Z2188 u108 108),(R (R Z5806 u50 50) u127 127),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3321,Z7459,Z3321,Z3321⟩⟩,⟨⟨Z609,(R Z4953 u78 78),Z609,Z609⟩,⟨Z1568,(R Z5459 u38 38),Z1568,Z1568⟩,⟨Z2412,(R Z6518 u108 108),Z2412,Z2412⟩,Z3570⟩,⟨⟨(R u1 Z817 1),(R (R Z5045 u50 50) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,(R Z5560 u50 50),Z1763,Z1763⟩,⟨Z2635,Z6875,Z2635,Z2635⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4324,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u118 118),(R (R Z5301 u22 22) u50 50),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z5709 u38 38),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R u57 Z3019 57),Z7182,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z436,Z4596,Z436,Z436⟩,⟨(R Z1364 u28 28),(R Z5391 u50 50),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2247,(R (R Z5842 u50 50) u127 127),Z2247,Z2247⟩,⟨Z3378,Z7607,Z3378,Z3378⟩⟩,⟨⟨Z657,(R (R Z4973 u50 50) u78 78),Z657,Z657⟩,⟨Z1614,(R Z5482 u50 50),Z1614,Z1614⟩,⟨Z2449,Z6716,Z2449,Z2449⟩,Z3616⟩,⟨⟨(R (R (R Z887 u20 20) u22 22) u50 50),(R Z5206 u22 22),(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1818,(R Z5592 u50 50),Z1818,Z1818⟩,⟨(R u56 Z2671 56),Z6898,(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4103 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z941 u20 20),(R Z5233 u22 22),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1857,(R Z5624 u127 127),Z1857,Z1857⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7023 u108 108),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4419 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1174 71),Z5330,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2083,(R Z5745 u38 38),Z2083,Z2083⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7288 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u12 Z500 12),(R Z4675 u50 50),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1447,Z5424,Z1447,Z1447⟩,⟨(R (R Z2316 u46 46) u61 61),Z6070,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3446,(R Z7787 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5002 u38 38) u78 78),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1695 65),Z5519,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2501 u108 108),(R Z6775 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4216 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5253 u22 22),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1951,(R (R Z5657 u38 38) u50 50),Z1951,Z1951⟩,⟨(R u56 Z2885 56),Z7090,(R u56 Z2885 56),(R u56 Z2885 56)⟩⟩,⟨⟨(R u7 Z340 7),Z4464,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1248 57),(R Z5352 u38 38),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2151,(R Z5777 u50 50),Z2151,Z2151⟩,⟨(R (R Z3232 u61 61) u64 64),Z7408,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u12 Z555 12),(R Z4939 u78 78),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u126 Z1535 126),Z5444,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2382 126),(R Z6218 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3505,(R Z7844 u108 108),Z3505,Z3505⟩⟩,⟨⟨Z774,(R (R Z5023 u50 50) u78 78),Z774,Z774⟩,⟨Z1751,(R (R Z5541 u38 38) u127 127),Z1751,Z1751⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6834,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3759⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4271 u38 38),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u117 Z1067 117),(R (R Z5279 u22 22) u50 50),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1986 7),Z5685,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2955 121),Z7147,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4547 u38 38),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5374,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2212,(R Z5817 u50 50),Z2212,Z2212⟩,⟨Z3337,Z7481,Z3337,Z3337⟩⟩,⟨⟨Z625,(R Z4957 u78 78),Z625,Z625⟩,⟨Z1579,Z5465,Z1579,Z1579⟩,⟨Z2420,Z6594,Z2420,Z2420⟩,Z3579⟩,⟨⟨(R u65 Z840 65),(R (R Z5056 u78 78) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u99 Z1794 99),Z5570,(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u99 Z2645 99),Z6884,(R u99 Z2645 99),(R u99 Z2645 99)⟩,Z3858⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z4343,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u7 Z1135 7),(R (R Z5312 u22 22) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u56 Z2038 56),(R Z5715 u38 38),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z3029 57),Z7193,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u12 Z453 12),Z4616,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u92 Z1370 92),(R Z5397 u50 50),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u12 Z2251 12),(R Z5855 u50 50),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3385,Z7658,Z3385,Z3385⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4979 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5492,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R Z2453 u127 127),Z6733,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3632⟩,⟨⟨Z895,(R Z5210 u22 22),Z895,Z895⟩,⟨Z1832,(R Z5598 u38 38),Z1832,Z1832⟩,⟨(R (R Z2690 u20 20) u50 50),Z6920,(R (R Z2690 u20 20) u50 50),(R (R Z2690 u20 20) u50 50)⟩,(R (R Z4055 u22 22) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4120 u78 78) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z945 84),(R Z5237 u22 22),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1882,(R Z5631 u127 127),Z1882,Z1882⟩,⟨(R (R u117 Z2771 117) u125 125),Z7044,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4431,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 Z1202 56),Z5335,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u57 Z2100 57),(R Z5755 u50 50),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u92 Z3106 92),Z7298,(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨Z535,(R (R Z4691 u50 50) u127 127),Z535,Z535⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5430 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2321 u61 61),Z6110,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3454,(R Z7792 u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5007 u38 38) u78 78),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1703 65),Z5524,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2505 u108 108),Z6788,(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4227 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 (R u84 Z1014 84) 92),(R (R Z5261 u22 22) u38 38),(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z1957,Z5663,Z1957,Z1957⟩,⟨(R u56 (R u54 Z2894 54) 56),(R Z7103 u108 108),(R u56 (R u54 Z2894 54) 56),(R u56 (R u54 Z2894 54) 56)⟩⟩,⟨⟨(R u71 Z361 71),Z4495,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1271 121),(R Z5357 u50 50),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5790 u50 50),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u126 Z3302 126),Z7435,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u12 Z564 12),(R Z4943 u78 78),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1553,Z5449,Z1553,Z1553⟩,⟨Z2401,Z6342,Z2401,Z2401⟩,Z3545⟩,⟨⟨Z782,(R Z5031 u78 78),Z782,Z782⟩,⟨Z1755,(R Z5545 u50 50),Z1755,Z1755⟩,⟨Z2602,(R Z6852 u108 108),Z2602,Z2602⟩,Z3764⟩⟩,⟨⟨⟨Z194,(R Z4291 u50 50),Z194,Z194⟩,⟨Z1107,(R Z5285 u22 22),Z1107,Z1107⟩,⟨(R u7 Z1997 7),(R Z5692 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2962 121),Z7164,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4564,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1322,Z5380,Z1322,Z1322⟩,⟨(R u99 Z2232 99),(R Z5823 u50 50),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨Z3352,(R Z7485 u108 108),Z3352,Z3352⟩⟩,⟨⟨Z644,(R Z4964 u78 78),Z644,Z644⟩,⟨Z1591,Z5471,Z1591,Z1591⟩,⟨Z2428,Z6666,Z2428,Z2428⟩,Z3595⟩,⟨⟨(R u65 Z849 65),(R Z5196 u22 22),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1802 99),(R (R Z5576 u50 50) u127 127),(R u99 Z1802 99),(R u99 Z1802 99)⟩,⟨Z2652,Z6888,Z2652,Z2652⟩,Z3862⟩⟩,⟨⟨⟨Z292,(R Z4367 u127 127),Z292,Z292⟩,⟨(R u7 Z1143 7),(R Z5316 u38 38),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2057,(R Z5723 u38 38),Z2057,Z2057⟩,⟨(R u57 Z3033 57),Z7201,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z459,Z4624,Z459,Z459⟩,⟨(R u92 Z1377 92),(R Z5403 u50 50),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u12 Z2255 12),Z5954,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3422,(R Z7701 u108 108),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z707 7),(R Z4983 u78 78),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u92 Z1643 92),(R (R Z5498 u50 50) u127 127),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨Z2463,Z6746,Z2463,Z2463⟩,Z3654⟩,⟨⟨(R u84 Z903 84),(R Z5214 u22 22),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1836,(R Z5606 u38 38),Z1836,Z1836⟩,⟨Z2700,Z6937,Z2700,Z2700⟩,(R Z4071 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33054 ok33054)
