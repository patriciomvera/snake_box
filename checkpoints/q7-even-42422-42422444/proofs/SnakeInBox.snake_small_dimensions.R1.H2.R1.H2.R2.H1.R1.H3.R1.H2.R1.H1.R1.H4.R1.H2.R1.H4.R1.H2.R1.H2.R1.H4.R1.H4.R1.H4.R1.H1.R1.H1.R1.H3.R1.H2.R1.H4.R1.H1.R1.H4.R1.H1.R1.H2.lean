import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s23148 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8043591149838238384156) (lf 90117) (lf 90117)) (node (lf 792728653582860428) (lf 8043735284817523802176) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16711868629) (lf 6272631656766815633428) (lf 16711868629) (lf 16711868629)) (lf 3244315)) (node (node (lf 94568470126724) (lf 117659287601196) (lf 94568470126724) (lf 94568470126724)) (node (lf 9076653869361651925158) (lf 8486529217773582450784) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17248821409) (lf 7453277323980437848090) (lf 17248821409) (lf 17248821409)) (lf 3391829)) (node (node (lf 1270064574820999178) (lf 8412580087702768582708) (lf 1270064574820999178) (lf 1270064574820999178)) (node (lf 55531042086981) (lf 828739306377019400) (lf 55531042086981) (lf 55531042086981)) (node (lf 17248936145) (lf 7674701308757696561188) (lf 17248936145) (lf 17248936145)) (lf 11543085067)) (node (node (lf 10773132750418740527108) (lf 8043744286519220420662) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 990906280989769868) (lf 7453160222693544607756) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1810621) (lf 999903583229689918) (lf 1810621) (lf 1810621)) (lf 918834384642424856))) (node (node (node (lf 1597603) (lf 139648446742556) (lf 1597603) (lf 1597603)) (node (lf 1369129474381430800) (lf 9150539935839179931724) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 122610379350219) (lf 891800697216483350) (lf 122610379350219) (lf 122610379350219)) (lf 3326247)) (node (node (lf 1204243) (lf 7822338316140471222316) (lf 1204243) (lf 1204243)) (node (lf 12953559197) (lf 134700913033236) (lf 12953559197) (lf 12953559197)) (node (lf 7047258149) (lf 999890387479543846) (lf 7047258149) (lf 7047258149)) (lf 3440993)) (node (node (lf 86322065875085) (lf 9371900851529957670964) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369543813) (lf 909815094786473992) (lf 15369543813) (lf 15369543813)) (node (lf 2007251) (lf 936849888703545382) (lf 2007251) (lf 2007251)) (lf 15301640199)) (node (node (lf 8412526040113556504708) (lf 112163071557696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1712333) (lf 6272640659568023879692) (lf 1712333) (lf 1712333)) (node (lf 2105599) (lf 7453367415764194721854) (lf 2105599) (lf 2105599)) (lf 1008911876090232856))) (node (node (node (lf 10000375941) (lf 8043744272225569259548) (lf 10000375941) (lf 10000375941)) (node (lf 169328347856932) (lf 8412679184486756958292) (lf 169328347856932) (lf 169328347856932)) (node (lf 14832803997) (lf 855785094336987158) (lf 14832803997) (lf 14832803997)) (lf 3408183)) (node (node (lf 46732801187861) (lf 9371909854331165917228) (lf 46732801187861) (lf 46732801187861)) (node (lf 139650863194294) (lf 134705073881182) (lf 139650863194294) (lf 139650863194294)) (node (lf 131407143526599) (lf 12349341800) (lf 131407143526599) (lf 131407143526599)) (lf 3391859)) (node (node (lf 8117414157133615890572) (lf 112162400469046) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630405) (lf 7674611221371986198536) (lf 1630405) (lf 1630405)) (node (lf 8121147479) (lf 7674638261661448142890) (lf 8121147479) (lf 8121147479)) (lf 981902372551442443)) (node (node (lf 11879620745) (lf 139651667968076) (lf 11879620745) (lf 11879620745)) (node (lf 1744981) (lf 882806691430170636) (lf 1744981) (lf 1744981)) (lf 3449251) (lf 1008923970718318616))) (node (node (node (lf 1188963496369373188) (lf 8043591158634331406380) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1499191) (lf 9150566962934502342742) (lf 1499191) (lf 1499191)) (node (lf 140202699612375) (lf 8781559988681230073878) (lf 140202699612375) (lf 140202699612375)) (lf 3227973)) (node (node (lf 10256632912558071889926) (lf 8264961099116549947444) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9445602264933595480224) (lf 134703463465030) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16040878251) (lf 1071967772726902858) (lf 16040878251) (lf 16040878251)) (lf 3408255)) (node (node (lf 2885984291) (lf 9371810780636921724982) (lf 2885984291) (lf 2885984291)) (node (lf 119860459299010) (lf 6124985642184786214924) (lf 119860459299010) (lf 119860459299010)) (node (lf 16577781943) (lf 891813893100847152) (lf 16577781943) (lf 16577781943)) (lf 11543085080)) (node (node (lf 26941055131661) (lf 139652607492186) (lf 26941055131661) (lf 26941055131661)) (node (lf 12618104419007622332438) (lf 8781650055176219508748) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3211535) (lf 1144040757645852696)))) (node (node (node (node (lf 286727) (lf 7084369465202851627036) (lf 286727) (lf 286727)) (node (lf 3288719399) (lf 8412679173491640680512) (lf 3288719399) (lf 3288719399)) (node (lf 1843413) (lf 6494019607249497178132) (lf 1843413) (lf 1843413)) (lf 3391773)) (node (node (lf 918828892453707908) (lf 126455380754476) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 9076653868811560468630) (lf 9371981940512506298464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6913040483) (lf 7453376403172240179226) (lf 6913040483) (lf 6913040483)) (lf 3359063)) (node (node (lf 120407060603027) (lf 7896125296833490157620) (lf 120407060603027) (lf 120407060603027)) (node (lf 11953940565910645915652) (lf 6051207670890045292552) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 17181819088) (lf 7674737337554715590692) (lf 17181819088) (lf 17181819088)) (lf 963869282075574283)) (node (node (lf 15369281699) (lf 9150548930943806783542) (lf 15369281699) (lf 15369281699)) (node (lf 5436465223) (lf 6272586616372495335436) (lf 5436465223) (lf 5436465223)) (node (lf 1720444884563640414) (lf 107764488405060) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1144014369366392856))) (node (node (node (lf 1409359877) (lf 8265006121918684200988) (lf 1409359877) (lf 1409359877)) (node (lf 1581233) (lf 9150548943038434689100) (lf 1581233) (lf 1581233)) (node (lf 999920078253867162) (lf 7305649325995941199894) (lf 999920078253867162) (lf 999920078253867162)) (lf 3260715)) (node (node (lf 10134659219) (lf 9150503889449974857772) (lf 10134659219) (lf 10134659219)) (node (lf 864795044384964764) (lf 1103496267982045206) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 134155788370116) (lf 909820593955225642) (lf 134155788370116) (lf 134155788370116)) (lf 3391845)) (node (node (lf 88521223348365) (lf 9150548929844295155764) (lf 88521223348365) (lf 88521223348365)) (node (lf 1630279) (lf 6272631650169745866760) (lf 1630279) (lf 1630279)) (node (lf 2023603) (lf 7231979452087373643814) (lf 2023603) (lf 2023603)) (lf 16643981323)) (node (node (lf 10847144912192639614982) (lf 123158187999296) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5839167571) (lf 8191102043237306908684) (lf 5839167571) (lf 5839167571)) (node (lf 17249018081) (lf 7674755366246876266558) (lf 17249018081) (lf 17249018081)) (lf 963882476215304216))) (node (node (node (lf 13221666949) (lf 8265123215508996046876) (lf 13221666949) (lf 13221666949)) (node (lf 103916265447603) (lf 8412697198885266473044) (lf 103916265447603) (lf 103916265447603)) (node (lf 53332690034767) (lf 101165136936982) (lf 53332690034767) (lf 53332690034767)) (lf 3244351)) (node (node (lf 117110136283283) (lf 9371927868729675431980) (lf 117110136283283) (lf 117110136283283)) (node (lf 21475369008) (lf 1103490771363348516) (lf 21475369008) (lf 21475369008)) (node (lf 135805189808295) (lf 999903581619077182) (lf 135805189808295) (lf 135805189808295)) (lf 3375481)) (node (node (lf 1826977) (lf 123157516910646) (lf 1826977) (lf 1826977)) (node (lf 1630345) (lf 855785093397463048) (lf 1630345) (lf 1630345)) (node (lf 8523800631) (lf 7231979454286396899370) (lf 8523800631) (lf 8523800631)) (lf 1144034160575987723)) (node (node (lf 96768164659336) (lf 126458065109076) (lf 96768164659336) (lf 96768164659336)) (node (lf 1531270608053633044) (lf 7305766414088694906892) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3178761) (lf 1144031961552699416))) (node (node (node (lf 221195) (lf 100067101294636) (lf 221195) (lf 221195)) (node (lf 11437512784544503578646) (lf 9150611998930776129622) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1144037465621479638) (lf 101165808435226) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3227975)) (node (node (lf 14429642899) (lf 105565196386356) (lf 14429642899) (lf 14429642899)) (node (lf 4765294659) (lf 1103489673596534846) (lf 4765294659) (lf 4765294659)) (node (lf 15973761194) (lf 828753601907441700) (lf 15973761194) (lf 15973761194)) (lf 85763786211339)) (node (node (lf 11476967587) (lf 8265060179407863906358) (lf 11476967587) (lf 11476967587)) (node (lf 42336231399437) (lf 7010429357724455305228) (lf 42336231399437) (lf 42336231399437)) (node (lf 206716307161192) (lf 7674701315354766327856) (lf 206716307161192) (lf 206716307161192)) (lf 963864884028997656)) (node (node (lf 26941055082509) (lf 139653010145376) (lf 26941055082509) (lf 26941055082509)) (node (lf 14967038151) (lf 7674521155976508391444) (lf 14967038151) (lf 14967038151)) (lf 3326223) (lf 94568469331996)))) (node (node (node (node (lf 548883) (lf 9371765730346996776988) (lf 548883) (lf 548883)) (node (lf 4228243499) (lf 8486511185782886891584) (lf 4228243499) (lf 4228243499)) (node (lf 136354475983060) (lf 101165002719252) (lf 136354475983060) (lf 136354475983060)) (lf 3178789)) (node (node (lf 647215) (lf 7822284272944942678060) (lf 647215) (lf 647215)) (node (lf 16711622839) (lf 9372063007504822370404) (lf 16711622839) (lf 16711622839)) (node (lf 15369789603) (lf 8781559990880253329434) (lf 15369789603) (lf 15369789603)) (lf 3539287)) (node (node (lf 15944730714125) (lf 8486421107193269551156) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369543875) (lf 7674521149379438624776) (lf 15369543875) (lf 15369543875)) (node (lf 17181573296) (lf 828755801064947750) (lf 17181573296) (lf 17181573296)) (lf 981884780365135883)) (node (node (lf 11611185285) (lf 9150566945342316298294) (lf 11611185285) (lf 11611185285)) (node (lf 6375989323) (lf 8191048000041778364428) (lf 6375989323) (lf 6375989323)) (node (lf 140204310388959) (lf 1071965575314260038) (lf 140204310388959) (lf 140204310388959)) (lf 14362001432))) (node (node (node (lf 2483134469) (lf 8043699236229295472668) (lf 2483134469) (lf 2483134469)) (node (lf 12282405043) (lf 9150593979034708475980) (lf 12282405043) (lf 12282405043)) (node (lf 15101305051) (lf 7453232285785140805654) (lf 15101305051) (lf 15101305051)) (lf 3244337)) (node (node (lf 12013723795) (lf 8412670155297269645356) (lf 12013723795) (lf 12013723795)) (node (lf 1432179870104207406) (lf 134701584220202) (lf 1432179870104207406) (lf 1432179870104207406)) (node (lf 1892455) (lf 936845490254381104) (lf 1892455) (lf 1892455)) (lf 3211625)) (node (node (lf 121506840682637) (lf 9150566944242804670516) (lf 121506840682637) (lf 121506840682637)) (node (lf 12027664488512300269574) (lf 7453223270889304653832) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1108019663920054450) (lf 7674755353052736733222) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 981890277923356683)) (node (node (lf 15503646887) (lf 139650862661696) (lf 15503646887) (lf 15503646887)) (node (lf 14698586323) (lf 7010528436916257636364) (lf 14698586323) (lf 14698586323)) (node (lf 17248821441) (lf 7674755370644922777670) (lf 17248821441) (lf 17248821441)) (lf 1117004865827602456))) (node (node (node (lf 188423) (lf 9371972895929856196636) (lf 188423) (lf 188423)) (node (lf 103916265447573) (lf 8486511196778003169364) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232909938767) (lf 7674728322658879438870) (lf 52232909938767) (lf 52232909938767)) (lf 3375425)) (node (node (lf 117110136283269) (lf 9150611975841031946284) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115691323553) (lf 1103492970520854566) (lf 106115691323553) (lf 106115691323553)) (node (lf 1108012517094375590) (lf 999906880153960516) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3473785)) (node (node (lf 1564823) (lf 139650191573046) (lf 1564823) (lf 1564823)) (node (lf 1712265) (lf 7453340364479616499720) (lf 1712265) (lf 1712265)) (node (lf 17114800375) (lf 7453367404769078444074) (lf 17114800375) (lf 17114800375)) (lf 10469212184)) (node (node (lf 10994466657705893576714) (lf 123159664394326) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14832803989) (lf 7453376395475658784780) (lf 14832803989) (lf 14832803989)) (lf 3293449) (lf 1144034160575987736))) (node (node (node (lf 42334217805837) (lf 7896026213243641315372) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107957911) (lf 8412724223781565628506) (lf 101717107957911) (lf 101717107957911)) (node (lf 23623114832) (lf 999887088542007322) (lf 23623114832) (lf 23623114832)) (lf 3162443)) (node (node (lf 13745439023113) (lf 119858847760436) (lf 13745439023113) (lf 13745439023113)) (node (lf 15235326147) (lf 134703462809670) (lf 15235326147) (lf 15235326147)) (node (lf 827437) (lf 7010528450110397169700) (lf 827437) (lf 827437)) (lf 125351036649483)) (node (node (lf 12013854883) (lf 9371864823832450269238) (lf 12013854883) (lf 12013854883)) (node (lf 114912724082885) (lf 7674512144379207122956) (lf 114912724082885) (lf 114912724082885)) (node (lf 17249018103) (lf 7453376415266868084784) (lf 17249018103) (lf 17249018103)) (lf 1144008871808172056)) (node (node (lf 97318390292645) (lf 139653412798566) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430036119) (lf 765699907515662356) (lf 14430036119) (lf 14430036119)) (lf 3227927) (lf 7895981168451274506268)))) (node (node (node (node (lf 1335429) (lf 119857237147676) (lf 1335429) (lf 1335429)) (node (lf 1450033) (lf 9371981922920320254016) (lf 1450033) (lf 1450033)) (node (lf 1558297154224275482) (lf 8191264177221939052564) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211559)) (node (node (lf 5435957261) (lf 8412580083304722071596) (lf 5435957261) (lf 5435957261)) (node (lf 16711688377) (lf 1103486371437723656) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 101166211137574) (lf 1876069) (lf 1876069)) (lf 3318163)) (node (node (lf 1279038238836817932) (lf 8043735278220454035508) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15369609413) (lf 792721504474628104) (lf 15369609413) (lf 15369609413)) (node (lf 679987) (lf 855785095410728998) (lf 679987) (lf 679987)) (lf 13690830859)) (node (node (lf 15369281669) (lf 9150611981338590085174) (lf 15369281669) (lf 15369281669)) (node (lf 1712209) (lf 855771899526365196) (lf 1712209) (lf 1712209)) (node (lf 1153061708849987774) (lf 1071971072872398928) (lf 1153061708849987774) (lf 1153061708849987774)) (lf 15435874328))) (node (node (node (lf 9463472261) (lf 7896161312436369653788) (lf 9463472261) (lf 9463472261)) (node (lf 12282388627) (lf 9371981929517390020684) (lf 12282388627) (lf 12282388627)) (node (lf 15101305045) (lf 7674611229068567592982) (lf 15101305045) (lf 15101305045)) (lf 3424565)) (node (node (lf 1220629) (lf 8043744281021662281772) (lf 1220629) (lf 1220629)) (node (lf 12953575607) (lf 134703329050692) (lf 12953575607) (lf 12953575607)) (node (lf 56631493189671) (lf 108864000491590) (lf 56631493189671) (lf 56631493189671)) (lf 3309935)) (node (node (lf 8117288054694580748428) (lf 9150611980239078457396) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15503777987) (lf 7453232278088559411208) (lf 15503777987) (lf 15503777987)) (node (lf 2007221) (lf 999890383721447462) (lf 2007221) (lf 2007221)) (lf 1144026463994478603)) (node (node (lf 12416589991) (lf 123158993305676) (lf 12416589991) (lf 12416589991)) (node (lf 14430134467) (lf 765688909446594572) (lf 14430134467) (lf 14430134467)) (node (lf 3227907) (lf 8781650087062056714310) (lf 3227907) (lf 3227907)) (lf 1035944469373550616))) (node (node (node (lf 13745036271621) (lf 7084360466799689891884) (lf 13745036271621) (lf 13745036271621)) (node (lf 9002857885867424759956) (lf 9371981933915436531796) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123710025195735) (lf 8781541974282720559126) (lf 123710025195735) (lf 123710025195735)) (lf 3522881)) (node (node (lf 954862087049461892) (lf 100067638165556) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 141300197630113) (lf 1103492970789290026) (lf 141300197630113) (lf 141300197630113)) (node (lf 197919140266084) (lf 1071965573703647302) (lf 197919140266084) (lf 197919140266084)) (lf 3219847)) (node (node (lf 12953329821) (lf 8043645207327418089526) (lf 12953329821) (lf 12953329821)) (node (lf 12175202411205714526218) (lf 5534689831825006821388) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 17114783975) (lf 8191264189316566958122) (lf 17114783975) (lf 17114783975)) (lf 1026906483658555416)) (node (node (lf 11611234467) (lf 139652339056726) (lf 11611234467) (lf 11611234467)) (node (lf 52232641470487) (lf 8781541968785162420236) (lf 52232641470487) (lf 52232641470487)) (lf 3244301) (lf 1144037459110920216))) (node (node (node (lf 95118293049477) (lf 9371765739143089799212) (lf 95118293049477) (lf 95118293049477)) (node (lf 135802102669463) (lf 9371972930014716657754) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101304993) (lf 7305676349792728727578) (lf 15101304993) (lf 15101304993)) (lf 3211601)) (node (node (lf 153933305774088) (lf 136351522422836) (lf 153933305774088) (lf 153933305774088)) (node (lf 14161633475) (lf 134706147213416) (lf 14161633475) (lf 14161633475)) (node (lf 1958119) (lf 891813892295540772) (lf 1958119) (lf 1958119)) (lf 981870486713761803)) (node (node (lf 8338730055520019054755) (lf 8412670160794827784246) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114912724033677) (lf 6051207673089068548108) (lf 114912724033677) (lf 114912724033677)) (node (lf 2105565) (lf 882809992917844030) (lf 2105565) (lf 2105565)) (lf 1026919677798285336)) (node (node (lf 103915728511141) (lf 8412634137495366893632) (lf 103915728511141) (lf 103915728511141)) (node (lf 135804116066455) (lf 891800697082265620) (lf 135804116066455) (lf 135804116066455)) (lf 3408153) (lf 8486276978811053899804))))) (node (node (node (node (node (lf 155653) (lf 8412526031313100505116) (lf 155653) (lf 155653)) (node (lf 846773498580123788) (lf 8412670166292385923136) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1843415) (lf 6493992585651732906004) (lf 1843415) (lf 1843415)) (lf 3277083)) (node (node (lf 112160656171140) (lf 119858310889516) (lf 112160656171140) (lf 112160656171140)) (node (lf 9076653869361651925142) (lf 9150612004428334268512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 141302345375905) (lf 7674638252865355120666) (lf 141302345375905) (lf 141302345375905)) (lf 3424597)) (node (node (lf 1270064574753816586) (lf 8486367063997741006900) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 46734412128261) (lf 7453115184498247565320) (lf 46734412128261) (lf 46734412128261)) (node (lf 17248936113) (lf 855774096133701668) (lf 17248936113) (lf 17248936113)) (lf 1144008871808172043)) (node (node (lf 10773348923200854310916) (lf 8265105215404137693238) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 990904631520952460) (lf 7674521151578461880332) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 140753864720572) (lf 104465953521726) (lf 140753864720572) (lf 140753864720572)) (lf 981884780365135896))) (node (node (node (lf 106663500726404) (lf 7822284264148849655836) (lf 106663500726404) (lf 106663500726404)) (node (lf 12953460909) (lf 9371900864724097204300) (lf 12953460909) (lf 12953460909)) (node (lf 121510733373595) (lf 909815095725998102) (lf 121510733373595) (lf 121510733373595)) (lf 3162411)) (node (node (lf 1543675923) (lf 8043699245025388494892) (lf 1543675923) (lf 1543675923)) (node (lf 12685058221) (lf 134702523645972) (lf 12685058221) (lf 12685058221)) (node (lf 57731139018789) (lf 91270203375654) (lf 57731139018789) (lf 57731139018789)) (lf 3490145)) (node (node (lf 121506572230805) (lf 8043744285419708792884) (lf 121506572230805) (lf 121506572230805)) (node (lf 125908377247941) (lf 936836692550746120) (lf 125908377247941) (lf 125908377247941)) (node (lf 2007219) (lf 999900283486847014) (lf 2007219) (lf 2007219)) (lf 15301640203)) (node (node (lf 1368103) (lf 116561118134336) (lf 1368103) (lf 1368103)) (node (lf 15101206733) (lf 828753600296828940) (lf 15101206733) (lf 15101206733)) (node (lf 17249067233) (lf 882809987549134910) (lf 17249067233) (lf 17249067233)) (lf 1026926274868150296))) (node (node (node (lf 11074117765) (lf 8265105201110486532124) (lf 11074117765) (lf 11074117765)) (node (lf 169328347856916) (lf 9150548947436481200212) (lf 169328347856916) (lf 169328347856916)) (node (lf 14832738461) (lf 909828289865531414) (lf 14832738461) (lf 14832738461)) (lf 3424567)) (node (node (lf 83418980732527781374738436) (lf 8265123224305089069100) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1581121) (lf 16442982504) (lf 1581121) (lf 1581121)) (node (lf 127008828350631) (lf 882809991307231294) (lf 127008828350631) (lf 127008828350631)) (lf 3424627)) (node (node (lf 1319067) (lf 116560447045686) (lf 1319067) (lf 1319067)) (node (lf 13356277897) (lf 765686710423339016) (lf 13356277897) (lf 13356277897)) (node (lf 8121147447) (lf 891813892698193962) (lf 8121147447) (lf 8121147447)) (lf 1008923970718318603)) (node (node (lf 12416491657) (lf 119860995244116) (lf 12416491657) (lf 12416491657)) (node (lf 46734814781461) (lf 891813890684928012) (lf 46734814781461) (lf 46734814781461)) (lf 3514795) (lf 1026938369496236056))) (node (node (node (lf 1188963496839159814) (lf 8412526040109193527340) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 34638307581975) (lf 8412724221582542372950) (lf 34638307581975) (lf 34638307581975)) (node (lf 14967070935) (lf 936831192845123606) (lf 14967070935) (lf 14967070935)) (lf 3342661)) (node (node (lf 10256777027746147745798) (lf 8412535051706494795828) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9445602264933327044768) (lf 134704134553680) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 16040681643) (lf 999913477223727184) (lf 16040681643) (lf 16040681643)) (lf 3441023)) (node (node (lf 2886000675) (lf 7822338321638029361206) (lf 2886000675) (lf 2886000675)) (node (lf 1679437) (lf 6272559594774731063308) (lf 1679437) (lf 1679437)) (node (lf 16577650871) (lf 101166881767472) (lf 16577650871) (lf 16577650871)) (lf 864785690750451736)) (node (node (lf 3288703019) (lf 125359358771296) (lf 3288703019) (lf 3288703019)) (node (lf 103367511432038389123694614) (lf 1071933684510949388) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3244303) (lf 1144050653250650136)))) (node (node (node (node (lf 286731) (lf 7527091322972686172188) (lf 286731) (lf 286731)) (node (lf 4228259887) (lf 8265123235300205346880) (lf 4228259887) (lf 4228259887)) (node (lf 16711950549) (lf 7453250299084138692628) (lf 16711950549) (lf 16711950549)) (lf 3440925)) (node (node (lf 139275) (lf 136350985551916) (lf 139275) (lf 139275)) (node (lf 12416639157) (lf 9372063005305799114848) (lf 12416639157) (lf 12416639157)) (node (lf 15504023779) (lf 7674755346455666966554) (lf 15504023779) (lf 15504023779)) (lf 3408215)) (node (node (lf 14698111123) (lf 8043699249423435006004) (lf 14698111123) (lf 14698111123)) (node (lf 11953940565911115702276) (lf 6272568599774962565128) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 17181819056) (lf 7674755351953225105444) (lf 17181819056) (lf 17181819056)) (lf 981883680853491723)) (node (node (lf 125905692565667) (lf 9371909859828724056118) (lf 125905692565667) (lf 125905692565667)) (node (lf 6376005711) (lf 828747003226963980) (lf 6376005711) (lf 6376005711)) (node (lf 1720444884563640382) (lf 909835988728627270) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 12885426200))) (node (node (node (lf 2483101701) (lf 8412580074508629049372) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 8412697194487219961932) (lf 1466419) (lf 1466419)) (node (lf 999920078253801626) (lf 7453223278585886048278) (lf 999920078253801626) (lf 999920078253801626)) (lf 3309867)) (node (node (lf 10403094675) (lf 9371864818334892130348) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 1103492969715548186) (lf 1564735) (lf 1564735)) (node (lf 134155788370084) (lf 855780696961564720) (lf 134155788370084) (lf 134155788370084)) (lf 3424615)) (node (node (lf 103914654638229) (lf 9371909858729212428340) (lf 103914654638229) (lf 103914654638229)) (node (lf 56630151012419) (lf 6493992579054663139336) (lf 56630151012419) (lf 56630151012419)) (node (lf 1859795) (lf 7453340380972290916390) (lf 1859795) (lf 1859795)) (lf 17046683655)) (node (node (lf 10847144912193109417990) (lf 125357211287616) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6107603027) (lf 747674510937079820) (lf 6107603027) (lf 6107603027)) (node (lf 17249018049) (lf 8191264200311683235902) (lf 17249018049) (lf 17249018049)) (lf 981896874993221656))) (node (node (node (lf 13221798021) (lf 8412697168098940895260) (lf 13221798021) (lf 13221798021)) (node (lf 101716973740181) (lf 8486484175180238897236) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825498701915) (lf 7453340372176197894166) (lf 69825498701915) (lf 69825498701915)) (lf 3277119)) (node (node (lf 99516339626117) (lf 8412724198492798189612) (lf 99516339626117) (lf 99516339626117)) (node (lf 106115691421881) (lf 134701181108260) (lf 106115691421881) (lf 106115691421881)) (node (lf 1108016365720846534) (lf 104464342908990) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3408249)) (node (node (lf 1269911) (lf 125356540198966) (lf 1269911) (lf 1269911)) (node (lf 1712325) (lf 882806691161735176) (lf 1712325) (lf 1712325)) (node (lf 7986798679) (lf 7453340383171314171946) (lf 7986798679) (lf 7986798679)) (lf 1144037459110920203)) (node (node (lf 101166211170440) (lf 136353669906516) (lf 101166211170440) (lf 101166211170440)) (node (lf 186922681532436) (lf 7453340366678639755276) (lf 186922681532436) (lf 186922681532436)) (lf 3211529) (lf 1008926169741606936))) (node (node (node (lf 352267) (lf 7084369473998944649260) (lf 352267) (lf 352267)) (node (lf 11437512780695877238806) (lf 9371972927815693402198) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843297) (lf 855771900465889306) (lf 1843297) (lf 1843297)) (lf 3260743)) (node (node (lf 118209782145171) (lf 112162266251316) (lf 118209782145171) (lf 118209782145171)) (node (lf 5033730115) (lf 1103490773108179006) (lf 5033730115) (lf 5033730115)) (node (lf 15973564586) (lf 7010510435711887654948) (lf 15973564586) (lf 15973564586)) (lf 94560952975371)) (node (node (lf 12013838499) (lf 8412634131997808754742) (lf 12013838499) (lf 12013838499)) (node (lf 5436448837) (lf 7231790286609372577804) (lf 5436448837) (lf 5436448837)) (node (lf 206716307161192) (lf 855780693203468336) (lf 206716307161192) (lf 206716307161192)) (lf 981879282806915096)) (node (node (lf 3288703013) (lf 136354743648356) (lf 3288703013) (lf 3288703013)) (node (lf 16577716439) (lf 720660612706942996) (lf 16577716439) (lf 16577716439)) (lf 3195157) (lf 7084324429206577840156)))) (node (node (node (node (lf 548899) (lf 105563585773596) (lf 548899) (lf 548899)) (node (lf 4228243495) (lf 8486529200181396406336) (lf 4228243495) (lf 4228243495)) (node (lf 1794139) (lf 7453340371076686266388) (lf 1794139) (lf 1794139)) (lf 3195173)) (node (node (lf 9961593105863934033926) (lf 7896071249239915102252) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 12953526453) (lf 9372063008604333998182) (lf 12953526453) (lf 12953526453)) (node (lf 1892579) (lf 855774099891798052) (lf 1892579) (lf 1892579)) (lf 3359067)) (node (node (lf 1279038238836817932) (lf 9150503893848021368884) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 117111747289283) (lf 6493947543058389352456) (lf 117111747289283) (lf 117111747289283)) (node (lf 974931) (lf 7453250308979743342630) (lf 974931) (lf 974931)) (lf 1026920777309929483)) (node (node (lf 15369347237) (lf 8412724203990356328502) (lf 15369347237) (lf 15369347237)) (node (lf 6375989319) (lf 693631315408535564) (lf 6375989319) (lf 6375989319)) (node (lf 140203773386943) (lf 936859785516154954) (lf 140203773386943) (lf 140203773386943)) (lf 14630469656))) (node (node (node (lf 4630618117) (lf 8412634117704157593628) (lf 4630618117) (lf 4630618117)) (node (lf 12148170915) (lf 9371954907919625748556) (lf 12148170915) (lf 12148170915)) (node (lf 14832853205) (lf 7674593214670058078230) (lf 14832853205) (lf 14832853205)) (lf 3309873)) (node (node (lf 14161207443) (lf 8486457131592242069548) (lf 14161207443) (lf 14161207443)) (node (lf 1432213955031851054) (lf 134701986873392) (lf 1432213955031851054) (lf 1432213955031851054)) (node (lf 61029942616135) (lf 96767761514544) (lf 61029942616135) (lf 61029942616135)) (lf 3228009)) (node (node (lf 103914386137229) (lf 9371927873127721943092) (lf 103914386137229) (lf 103914386137229)) (node (lf 12027736546106338197510) (lf 7674584199774221926408) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2040053) (lf 8191264187117543702566) (lf 2040053) (lf 2040053)) (lf 1008911876090232843)) (node (node (lf 126456052375714) (lf 116561923440716) (lf 126456052375714) (lf 126456052375714)) (node (lf 14295916739) (lf 7305676342096147333132) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 8191264204709729747014) (lf 3162371) (lf 3162371)) (lf 1144026463994478616))) (node (node (node (lf 319495) (lf 9371981903129110954012) (lf 319495) (lf 319495)) (node (lf 101716973625493) (lf 9150611997831264501844) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364451415) (lf 7453376400973216923670) (lf 69825364451415) (lf 69825364451415)) (lf 3408193)) (node (node (lf 810733704834072708) (lf 9150620983040286703660) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115557105825) (lf 134701315325990) (lf 106115557105825) (lf 106115557105825)) (node (lf 1108016365720617126) (lf 909835987118014534) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506553)) (node (node (lf 1826967) (lf 7527136373262611120182) (lf 1826967) (lf 1826967)) (node (lf 114362498449544) (lf 7674755336560062316552) (lf 114362498449544) (lf 114362498449544)) (node (lf 16712130791) (lf 7453376411968333201450) (lf 16712130791) (lf 16712130791)) (lf 918820090991050776)) (node (node (lf 10994466657705893576714) (lf 125358687682646) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14295802005) (lf 7674737324360576057356) (lf 14295802005) (lf 14295802005)) (lf 3326217) (lf 1026943867054456856))) (node (node (node (lf 80999653353768227677749252) (lf 8043600165833586163756) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 105015777091751) (lf 8486511200076538052698) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321425) (lf 7453223280784909303834) (lf 15101321425) (lf 15101321425)) (lf 3195211)) (node (node (lf 153933305790484) (lf 123157382692916) (lf 153933305790484) (lf 153933305790484)) (node (lf 13624729795) (lf 1103496271471706186) (lf 13624729795) (lf 13624729795)) (node (lf 630829) (lf 7453250307880231714852) (lf 630829) (lf 630829)) (lf 810733698323546123)) (node (node (lf 15235080355) (lf 7896161326730020814902) (lf 15235080355) (lf 15235080355)) (node (lf 114912724082829) (lf 8191020978444014092300) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130745) (lf 7674755358550294872112) (lf 16712130745) (lf 16712130745)) (lf 12080021528)) (node (node (lf 97318390292621) (lf 139654620758136) (lf 97318390292621) (lf 97318390292621)) (node (lf 16577650839) (lf 101165808386068) (lf 16577650839) (lf 16577650839)) (lf 3277079) (lf 8043555121041219354652)))) (node (node (node (node (lf 1597573) (lf 123155772080156) (lf 1597573) (lf 1597573)) (node (lf 11215908654132681342992) (lf 9372062987713613070400) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1558297154224209946) (lf 7453178242589612261398) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227943)) (node (node (lf 3288473609) (lf 8486367059599694495788) (lf 3288473609) (lf 3288473609)) (node (lf 1116998273120780468) (lf 134699302060040) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 6778806309) (lf 855775199403425830) (lf 6778806309) (lf 6778806309)) (lf 3342687)) (node (node (lf 156132597465100) (lf 8265096207105371308084) (lf 156132597465100) (lf 156132597465100)) (node (lf 13758931077) (lf 101165808287752) (lf 13758931077) (lf 13758931077)) (node (lf 1666396739890462770) (lf 882806693175001126) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 14227767307)) (node (node (lf 125906229502117) (lf 9371972910223507357750) (lf 125906229502117) (lf 125906229502117)) (node (lf 12396644407632502292496) (lf 891800696545394700) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1153061708313116862) (lf 122058139566174) (lf 1153061708313116862) (lf 1153061708313116862)) (lf 16643981336))) (node (node (node (lf 10000343173) (lf 8043735265026314502172) (lf 10000343173) (lf 10000343173)) (node (lf 819754100241744018) (lf 9372062994310682837068) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101305037) (lf 7305703369191469744150) (lf 15101305037) (lf 15101305037)) (lf 3506485)) (node (node (lf 29139004497941) (lf 8265105209906579554348) (lf 29139004497941) (lf 29139004497941)) (node (lf 140200686117047) (lf 134703463268422) (lf 140200686117047) (lf 140200686117047)) (node (lf 61029808136231) (lf 111063023747146) (lf 61029808136231) (lf 61029808136231)) (lf 3342703)) (node (node (lf 8117414157133615939732) (lf 9371972909123995729972) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15503909063) (lf 828755799051681800) (lf 15503909063) (lf 15503909063)) (node (lf 2023543) (lf 8781650069469870669862) (lf 2023543) (lf 2023543)) (lf 963886874261880843)) (node (node (lf 11879637129) (lf 125358016593996) (lf 11879637129) (lf 11879637129)) (node (lf 14430134419) (lf 7010555458514021908492) (lf 14430134419) (lf 14430134419)) (node (lf 3260675) (lf 8191291228506517274698) (lf 3260675) (lf 3260675)) (lf 1117009263874179096))) (node (node (node (lf 9739988966106397196292) (lf 7527082324569524437036) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 9002839869819446395028) (lf 8265123247394833252438) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140202833862875) (lf 7674755344256643710998) (lf 140202833862875) (lf 140202833862875)) (lf 3547567)) (node (node (lf 954862087519248516) (lf 7527091336166825705524) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 7121298999747529801888) (lf 1103486374122078256) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 197920146923622) (lf 936859783905542218) (lf 197920146923622) (lf 197920146923622)) (lf 3416479)) (node (node (lf 15100813469) (lf 8265006136212335362102) (lf 15100813469) (lf 15100813469)) (node (lf 13758980291) (lf 5682263784414951669772) (lf 13758980291) (lf 13758980291)) (node (lf 17114783959) (lf 909820590197129258) (lf 17114783959) (lf 17114783959)) (lf 1116978477548142616)) (node (node (lf 11544125602) (lf 123159932829786) (lf 11544125602) (lf 11544125602)) (node (lf 52232641372183) (lf 7674755338759085572108) (lf 52232641372183) (lf 52232641372183)) (lf 3293453) (lf 1035953265466703896))) (node (node (node (lf 112710479093893) (lf 105564659515436) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015642841255) (lf 9150621008329054142554) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709890896033) (lf 7453250302382673575962) (lf 123709890896033) (lf 123709890896033)) (lf 3244369)) (node (node (lf 1269787) (lf 139650057355316) (lf 1269787) (lf 1269787)) (node (lf 15235375299) (lf 5460866824533992112136) (lf 15235375299) (lf 15235375299)) (node (lf 2089199) (lf 909828290805055524) (lf 2089199) (lf 2089199)) (lf 1144000075715018763)) (node (node (lf 1351717) (lf 8486457137089800208438) (lf 1351717) (lf 1351717)) (node (lf 121510062301325) (lf 6272568601973985820684) (lf 121510062301325) (lf 121510062301325)) (node (lf 2105533) (lf 891817192172601406) (lf 2105533) (lf 2105533)) (lf 1116991671687872536)) (node (node (lf 97318390243469) (lf 8486421113790339317824) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076798001593970114710) (lf 909815095591780372) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3490073) (lf 9371720694350722990108))))) (node (node (node (node (node (lf 286725) (lf 9150395794262824747036) (lf 286725) (lf 286725)) (node (lf 846773498580074636) (lf 8486457142587358347328) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16711950551) (lf 828753600833699860) (lf 16711950551) (lf 16711950551)) (lf 3293467)) (node (node (lf 112161729912964) (lf 123156845821996) (lf 112161729912964) (lf 112161729912964)) (node (lf 9076626847213796245654) (lf 9371972933313251541088) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9445746397716005126304) (lf 909828290133966874) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3490133)) (node (node (lf 10537361555) (lf 9371810779537410097204) (lf 10537361555) (lf 10537361555)) (node (lf 11953868503918561476612) (lf 720657313366704136) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040730801) (lf 7453367401470543560740) (lf 16040730801) (lf 16040730801)) (lf 12080021515)) (node (node (lf 11611185315) (lf 8412679167994082541622) (lf 11611185315) (lf 11611185315)) (node (lf 990906280989720716) (lf 8781325796003048243212) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2089087) (lf 909834889216999492) (lf 2089087) (lf 2089087)) (lf 1008906378532012056))) (node (node (node (lf 1089541) (lf 7896071240443822080028) (lf 1089541) (lf 1089541)) (node (lf 1450157) (lf 8043744298613848326220) (lf 1450157) (lf 1450157)) (node (lf 122610245001371) (lf 936836693490270230) (lf 122610245001371) (lf 122610245001371)) (lf 3195179)) (node (node (lf 1812111379) (lf 8265060173910305767468) (lf 1812111379) (lf 1812111379)) (node (lf 12685058205) (lf 134700913049622) (lf 12685058205) (lf 12685058205)) (node (lf 6778560549) (lf 101166479573034) (lf 6778560549) (lf 6778560549)) (lf 3514795)) (node (node (lf 103914386186381) (lf 8265105214304626065460) (lf 103914386186381) (lf 103914386186381)) (node (lf 117111747289221) (lf 999887087334047752) (lf 117111747289221) (lf 117111747289221)) (node (lf 2023651) (lf 101166210678822) (lf 2023651) (lf 2023651)) (lf 15435874315)) (node (node (lf 10846928735012479320070) (lf 117660629778496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1843409) (lf 7305658327697637818380) (lf 1843409) (lf 1843409)) (node (lf 17249067201) (lf 7453376422963449479230) (lf 17249067201) (lf 17249067201)) (lf 1035933474257109016))) (node (node (node (lf 13221601413) (lf 8412679153700431380508) (lf 13221601413) (lf 13221601413)) (node (lf 1387137825643986964) (lf 9371909876321398472788) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1826911) (lf 936849887629803542) (lf 1826911) (lf 1826911)) (lf 3522871)) (node (node (lf 99516339626131) (lf 8412697176895033917484) (lf 99516339626131) (lf 99516339626131)) (node (lf 175926223028272) (lf 134706147623022) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805726941383) (lf 891817190561988670) (lf 135805726941383) (lf 135805726941383)) (lf 3506547)) (node (node (lf 1319063) (lf 117659958689846) (lf 1319063) (lf 1319063)) (node (lf 1712327) (lf 7010555456314998652936) (lf 1712327) (lf 1712327)) (node (lf 8523800679) (lf 909828291207708714) (lf 8523800679) (lf 8523800679)) (lf 1144031961552699403)) (node (node (lf 12416589961) (lf 123159530176596) (lf 12416589961) (lf 12416589961)) (node (lf 186922681647172) (lf 909828289194442764) (lf 186922681647172) (lf 186922681647172)) (lf 3547567) (lf 1035945568885194776))) (node (node (node (lf 1122437) (lf 9150395803058917769260) (lf 1122437) (lf 1122437)) (node (lf 65425170161687) (lf 8486511197877514797142) (lf 65425170161687) (lf 65425170161687)) (node (lf 17114587355) (lf 8781587010278994346006) (lf 17114587355) (lf 17114587355)) (lf 3162439)) (node (node (lf 10256777044238822162438) (lf 8486322028001467220020) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9445602263833815416992) (lf 134705074077790) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15235375275) (lf 1071971071261786192) (lf 15235375275) (lf 15235375275)) (lf 3506559)) (node (node (lf 3422871587) (lf 7896125297933001785398) (lf 3422871587) (lf 3422871587)) (node (lf 44535388921925) (lf 6493920523659648335884) (lf 44535388921925) (lf 44535388921925)) (node (lf 9372063017957162926262) (lf 7231979457584931782704) (lf 9372063017957162926262) (lf 9372063017957162926262)) (lf 918828887084204056)) (node (node (lf 24741897609229) (lf 126458870415456) (lf 24741897609229) (lf 24741897609229)) (node (lf 14430134471) (lf 828744804740546580) (lf 14430134471) (lf 14430134471)) (lf 3260687) (lf 6641602571436743295004)))) (node (node (node (node (lf 548875) (lf 7822239228152575868956) (lf 548875) (lf 548875)) (node (lf 7449485359) (lf 8412697187890150195264) (lf 7449485359) (lf 7449485359)) (node (lf 2040021) (lf 855785094202769428) (lf 2040021) (lf 2040021)) (lf 3490077)) (node (node (lf 385041) (lf 139649520484396) (lf 385041) (lf 385041)) (node (lf 12953526455) (lf 9150621013826612281444) (lf 12953526455) (lf 12953526455)) (node (lf 1876195) (lf 8191264180520473935898) (lf 1876195) (lf 1876195)) (lf 3424599)) (node (node (lf 119857237680274) (lf 8265060178308352278580) (lf 119857237680274) (lf 119857237680274)) (node (lf 13758931139) (lf 6493929528659879837704) (lf 13758931139) (lf 13758931139)) (node (lf 15973613744) (lf 8191264186018032074788) (lf 15973613744) (lf 15973613744)) (lf 1026919677798285323)) (node (node (lf 125906229436579) (lf 8265123229802647207990) (lf 125906229436579) (lf 125906229436579)) (node (lf 7449747535) (lf 7010456379322219577356) (lf 7449747535) (lf 7449747535)) (node (lf 1720444884563509310) (lf 936857586492899398) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 13690830872))) (node (node (node (lf 4630585349) (lf 9371810766343270563868) (lf 4630585349) (lf 4630585349)) (node (lf 3691421747) (lf 9150566957436944203852) (lf 3691421747) (lf 3691421747)) (node (lf 990912328639266970) (lf 7674584207470803320854) (lf 990912328639266970) (lf 990912328639266970)) (lf 3178801)) (node (node (lf 12013707411) (lf 7896161321232462676012) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956087) (lf 134701181567012) (lf 69823350956087) (lf 69823350956087)) (node (lf 1099004218327990436) (lf 891809493980594224) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3457383)) (node (node (lf 121506840682645) (lf 8265123228703135580212) (lf 121506840682645) (lf 121506840682645)) (node (lf 56630687883331) (lf 828752500516749320) (lf 56630687883331) (lf 56630687883331)) (node (lf 1859763) (lf 7453376409769309945894) (lf 1859763) (lf 1859763)) (lf 17046683659)) (node (node (lf 88859811120685952352403462) (lf 126456722931776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107619411) (lf 8781397853597086302220) (lf 6107619411) (lf 6107619411)) (node (lf 2105569) (lf 909831585313407038) (lf 2105569) (lf 2105569)) (lf 1026932871938015256))) (node (node (node (lf 7231862348606289805445) (lf 8412724189696705167388) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915996995733) (lf 9150566961834990714964) (lf 103915996995733) (lf 103915996995733)) (node (lf 69825498701911) (lf 7674701301061115166742) (lf 69825498701911) (lf 69825498701911)) (lf 3309887)) (node (node (lf 117108525670533) (lf 9150593961442522431532) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691389105) (lf 134702523793446) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108016365720846502) (lf 909834887606386756) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424633)) (node (node (lf 1564827) (lf 126456051843126) (lf 1564827) (lf 1564827)) (node (lf 14027366537) (lf 909828288926007304) (lf 14027366537) (lf 14027366537)) (node (lf 7986798647) (lf 7674701312056231444522) (lf 7986798647) (lf 7986798647)) (lf 1144039658134208523)) (node (node (lf 101166882275464) (lf 139652204838996) (lf 101166882275464) (lf 101166882275464)) (node (lf 14832804051) (lf 8191210129628363997196) (lf 14832804051) (lf 14832804051)) (lf 3227913) (lf 1026940568519524376))) (node (node (node (lf 614411) (lf 7527091331768779194412) (lf 614411) (lf 614411)) (node (lf 105015777091763) (lf 9371981935014948159574) (lf 105015777091763) (lf 105015777091763)) (node (lf 193520556818512) (lf 891800697484918810) (lf 193520556818512) (lf 193520556818512)) (lf 3293511)) (node (node (lf 14429905047) (lf 116560312827956) (lf 14429905047) (lf 14429905047)) (node (lf 5033746499) (lf 134702925938750) (lf 5033746499) (lf 5033746499)) (node (lf 15168258218) (lf 7453232293481722200100) (lf 15168258218) (lf 15168258218)) (lf 100059182202891)) (node (node (lf 15235063971) (lf 8486421108292781178934) (lf 15235063971) (lf 15235063971)) (node (lf 44535388872717) (lf 7305577262904345001996) (lf 44535388872717) (lf 44535388872717)) (node (lf 25233924214) (lf 7453367408067613327408) (lf 25233924214) (lf 25233924214)) (lf 1026915279751708696)) (node (node (lf 3288702989) (lf 139653278580836) (lf 3288702989) (lf 3288702989)) (node (lf 14967038103) (lf 7453178241490100633620) (lf 14967038103) (lf 14967038103)) (lf 3162391) (lf 7527046286976412385308)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112160655638556) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7449468967) (lf 9150611986836148224064) (lf 7449468967) (lf 7449468967)) (node (lf 52232909840411) (lf 7453376399873705295892) (lf 52232909840411) (lf 52232909840411)) (lf 3227941)) (node (node (lf 1140957193) (lf 8043645201829859950636) (lf 1140957193) (lf 1140957193)) (node (lf 136902151184565) (lf 134700912934920) (lf 136902151184565) (lf 136902151184565)) (node (lf 1859779) (lf 909817295420342308) (lf 1859779) (lf 1859779)) (lf 3391835)) (node (node (lf 156132597514260) (lf 9371864822732938641460) (lf 156132597514260) (lf 156132597514260)) (node (lf 125908377182403) (lf 7453178234893030866952) (lf 125908377182403) (lf 125908377182403)) (node (lf 974899) (lf 828759099599880230) (lf 974899) (lf 974899)) (lf 12885426187)) (node (node (lf 12148056197) (lf 9150593966940080570422) (lf 12148056197) (lf 12148056197)) (node (lf 7449731143) (lf 8781343810401557757964) (lf 7449731143) (lf 7449731143)) (node (lf 1153061708850118878) (lf 999910180299456586) (lf 1153061708850118878) (lf 1153061708850118878)) (lf 15033171992))) (node (node (node (lf 4630683653) (lf 8486421093999130017820) (lf 4630683653) (lf 4630683653)) (node (lf 12148170899) (lf 9150611993433217990732) (lf 12148170899) (lf 12148170899)) (node (lf 14832853197) (lf 7305676347593705472022) (lf 14832853197) (lf 14832853197)) (lf 3375413)) (node (node (lf 12013756563) (lf 9150539918246993887276) (lf 12013756563) (lf 12013756563)) (node (lf 11732696719620923899950) (lf 16443179168) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 61029942616103) (lf 104465953980478) (lf 61029942616103) (lf 61029942616103)) (lf 3309929)) (node (node (lf 121506572181645) (lf 8412724202890844700724) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736550504854511622) (lf 8191093033839028895752) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 2007269) (lf 8781559997477323096102) (lf 2007269) (lf 2007269)) (lf 954875276826345483)) (node (node (lf 11879637157) (lf 117661435084876) (lf 11879637157) (lf 11879637157)) (node (lf 14295916691) (lf 7453250294686092181516) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 8781587036667273412678) (lf 3187075) (lf 3187075)) (lf 981901273039798296))) (node (node (node (lf 581639) (lf 6715425585324827770924) (lf 581639) (lf 581639)) (node (lf 103915996881045) (lf 9371972926716181774420) (lf 103915996881045) (lf 103915996881045)) (node (lf 69825364451407) (lf 7674737329858134196246) (lf 69825364451407) (lf 69825364451407)) (lf 3440961)) (node (node (lf 954848892909928580) (lf 9371981911925203976236) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115288670369) (lf 134702523826218) (lf 106115288670369) (lf 106115288670369)) (node (lf 9076870067985174806694) (lf 936857584882286662) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539321)) (node (node (lf 1827007) (lf 7822284278442500816950) (lf 1827007) (lf 1827007)) (node (lf 1663051) (lf 8191264170624869285896) (lf 1663051) (lf 1663051)) (node (lf 16712130775) (lf 7674737340853250474026) (lf 16712130775) (lf 16712130775)) (lf 954848888546885656)) (node (node (lf 1342097980676988938) (lf 126458199326806) (lf 1342097980676988938) (lf 1342097980676988938)) (node (lf 9003002017000365523092) (lf 8191246158425383026700) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178765) (lf 1035951066443415576))) (node (node (node (lf 81000833945388945089052676) (lf 8264961094718503436332) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 105015777091735) (lf 9150593986731289870426) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101321377) (lf 828753601236353050) (lf 15101321377) (lf 15101321377)) (lf 3244363)) (node (node (lf 1261021641035644936) (lf 125356405981236) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 14161600707) (lf 134704133898320) (lf 14161600707) (lf 14161600707)) (node (lf 1957999) (lf 7010555471708161441828) (lf 1957999) (lf 1957999)) (lf 10469212171)) (node (node (lf 12013887651) (lf 8043735279319965663286) (lf 12013887651) (lf 12013887651)) (node (lf 112713566560397) (lf 666609717644263436) (lf 112713566560397) (lf 112713566560397)) (node (lf 1153058410315284664) (lf 8191264192615101841456) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 918833285130780696)) (node (node (lf 95119232770189) (lf 7896125303430559924288) (lf 95119232770189) (lf 95119232770189)) (node (lf 118211661586583) (lf 855771900063236116) (lf 118211661586583) (lf 118211661586583)) (lf 3293463) (lf 8264916049926136627228)))) (node (node (node (node (lf 1335443) (lf 125354795368476) (lf 1335443) (lf 1335443)) (node (lf 1369121227842879504) (lf 7896161338824648720460) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1558295504352788506) (lf 7674539171474529533974) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260711)) (node (node (lf 5435957257) (lf 9150449846254446313516) (lf 5435957257) (lf 5435957257)) (node (lf 12953559221) (lf 134700912967692) (lf 12953559221) (lf 12953559221)) (node (lf 55531981545509) (lf 891803996422455334) (lf 55531981545509) (lf 55531981545509)) (lf 3375457)) (node (node (lf 88521223397525) (lf 8412670159695316156468) (lf 88521223397525) (lf 88521223397525)) (node (lf 15369674949) (lf 882793497022201864) (lf 15369674949) (lf 15369674949)) (node (lf 2023669) (lf 891813892429758502) (lf 2023669) (lf 2023669)) (lf 14362001419)) (node (node (lf 125905692565637) (lf 9371981917422762115126) (lf 125905692565637) (lf 125905692565637)) (node (lf 1513254010252525584) (lf 909815095054909452) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1148553160883421374) (lf 130854232637544) (lf 1148553160883421374) (lf 1148553160883421374)) (lf 17046683672))) (node (node (node (lf 11074084997) (lf 8412670146501176623132) (lf 11074084997) (lf 11074084997)) (node (lf 1482805) (lf 8043744303011894837332) (lf 1482805) (lf 1482805)) (node (lf 15101304989) (lf 7453277321781414592534) (lf 15101304989) (lf 15101304989)) (lf 3522869)) (node (node (lf 46731190542357) (lf 8412679162496524402732) (lf 46731190542357) (lf 46731190542357)) (node (lf 17114341567) (lf 134703731703882) (lf 17114341567) (lf 17114341567)) (node (lf 108203214782563847118798886) (lf 114361558630480) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3482023)) (node (node (lf 8117414157133615939724) (lf 9371981916323250487348) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 126458200121538) (lf 7231889363602151653384) (lf 126458200121538) (lf 126458200121538)) (node (lf 8523817079) (lf 7231916403891613597738) (lf 8523817079) (lf 8523817079)) (lf 981901273039798283)) (node (node (lf 12416508041) (lf 126457528238156) (lf 12416508041) (lf 12416508041)) (node (lf 14698569923) (lf 7453277316283856453644) (lf 14698569923) (lf 14698569923)) (node (lf 3318163) (lf 1071978764487688286) (lf 3318163) (lf 3318163)) (lf 1144030862041055256))) (node (node (node (lf 9739988966106397196292) (lf 7822230229749414133804) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 9002857884217955877012) (lf 8412697199984778100822) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 15101321435) (lf 8191264178321450680342) (lf 15101321435) (lf 15101321435)) (lf 3178821)) (node (node (lf 1237015) (lf 7896026217641687826484) (lf 1237015) (lf 1237015)) (node (lf 9445602264933595545776) (lf 1103490772168654896) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 197920146923620) (lf 999910178688843850) (lf 197920146923620) (lf 197920146923620)) (lf 3359103)) (node (node (lf 123158188531868) (lf 8412580088802280210486) (lf 123158188531868) (lf 123158188531868)) (node (lf 14698520779) (lf 720657313635139596) (lf 14698520779) (lf 14698520779)) (node (lf 17114783927) (lf 8781559999676346351658) (lf 17114783927) (lf 17114783927)) (lf 1144000075715018776)) (node (node (lf 1417261) (lf 125358956118106) (lf 1417261) (lf 1417261)) (node (lf 12618104422856248672326) (lf 8191264172823892541452) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3326221) (lf 1117018059967332376))) (node (node (node (lf 112711552835717) (lf 112161729380396) (lf 112711552835717) (lf 112711552835717)) (node (lf 135802505322663) (lf 9371981937213971415130) (lf 135802505322663) (lf 135802505322663)) (node (lf 17248821457) (lf 765696606027989018) (lf 17248821457) (lf 17248821457)) (lf 3342673)) (node (node (lf 1270030489893355530) (lf 7527136372163099492404) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 8338874188302428700867) (lf 6051162634893771505672) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114718439) (lf 7305766427282834440228) (lf 17114718439) (lf 17114718439)) (lf 810742494416699403)) (node (node (lf 55528894341157) (lf 9150539923744552026166) (lf 55528894341157) (lf 55528894341157)) (node (lf 990906280989769924) (lf 7010438364923710062604) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007261) (lf 909831590682116158) (lf 2007261) (lf 2007261)) (lf 1144013269854748696)) (node (node (lf 103915728511117) (lf 9371864829330008408128) (lf 103915728511117) (lf 103915728511117)) (node (lf 15101255893) (lf 936836693356052500) (lf 15101255893) (lf 15101255893)) (lf 3162395) (lf 98966515908636))))) (node (node (node (node (node (lf 548869) (lf 100066027552796) (lf 548869) (lf 548869)) (node (lf 3288719403) (lf 8043744292016778559552) (lf 3288719403) (lf 3288719403)) (node (lf 2040023) (lf 7453232284685629177876) (lf 2040023) (lf 2040023)) (lf 3375389)) (node (node (lf 112161730035853) (lf 125355869110316) (lf 112161730035853) (lf 112161730035853)) (node (lf 9076653869361651826838) (lf 9150621011627589025888) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1859683) (lf 7453340374375221149722) (lf 1859683) (lf 1859683)) (lf 3539285)) (node (node (lf 14698127515) (lf 7822338320538517733428) (lf 14698127515) (lf 14698127515)) (node (lf 11953940561512599404548) (lf 7453151213295266594824) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 17248690353) (lf 7674728330355460833316) (lf 17248690353) (lf 17248690353)) (lf 954862082686615563)) (node (node (lf 12148056227) (lf 8486466144289054965814) (lf 12148056227) (lf 12148056227)) (node (lf 5436465227) (lf 6125012663782550487052) (lf 5436465227) (lf 5436465227)) (node (lf 69826438225983) (lf 936856486981271620) (lf 69826438225983) (lf 69826438225983)) (lf 1026920777309929496))) (node (node (node (lf 872488965) (lf 8043645193033766928412) (lf 872488965) (lf 872488965)) (node (lf 12953460909) (lf 8265105227498765598796) (lf 12953460909) (lf 12953460909)) (node (lf 999920078253867210) (lf 999887088273571862) (lf 999920078253867210) (lf 999920078253867210)) (lf 3244331)) (node (node (lf 1812127763) (lf 8412634126500250615852) (lf 1812127763) (lf 1812127763)) (node (lf 12684992669) (lf 134702523662358) (lf 12684992669) (lf 12684992669)) (node (lf 13134550210374361710628) (lf 891806195445710890) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3539297)) (node (node (lf 121506572230797) (lf 8412679166894570913844) (lf 121506572230797) (lf 121506572230797)) (node (lf 8412670172895966150788) (lf 87970057879560) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2023635) (lf 1071957877524906022) (lf 2023635) (lf 2023635)) (lf 16643981319)) (node (node (lf 10847144907794593103878) (lf 119859653066816) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1728595) (lf 7453232280287582666764) (lf 1728595) (lf 1728595)) (node (lf 2105593) (lf 891817186803892286) (lf 2105593) (lf 2105593)) (lf 1144019866924613656))) (node (node (node (lf 11074183301) (lf 9150548916650155622428) (lf 11074183301) (lf 11074183301)) (node (lf 169328347742228) (lf 8265123246295321624660) (lf 169328347742228) (lf 169328347742228)) (node (lf 53332690034775) (lf 999900282413105174) (lf 53332690034775) (lf 53332690034775)) (lf 3211583)) (node (node (lf 117108525670547) (lf 9150566939844758159404) (lf 117108525670547) (lf 117108525670547)) (node (lf 21475369022) (lf 134702523777060) (lf 21475369022) (lf 21475369022)) (node (lf 131407143297191) (lf 909831589071503422) (lf 131407143297191) (lf 131407143297191)) (lf 3252619)) (node (node (lf 1564833) (lf 119858981978166) (lf 1564833) (lf 1564833)) (node (lf 14027382921) (lf 7453277314084833198088) (lf 14027382921) (lf 14027382921)) (node (lf 8523800663) (lf 936849888971980842) (lf 8523800663) (lf 8523800663)) (lf 1008926169741606923)) (node (node (lf 101166882275492) (lf 125358553464916) (lf 101166882275492) (lf 101166882275492)) (node (lf 186922681647124) (lf 101164465848332) (lf 186922681647124) (lf 186922681647124)) (lf 3383707) (lf 1117010363385823256))) (node (node (node (lf 106507) (lf 9371756731943835041836) (lf 106507) (lf 106507)) (node (lf 11437512784544503578662) (lf 9150593984532266614870) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 17114587351) (lf 765699907918315546) (lf 17114587351) (lf 17114587351)) (lf 3211591)) (node (node (lf 12282159251) (lf 9371765743541136310324) (lf 12282159251) (lf 12282159251)) (node (lf 1597507) (lf 16443179112) (lf 1597507) (lf 1597507)) (node (lf 15973761226) (lf 122056528953438) (lf 15973761226) (lf 15973761226)) (lf 3539327)) (node (node (lf 11208532131) (lf 8043699250522946633782) (lf 11208532131) (lf 11208532131)) (node (lf 44535388921869) (lf 828743704692031500) (lf 44535388921869) (lf 44535388921869)) (node (lf 2039929) (lf 7453340386469849055280) (lf 2039929) (lf 2039929)) (lf 954857684640038936)) (node (node (lf 3020251149) (lf 136354475212896) (lf 3020251149) (lf 3020251149)) (node (lf 14430134423) (lf 7453160227091591118868) (lf 14430134423) (lf 14430134423)) (lf 3293455) (lf 6715389547731715719196)))) (node (node (node (node (lf 286739) (lf 8043600157037493141532) (lf 286739) (lf 286739)) (node (lf 3154468903) (lf 8412724209487914467392) (lf 3154468903) (lf 3154468903)) (node (lf 2040033) (lf 909828289731313684) (lf 2040033) (lf 2040033)) (lf 3522845)) (node (node (lf 647185) (lf 7527136367765052981292) (lf 647185) (lf 647185)) (node (lf 136902151184567) (lf 9371981942711529554020) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789635) (lf 909811794104107034) (lf 15369789635) (lf 15369789635)) (lf 3490135)) (node (node (lf 1286173) (lf 8412634130898297126964) (lf 1286173) (lf 1286173)) (node (lf 14295802051) (lf 7453160220494521352200) (lf 14295802051) (lf 14295802051)) (node (lf 140753461969072) (lf 8191291207615796346916) (lf 140753461969072) (lf 140753461969072)) (lf 12214255627)) (node (node (lf 12148121765) (lf 8412697182392592056374) (lf 12148121765) (lf 12148121765)) (node (lf 5302214727) (lf 7453178237092054122508) (lf 5302214727) (lf 5302214727)) (node (lf 1720444884026638398) (lf 999907981276201030) (lf 1720444884026638398) (lf 1720444884026638398)) (lf 14227767320))) (node (node (node (lf 1409392645) (lf 7822338307344378200092) (lf 1409392645) (lf 1409392645)) (node (lf 3557187619) (lf 8412724216084984234060) (lf 3557187619) (lf 3557187619)) (node (lf 999919527894007962) (lf 828753600967917590) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211569)) (node (node (lf 14161191059) (lf 8043735273822407524396) (lf 14161191059) (lf 14161191059)) (node (lf 69823350956079) (lf 134701315784742) (lf 69823350956079) (lf 69823350956079)) (node (lf 134155788124324) (lf 909823892490108976) (lf 134155788124324) (lf 134155788124324)) (lf 3178857)) (node (node (lf 103914654638221) (lf 8412697181293080428596) (lf 103914654638221) (lf 103914654638221)) (node (lf 56630687948871) (lf 7231862342004387381256) (lf 56630687948871) (lf 56630687948871)) (node (lf 1728691) (lf 8191246172719034187814) (lf 1728691) (lf 1728691)) (lf 963875879145439243)) (node (node (lf 12282290339) (lf 136352327729216) (lf 12282290339) (lf 12282290339)) (node (lf 14430150867) (lf 6494019602851450667020) (lf 14430150867) (lf 14430150867)) (node (lf 2105537) (lf 936853183077679166) (lf 2105537) (lf 2105537)) (lf 1035940071326973976))) (node (node (node (lf 73735) (lf 9150593952646429409308) (lf 73735) (lf 73735)) (node (lf 99517816152213) (lf 8412724220483030745172) (lf 99517816152213) (lf 99517816152213)) (node (lf 69825498701903) (lf 7453367393773962166294) (lf 69825498701903) (lf 69825498701903)) (lf 3350935)) (node (node (lf 117110136348821) (lf 9371954890327439704108) (lf 117110136348821) (lf 117110136348821)) (node (lf 141300197744825) (lf 1103486373450989606) (lf 141300197744825) (lf 141300197744825)) (node (lf 1071983720075411622) (lf 936856485370658884) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3449251)) (node (node (lf 1826971) (lf 136351656640566) (lf 1826971) (lf 1826971)) (node (lf 1613961) (lf 101164197412872) (lf 1613961) (lf 1613961)) (node (lf 7986667575) (lf 855777394668585002) (lf 7986667575) (lf 7986667575)) (lf 774704900767711256)) (node (node (lf 101166882259080) (lf 119861129461846) (lf 101166882259080) (lf 101166882259080)) (node (lf 14295916693) (lf 855760901994168332) (lf 14295916693) (lf 14295916693)) (lf 3260681) (lf 1117012562409111576))) (node (node (node (lf 1155085) (lf 7822239236948668891180) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 9372062999808240975958) (lf 101717107957927) (lf 101717107957927)) (node (lf 23623114846) (lf 909815095994433562) (lf 23623114846) (lf 23623114846)) (lf 3342663)) (node (node (lf 117659959222418) (lf 117659824472116) (lf 117659959222418) (lf 117659959222418)) (node (lf 13624713411) (lf 1103490773510832196) (lf 13624713411) (lf 13624713411)) (node (lf 827469) (lf 6494019616045590200356) (lf 827469) (lf 827469)) (lf 119852807421963)) (node (node (lf 11476983971) (lf 9150503894947532996662) (lf 11476983971) (lf 11476983971)) (node (lf 5436448781) (lf 7453151215494289850380) (lf 5436448781) (lf 5436448781)) (node (lf 25233924200) (lf 7674728336952530599984) (lf 25233924200) (lf 25233924200)) (lf 1116987273641295896)) (node (node (lf 3020201997) (lf 136354877866086) (lf 3020201997) (lf 3020201997)) (node (lf 16577650887) (lf 747685509006147604) (lf 16577650887) (lf 16577650887)) (lf 3211543) (lf 7822194192156302082076)))) (node (node (node (node (lf 1204357) (lf 116558702215196) (lf 1204357) (lf 1204357)) (node (lf 7449600047) (lf 9371972915721065496640) (lf 7449600047) (lf 7449600047)) (node (lf 1558297154224275530) (lf 7674755343157132083220) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162407)) (node (node (lf 3288473613) (lf 8265006130714777223212) (lf 3288473613) (lf 3288473613)) (node (lf 16711622837) (lf 134702523547656) (lf 16711622837) (lf 16711622837)) (node (lf 1859747) (lf 999889287967916068) (lf 1859747) (lf 1859747)) (lf 3440987)) (node (node (lf 156132597514252) (lf 7896161325630509187124) (lf 156132597514252) (lf 156132597514252)) (node (lf 14295867589) (lf 7674539163777948139528) (lf 14295867589) (lf 14295867589)) (node (lf 811059) (lf 7453277330577507614758) (lf 811059) (lf 811059)) (lf 13690830855)) (node (node (lf 15369412773) (lf 9371954895824997842998) (lf 15369412773) (lf 15369412773)) (node (lf 7449862223) (lf 101165808320524) (lf 7449862223) (lf 7449862223)) (node (lf 1153061708850118846) (lf 111063023288394) (lf 1153061708850118846) (lf 1153061708850118846)) (lf 15301640216))) (node (node (node (lf 4630814725) (lf 9371864809538799108124) (lf 4630814725) (lf 4630814725)) (node (lf 12282388643) (lf 9150621000632472748108) (lf 12282388643) (lf 12282388643)) (node (lf 14832853149) (lf 7453250300183650320406) (lf 14832853149) (lf 14832853149)) (lf 3391797)) (node (node (lf 7748434236364146507923) (lf 9371900847131911159852) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1432213954964668462) (lf 134702926397502) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 57731273252903) (lf 107764488863812) (lf 57731273252903) (lf 57731273252903)) (lf 3285391)) (node (node (lf 6936696433977169445004) (lf 9371954894725486215220) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 14430036163) (lf 828753600028393480) (lf 14430036163) (lf 14430036163)) (node (lf 2007253) (lf 936839988938145830) (lf 2007253) (lf 2007253)) (lf 1144026463994478599)) (node (node (lf 12416508069) (lf 119860458373196) (lf 12416508069) (lf 12416508069)) (node (lf 14698602707) (lf 8191120057635816423436) (lf 14698602707) (lf 14698602707)) (node (lf 3195139) (lf 999907975907491910) (lf 3195139) (lf 3195139)) (lf 1026937269984591896))) (node (node (node (lf 1122313) (lf 98967589650476) (lf 1122313) (lf 1122313)) (node (lf 9002857885867424759972) (lf 9150621005030519259220) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12913153249393756520526) (lf 8191246163922941165590) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 3506497)) (node (node (lf 954862087519248530) (lf 9372062976718496792620) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 141300197695649) (lf 1103490771766001706) (lf 141300197695649) (lf 141300197695649)) (node (lf 66527500755045) (lf 999907979665588294) (lf 66527500755045) (lf 66527500755045)) (lf 3187075)) (node (node (lf 999903581619568790) (lf 7896071254737473241142) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 99739700883462732043010058) (lf 8781559980984648679432) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712130743) (lf 7674755355251759988778) (lf 16712130743) (lf 16712130743)) (lf 981870486713761816)) (node (node (lf 1342097980609806346) (lf 136353804124246) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 1761367) (lf 891789699013197836) (lf 1761367) (lf 1761367)) (lf 3195149) (lf 1117015860944044056))) (node (node (node (lf 81000834017446539126980612) (lf 8412535047308448284716) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 101717107859607) (lf 9150612001129799385178) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305041) (lf 7453232287984164061210) (lf 15101305041) (lf 15101305041)) (lf 3178833)) (node (node (lf 153933305790472) (lf 126455917625396) (lf 153933305790472) (lf 153933305790472)) (node (lf 15235342531) (lf 1103512764549021776) (lf 15235342531) (lf 15235342531)) (node (lf 13503584176538181550126) (lf 7674638258362913259556) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 954848888546885643)) (node (node (lf 15235113123) (lf 8265096208204882935862) (lf 15235113123) (lf 15235113123)) (node (lf 121509793849485) (lf 8781316788803793485836) (lf 121509793849485) (lf 121509793849485)) (node (lf 2105589) (lf 8191291214212866113584) (lf 2105589) (lf 2105589)) (lf 981883680853491736)) (node (node (lf 103915460059277) (lf 8265060184905422045248) (lf 103915460059277) (lf 103915460059277)) (node (lf 122609976533143) (lf 882793497827508244) (lf 122609976533143) (lf 122609976533143)) (lf 3326231) (lf 8412490002516081475612)))) (node (node (node (node (lf 1597587) (lf 136349911810076) (lf 1597587) (lf 1597587)) (node (lf 11215908654132681342992) (lf 8412670172889455689804) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12765570287405265141786) (lf 101165808402454) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3309863)) (node (node (lf 5436219409) (lf 9371810775139363586092) (lf 5436219409) (lf 5436219409)) (node (lf 12953559213) (lf 1103490769752735756) (lf 12953559213) (lf 12953559213)) (node (lf 7047258181) (lf 909818394931970086) (lf 7047258181) (lf 7047258181)) (lf 3408225)) (node (node (lf 88521223397517) (lf 9150539922645040398388) (lf 88521223397517) (lf 88521223397517)) (node (lf 14295801989) (lf 891800696276959240) (lf 14295801989) (lf 14295801989)) (node (lf 2007267) (lf 909828290939273254) (lf 2007267) (lf 2007267)) (lf 14630469643)) (node (node (lf 125906229436549) (lf 9372062982216054931510) (lf 125906229436549) (lf 125906229436549)) (node (lf 15101206733) (lf 999887087602483212) (lf 15101206733) (lf 15101206733)) (node (lf 17249067257) (lf 7305793463174249873470) (lf 17249067257) (lf 17249067257)) (lf 981890277923356696))) (node (node (node (lf 13221568645) (lf 9150539909450900865052) (lf 13221568645) (lf 13221568645)) (node (lf 29140480991253) (lf 8265105231896812109908) (lf 29140480991253) (lf 29140480991253)) (node (lf 14832804045) (lf 7674638250666331865110) (lf 14832804045) (lf 14832804045)) (lf 3359031)) (node (node (lf 46732801155093) (lf 9150548925446248644652) (lf 46732801155093) (lf 46732801155093)) (node (lf 17114325175) (lf 134704134357072) (lf 17114325175) (lf 17114325175)) (node (lf 108203214782563297027211302) (lf 122058140024926) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3359091)) (node (node (lf 8117414155484147122316) (lf 105565330604086) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14027382981) (lf 7453250292487068925960) (lf 14027382981) (lf 14027382981)) (node (lf 8121147495) (lf 7453277332776530870314) (lf 8121147495) (lf 8121147495)) (lf 1144030862041055243)) (node (node (lf 12416589989) (lf 136353133035596) (lf 12416589989) (lf 12416589989)) (node (lf 14698569875) (lf 7674638245168773726220) (lf 14698569875) (lf 14698569875)) (lf 3326211) (lf 981902372551442456))) (node (node (node (lf 1188959098322862084) (lf 7896017206044386557996) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 9002857885867424645268) (lf 8486484176279750525014) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 17114603743) (lf 909809595080851478) (lf 17114603743) (lf 17114603743)) (lf 3195205)) (node (node (lf 47832447000599) (lf 8043600170231632674868) (lf 47832447000599) (lf 47832447000599)) (node (lf 9445602264933595545760) (lf 134702926594110) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040878283) (lf 111061412675658) (lf 16040878283) (lf 16040878283)) (lf 3383707)) (node (node (lf 2617548835) (lf 8486367065097252634678) (lf 2617548835) (lf 2617548835)) (node (lf 14698504387) (lf 6051198665889813790732) (lf 14698504387) (lf 14698504387)) (node (lf 16577781975) (lf 8191291210914331230250) (lf 16577781975) (lf 16577781975)) (lf 810742494416699416)) (node (node (lf 26941055131685) (lf 136354072559706) (lf 26941055131685) (lf 26941055131685)) (node (lf 12618104422856248672278) (lf 909804097522712588) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162383) (lf 1144039658134208536))) (node (node (node (lf 112711552966797) (lf 116559775957036) (lf 112711552966797) (lf 112711552966797)) (node (lf 7010591510958326464662) (lf 9372063002007264231514) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101206689) (lf 8781415875692177211418) (lf 15101206689) (lf 15101206689)) (lf 3375445)) (node (node (lf 10404368996933625331722) (lf 8043645206227906461748) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 1613893) (lf 6493884492663606050824) (lf 1613893) (lf 1613893)) (node (lf 17114718439) (lf 7453340379872779288612) (lf 17114718439) (lf 17114718439)) (lf 819749693805658123)) (node (node (lf 55528894275589) (lf 9371900852629469298742) (lf 55528894275589) (lf 55528894275589)) (node (lf 936861435992506508) (lf 7305586270103599759372) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007229) (lf 936853188446388286) (lf 2007229) (lf 2007229)) (lf 12214255640)) (node (node (lf 846773498580123812) (lf 7896161332227578953792) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1761493) (lf 999887088139354132) (lf 1761493) (lf 1761493)) (lf 3195163) (lf 7527082315773431414812))))))
set_option maxRecDepth 524288 in
private def p23148 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x265e0eb86270d8e186c723464d986e2cfc5da8ca90292009c6ac859b0136084c654805300d2265c23f8d571d823b4a15ac2c3056a19260a48d58856b029c109805300d23aac15a86490c9a1b1c34c85f10bce039422880929d57084c22a84531d89265e1098eab1d8a115422489969d57114c22389969cf334ac6b38c871a962d445e5820900d239e214acef1052a39c663b8c81171e31ec029821300ce39c214acef11dd201a4777806904260a5469f8c3d02c6029c754c1031d3b3a740eb429584263aa41618eab01363b8c7798e4f195203c40a48c0b128e10bc21583bf076e0ec423c812d01ae0a542084eab80d22c3c15880a71d56040a754c2e300a601a477980a71d522cfc5da8ca90136009c23a815d021e03fc30086c70b9a017a77ac3b708593aa6109805300d23aa2779c21300a601a461b8b811ce3391c0f08e7103a9166e27d85a10b353bc67788c7704c6306a778c0691dda3bbe68b8d1318622e9c10580a703c2040c0ea8e9d9d3a180a776c0690426098c61e8b0f186e2e0473cc09b02c6078473c4ee9990a35f47708ee91a3d3bae34c864c9dc7084c02982b11dc6391a774c21300a601a46a28c43014e3aa672381031d52187a773c5790b020b72772c2131c8e0adc771c61b0d8e1922171c4ed0a5610bc4a342db85c615ec16d4ee19a3e3b7e1318c429dbb08a41604edb889a22e276cc3a106f917f636b85fc9daf007c193461d8c3a075a76ac053034d3b4e04f838b012517962f280929d63014c75845d58baa01da403c807055a204a768c15f03493b3e1a285109d9b098c723405b81e2016a717c6650b91177e0498e2f0bbd19ce04986730bc13b2e1078e469d93199c339c6d90ce5395e02780930bbe1b5c2e4805f000a3922334c0931cae038a2f1c0930bbe178c36b86c70b9219a476483309d8b01a47624ec9800e017a763c2631c9d3b1605382631cfd1ae604985e70d321ae427b45e98bd2024a761c0931d83177c36b85c900bd3afe740867a9d7b0f6c73f4ebb8bbe024a75cc1dd0439392672481a69d673acc04946c18db61b0428d4eb5809e3ad275bc04f00c53ad6015805a9cbf013c016805c9c9f013c72f86990c3e069400780051c9d397e02785d10bea397a759c5e50c971adc3254eb1814e01ac13180fd1d4239643004eaf8d3218aa140c15105013ab60348eac8cc31b1c330466f8c9e19ba756c2b101fa3aae3268ea98d3218122eac5d501253a9e2f080929ca3024c72880fc9d4b3a5c1644ea39d021762750c0a701c13a7e2238a8483a301ac0e84e9d8d6e18a22eec67d0c9e177274dc62b0d32176a74cc1fb1ce53a5e36686549d2b0eac71e45c38b861a12749cdf508dd3a4629e856a8d2b1b6c34a46cd8d9e1b32747c5e701251a3e34786a50dc91a0636d86809d1b38cc1204e8b8a8e11342c64e8984520b7271ac63d0cb61b542b646dd8dbe1b7471a4e87918e114c45f461d812618743124e858dae188a319c0930c66391a741c6c70c353a0636385cc9cff01440498e5701c939f60f181d29cb738cc2b545d79cb6175a73dc1df1cf3074c73bc6251cb7396c10e4e758db2175a739c0430101083610685b49cc301ac02981631cc2074c738c6191cdf1b6431246338c66186a736c0531cc117562ef86d70ba939ae04b81e9043939a601c80809ccf178c0494e658d8e19a2731c61f0d3219b22dec5bd043939860b181a68b6b024c2ef85b50c5a087272fc05b0006038272ec5d71cb71b643174e598d8e17c272bc5f10c671b1c2f145bd8b7a18ca72ac1291c8517b636b85ec9c9b393430b4e538dae185a2ffc6d90bfd199636b86649ca317fc30ec6d90bc117ce2f986b70c39393e070805b0bda393636b85c88bd71b642f54e4b8b7a187a724c61f012616f42f34e4782c60692722c21b012618b436b85de9c8701040404e419b9a15a26e8c53d1ba119162d084fd0b2d17162e286449c7f05c40b985309c7b0f1c342856d0b87170c3694e3b8a7a38d42e3c5c70db938e61148e378b5e144271ac53d0b1938ce36586378db618da718c6cb0ad938a629c8e288b8f171c364856c9c5f16d433b839c9c5b0ea41e34e2b854a160a714c23104b1389e05c82429c4b14cc2d385748c7318e42374e238a32090a710c53d0ad9387e0b680229c3b11bc1d486a11c371a0c1e34e1988de385e35185c30cae0b1a70ac5490b19384e328863f8dbe18fa31cc6810db61a7a2e0c639058e170432a4e118dba1b7c31a4e0f845a090a706c4350b05382e06f82688d871b0c28d4e098c161a0e36786828d271a4c36f86069c0f15442cb45fb8b8617ea702c6df0d25190e2e0864304d1380e33f86898dbe1a22700c6cf0c7137fe2a78dfd81be0f7a6fdc2a10b0537e621a835d06f937de2368df58d9a1b3c35044a98a6a12a26f9c59f0ae937c62a482ad04cd37be1d483c49bdb15e42c0843902ba051c16e4deb85e60d826f4c0a901a5379e10e86170dae18b26f2c29f0b05378e35b85f282db05ac0b685309bc3094c06d4ddf81520352241c43b070911ee241847b0b053776177837106c106360cf818d0045376e2218dd9854e160a6ebc4430b0537560b781da8d531b6c3544dd38876160a6e8c56b1b9f162c6e6c6c91b971b7c36e4dc98a8215b26e3c5430ad937161d983b50045370e0b781b29b83111c6dfc3ad082d) (q (ReplayFast.packedGroup 6 0x18e6958d131a2e08440318ba703c2025c73b81d480c734ac6898d1700b609840318b39193e31dc14a8699828a30c2159ce8100bd018e6958d170566018a2edc2110bb5175603385d48d1b014c72442b584220ad2342c0531dc919f61098ec48ce311046f64663841e398232fc0471bc1017e027805e80c3013c030405d809e017207ec06901f9069602981a480ef019c03b40ff80d203fa081c06902050cce02a833280e7019c039435980da0d62198c05506610cd602a8334820301a408041a980a606a20d5c0530355039602880e481c70144071435780da0d5a03ac06700e9075e03581d683ab01ac0ea465b8d9e1b0a32cc6cf0d55193e367868c8c131b6c30445b98d8e16e2324c6c70d65185636386148c7b1b5c75d45b38dae16ca317c6d70ce118b632d86588c57196c31e460f8cb6183a312c6a50d45188e35286848c1b1a94306461f8d7a1ab22dfc6df0b7d186e32786ba8c2f193c34d46138c9e19f2302c64f0cc5180e34c86b48b6f1b642db45e18db2197a2e6c6d90c25146e362851a8b7f1afc28d40158b7e00522ddc5bb002916e62dc80148b6f16dc00a45b38b660052158c211056115d60298eca895f029c070c05101c112b62998df2895714d4255425b8a72096a12ec53904b90f5629a84ae84bf14d425642598a6e0f5212bc53904b1094e29c825e827314e412b40938a6615d202dc05b01260514663409380b6180c02d80930271069e24a80228127069c02d86050126327a128c04101a6390c129825103fd024e0b1805300d6082c0eb86250db217842e68bfb015203bc0a98b210136024c66e839307e2334a2e6c20b00d6058c0eb86270d8e17340298b21013600a402f4605828a016a0d3c05b034e180e0a28cae834f016c15981a70273051465441378272160409b45f586a214420d3c145034d17c605080a9056a179e5ce811117f5176e03581d70c561a642ed82b5000601ca0d3c16300d6082c0eb8cbb02c6069c0ef81c31929069e31286d90c5e189c363861b00a6082c0d385e7013e336c66f8347096e334a2f3c20b04390ad60358e9d01f90ace0a28c9e80b7016c1598d2b1ace352c6438069041235f40e182b519fe36b404f81df1b5239841a384b71b490ad60b18209038639ec67f42b38566320468b8d3f187a01a405380530426058c13181d7043e189c31286c70db217c432380e5056e114c65781491ae90ace10581d305660ad461b8bb504c6114467981c31a89114604b805302be07a46f381a4856b082c0358163056a2e040eb86250db218bc0f0809704390ad6131816300d6014c10589968567082c6898c31174e01ac028809703c2075431286d90bc2024c64f81491a663b4c1c98d31068e34b20e9c20b00c6074c63d8c3704c632a46a282b3013e0d446ab42b3814e01a402982b50c3e185c34c86d70bce17d4302862d01260394159810f01fe114432442b580a6070c7688cf283a7082c15a8c1b04c6058c03580531c8e186c363862703a6077c63981c319090ad60b1806b00a6082c0eb86270c4a18ac36386d90d32186c3178605056a027c766816300a6082c62d8c5f068e069c25b8c52856b014c1058e4704c6308c15a82b39d7239a20d6c05304c63a82031cc7700c6027c1a88d3080c730c40538d1300d6082c031810f01fa180c35b862903ae058467681c31a3d018e1058e690656077473b405b835a016c6958d67190e352c5a88c4b00a6082403481630136018c0788cc70566304a031c09b02c60824029806300d2172436b86231cf90ace0948e55029207746d581d30c4a1b642f0862f1da6086c5a38da8843f01a4754405b835a087c68b8d13167231dc618806b014e016c08180fd0566327a300c58508d10ace087806b04160cac1598475829234ca159c6250db2191c2f082b2865701ac0eb81d502c207747398cec80b7026c035820b0c02180c36386b70b9a18a40eb81d5000a077464f804f1caa016c6034295814e026c027806b04160a5408182e31a66052464f42e385c639fc07284550bea3bac15b42e388a6114475982b6852b013c03586010c061b1c35b85f10c523a840ea80f103ba327c72a8c06843f06b40298213043e098c60d8c3d161e30dc034816303ae189c31286c70db217342f0829518ba052461142b580d2043c09480fd014a2f9a14ac09b01263b4c1c98c5b18a60cfc627802d00bd087e1098053043e2c546408c7b1836026c03581631c8e393c637861b01e21b1c5f686271caa07740e9421f8426014c0348eab042634fc61b8b3f15b2026c6548e4f1a8a03c460581290082020c0a482e3056a057423c847f0902160c1be825107a6036a0d6ce79052a06b423a8d171a262ce45d3820b00d6026c01381e103aa189431586d90d32178431786470bb601cc0878c9f056634cc10f82c30655087e105821e8567026c027820b01263b4c22a8d3105662d1e161864d88fe057223ac2631dda306a0d6ce791ce239e414a8069035a345c6898b3918622e9c105804f0136029c01381e103aa189c312862b0d8e1b6434c85f10c8e176c07282b1056e01cc22982c3021e327c699832b88ea05720d6c06900a6084c3268b471a7e30f45de8163014e025401381d70c4e189436386d90b7217c430d85e1002a03940d6809305ce0cac1eb84b1067a35c2326c21300a601a43268eab82c6) (ReplayFast.packedGroup 6 0x29c0158d17187912be196804103ce176c04e832b02c6023402d84af198e2af466d813503ae189c72c8615035a308c0548cfb1a2f04cc2834cfb80823a6404080d3192a077411e802b030112be0b18e55025207740fe81d10c4e3964741857504c2051425786bf1dc235f235fc2d502ba0d3423d44af9b5206b462d432d83ce176c19584af011602340a38bfb005202940a88c231bc2058c02985ed1ca616cc0718e6d05ce0f5c19684b10d7d30f661e8151184530f60b1805300c230f42e484b10bda16cc07182e707ae0cb435fc33d19a512be0f385db0656058c04684af17f600a435f44af83ce176c257832a85b30b641698582895f051404684af0052058c35fcd1703ad12be60984af17cd176e02d85db00b633ec35f4e7b83fa04cc7344d5b8cb61a5c20b4b2180b6179e2f38b2084a30984128421b9afa058c10d46bf86561afc02d4b5796a21acc58346bf8d7e2d5c65d46bf8d7e071459046bf828a07145a88b0f095f098c25741e783ce1afc6ad4e738756105a6adc1e71a8a079c1958e731ab6016a73cc3f101dd356e6a58d5b18f5357672681a49ab7084c7638c3700d2014c0df8cf31ab6057c75a85c91ca618f476a84b51aba054c6ac838b0a0a355a73bc231027139ce0f3805b167e39c60e28d449cc7009c1b6805d06f73a8c03a421b84362f120f3c32b06f6079a730c5030b05392670982c486f7083c0b1837b03ad086e10d8c0e83cf016c67d81e699230e5c1c58c910a0a322a67dccfb028e2c82723c48d095133ee0a385e68be313ec27545e7838a32ea0f3c05b03ce176e58a8347838a32120f3c32b02c6016c1a38b570bce17c45a881e70bb517c610780730382071467d45e780de083c0b1810f0bce2c84663803b03ae189c72c8615035a308c2f881c101a6325411e803103ca06025abc20f02c639247308475841e058c0eb86271d0605140e283f79dc215d21a3cb5708ea2c84195805b1cc2083c0b1806b00a60ad475881d70142189c7378e831d4e391c0e285751cda098436c80ef068e0fdc7314e47838a310a23acb57065611d45a88eb11c8d11d65ab832b08ea2f2c7588dec88eb2d5c195805b038a11d40948d979afa058c15a80a5181d2d5e02d832b041e058c03580531b2e2d440eb86271cde396475381ad161e054c5aa838b072e2d4c2828b569b2f365c0e28bc49b2f043c107816300d6014c73481dd03a239bc7538d971cc307146be4d9782c6083c0878e6903ba07443138e830072020c74c8e6106f2083c0e28cfb1b2e3614251803700c5398673081531cc707146ca838b1b2539862ba81c51dbd393e1118e689c932d440eb86271cb206b4723c145161d11d6195820f02c6016c23a8bcb1be7075c3138e59035a37b60a28b8088eb083c0b18e6903ba07443138e59028a07146be81ad18850cae23a832a8a0f141c2c14d35804e017223ac147193d0cae63b8d13189e2ce41958ba7012a009c02d805d193e34ac1088095009e01a42e4863d1bce34c42828d35072e11d26f3c38b08e935c616182d505620514770432b8656327a69fc43f0b050cae69f8c4f16720cac0948c07005235c46f0c5c900c1362e0df8cec9ae331dc0528d538bfa03f269fc10f0657016c6898c4f065634b60a38d2a86572ce474c8ced005608441958d178c4e3a040304c4f989e347a031c16103a2018c0c14c8181aa036c056813898bf0ba41984c4f838a016a61ec20f0cc639b40ee8e4b01021744012806098631234276407383ca01ca5dec36d00e92d1e5e884b717bd1ab612086370ca60b121bdc6ad0c4d04d609a837b01050b3e167858283a715ec288405b80b6074c0a38cae932f0f6c07241d380b6074c35fc14719511af6203829a83c713b424684970341074e35e81d30136078c35f46df85d2334a0b6c16d03411b6e02f8e4d0ae91a962408582869b14e4299829a852b16fc31a41d38d7a081c0e98b21052a023c04f8cdb069a0d1c6668cdf19a60ba425b86a51cd91b666cb84b71b151b5e0b1806b1b26365c1a48d8b096e0e2434646cf85d20cca363c55b0b291b161d285108d870e842884295852a32540e18cba852b058c10381df052912be2ba85f3095d1afe0b1820705291af60e98c9e8d5b3a0475b46ab86f202122dec5bd0ba101ce018816100e63a6c0e846a38c5a0b1a32fc38d0739114610381df02c20a5673b81d083a7051c02d40638c2a189a02dc05b00c6074c69f8d6702c6084414a421b82221aca0e9c1d30d5907b6312846c83a7016c03186a303a62ed40a2827f186e098404b820908a22cfc72780f11816009c35d815f19e607b4013809704360b0c32f810f0bae01ca32fc15d0812197a10dc027012e086c159863088a308240e1845119e509463138e830ae9074e031805b04c21aac0e9806300b61a8c63d8b3f1952082404d814504a11aee0d286b79c96174402f425180d2098413f8c37014e393c0788c0b025205246ac8251003e08e414485610ac60cf46a983931d79191e0eb8e6f0c8d0a5613082948d6b00a402f41d380c6016c13086ab03a61ab6031805b04c21ab465446b3814a0ad2356c16304120a520e9c06300b609840e986ab9ace34fc34dc2110d350a1e74181a484ff09fc294828683a71a8c6a5814503a51a9673183328d47018c104805b04c21a6e0b182958aea075630c8e6f03ad))) (q (ReplayFast.packedGroup 6 0x264019836d00ed016602d808b00b2344c6548d451ce22cfc16a806300e62b6404e80951aae2ed472a812903fa11ec0ae4073835a39c459f8063026a2ed4013818100e6051c6a54073842601ca0c0c15f037e33ca09ace55028e07ec0a28d4b19e630dc109815f005601ce13186ba80c739c459f8c0b01e206b202cc08b00b612bc03981e7013a016404a821b19b62e7465d820f02c6014c0c08041026a2af410781bf19be325468b8081010607741bc8063094633320c0cc6f05b22fec0c08151198d0606052806b056a075c08780bb0c4e3a6430a85b9192a06040ee8081008a0d1436f8ccc8437086c12882b1178a0ade1698e55025201040fe81fb02ba320429b847a85632d5c128c2b1171e09441688bec85630b540b182b104a237b4053847f02ba051c08782b51795094610781631caa04a40ee81fd03a2094435f42b182c6051423f815d028e043c3318be70d66312a10dcbdb1b262bcc16a814518b603c460b8e55025207f40ae84790d49079e590821b03ce321210fc12f0b05086e02d8b5303cf051402d85e7043612bc02d81e7038a2c3c05381470292087a10dc05b0bce12bc02d821b169a0d2423a421b84360ac405281470292071410fc20f02c62d445aa826303ae087c31386291cb2192c0728453056d079e0a38b4d0382079c094834685630714587421b838a2c1a039c07318de01cc10d84af0116016c15882e302aa083c0b1806b19ba337c2828ce1072e12d434642e3811612bc10d807305c60cb40ab80a9041e058c0298cc719ba0cac1c981d719a6189c741857504c239e2171c07300b6022c257821b0562054c1718cc6834f125c0d342e382c6083c0eb86290c96189c72c8c23014e098c072821f056e0f5c20984730c010ac610780530562055403582e31976399c74081bf192a191e015805e85630cb415880a902a6331c0b1805306561a6c13080ef07e218ce319838b072636c2319cdbb071236ca158c16300a6086466381570656111415843f7803e02b4057833d0982131429842b182c6083c0eb86290c96189c72c8cdb18460e240538263043e039415882b70a8e0eb41ee82c90c5a1a42196c2d9065a054416c820f02c6075c3138e8102a61ad40b18053068a3052196c05302c60b640a882d9198e0cac0a982e399b60e2c66e42d9984603c45fd4073895e016c0398147028a05246438c1b191a3244107805300d6098c31942d181e20cb2039c14700b6022c257821b0c8e0b441fb8073028a05246be820f02c6014c0358ee11b2a0b8c6214073841e05140a482d908fe0574087812900e50b660b1805306560b6462e83970a0a318216cc163041e075c3138e830dad0b46107816305a20b621fbc05b011612bc10d8647028e2ce4107816300a601ac0a2814907ee36a46d5838b1d1e3abc0e881dd1caa2f2c0df81e519fd0fde107816300a60cac0eb86271d061b5c36c42d985aa0fdc6be42d385a60b5472a8129008207ec0418c81087e14dc16c46478c8e2d5e0a28c0e8c8f2d5c0a382d502c605140a48647014a03c462582b508fe043c0ae4647841e058c029806b18262f9c3238c1885c7029c1714c159826306460a83930655303e6078c4296732ce46be4c0f81e2303a5abc14716ad01ce0df807296af2ce460980f1028a312a59cc20f02c6014c19581d70c4e3a0c36b814502921b6662d838b18b91b5e13185748cc7029c07882b51825086e10d8b208c9b11042c14475841e058c36c81d583aa39b210dc4af00b61b5c10d8475162a083c0b1805300d6051c0a2814916a22c3c5aa8647814e098c171c2e3043d11d6257805b0382079c0948147068f11d4331421b82c6086c58a8347021e051c5ab43478c9a2d3210dc3470436043c0e281471b2d086e0e2864702ba051c10d8039073e020a323c2d11c9e086a1fbc6471ae1079e0e281c103ce0fdc0a3866287ef083c0b181d70c4e051474183f68cc7083c5e58cff1b5a00c40f280630cc6128c25b8da1068636920f3c1c50076070473d8c810a6e079a36bc05b095e2ce436b8b4c980f13ec28446d780b612bc59c820f0dad2d4e0e28b1496732ce40b18053038a051c0a48b5115562d52039cbcb00e633fa59ccb53038a364a257c4af193d2b4613882790d330bdc17a8530895f313c59c8ad10116016c61e809d012a34c45d38699095e301a61ecc3d1a3d17a60358211065617a4009866f066130f602d808b189e2ce434c8c07009e30f45d38c8b1a6219340878d2d042201cc6c5464d85aa1932645cc4f1672016c02781471a56362c0b08de7065530f616a8ad11caa04a40a381fd03f605240ae8d2b08f633b46998d3102c22aae1c5832a8d3303c434c461d80d6084472845f3854a04e2195c06b042218720f3c03b038a070473d8e550252088c640815d010611ec18b80e188760df2045c05b0656079c046808b195231ec0708cf3037e3512070c14701c1176e7268ed481c3057c6a580e1035b051461b40e184c606b42f981a48117079c195805b0bb6027404a808b155631bc6458b8f01c22fb4257c0411caa04a409a81fd08f60b640ae40e1828e321c070832d828a306a070c263014615d42f980e08117079c2ed8095011a0cac0458b9d065a058c6f9432d828e2f2a045c1e70bb60274045832b00b60cb4257814719b632ec0208135157a05440df8c23192a) (q (ReplayFast.packedGroup 6 0x167c7864f45855a33327a1c01f003603627a0c07f0b7316e42b74f3f9bca24f2122c22d0489322e2998c8a9d4b3a942b64f3d817e3a5279dc22504093ce62a482ad0b1516e622186cb0da61a0431285b89e570e8c2d68f2a9e6f0bec17784a89e6b0c642454f338ada3cc636586370d023c2a6becd7d078d3cbe746856e9e5b17047074f27873e121234dc69b1e4d07c60e681f1039528f6225844d14793cae112850e9e53134c3654f27875639f2792c3bb0a6129962298a649e47027c2ef4f2185923a5c2b54f1787523c5a78fce050d393c7605e8e949c7b0ea471e4df59bea15ba78dc0c11c593c6611182049e2f030471ec5411c793c5618d83849da33b446e346b1844e1ac2789c19307a93c460c984aa9dbf3b7c1e54f0f868a133a786c5510b313c2e71183c69e1314f42a188e68b9f02742e74ee380623b8a741c4351d050ebe29b83ae866b0e5419a4bbd81322ef220fc3ad083d1b162d686c49cc702647314db9888636e260cc5af18313c1e1568e149e0316947804e9d8b423a72703c59f1c0d3c1602181a09e07170c6e44f0185763aba77fc52f05092a4e23080da94af152c2a08547152528de52b8301146d3bf60af821303493b561d884289c8314f472085888d6316bc28746af806e128c18345cd887a0a9c56c408d82ce06ca003c389096e12840af84d90d621abc32485cd0cca394c33d83331daa001c046818309e60e7277dc045010118562ec861503053be621f82589def148428e83fa9de7047c0414ef187560f122e3c5c70b113bbe30c81a48baf175c7714eed89f2133a775c5a10b293ba61ed80e288fb11dc23e4ee58ac60a2223ec47d0b053b8e0f480768c2f16b4242445788ae185c2fb4ee182be069276fc6870c56091a736c52f0a520fea107c20f1cd91b7636e8e909daf07a42da4ed38a86396c7074ed18d9618dc7074dd78a72375a269c637048d133e2698525099d141e28381cc9d9b350c0f08d609d97170c6f74ec78b42160a1eec5190a2a0f726fdc53d0b1137b61ae84e69b7b16bc6fd4db980fe0e121abc2ed06ad36de1838d3b8bc2172a147c557051e37b2356c22d0d5934e65f980f1183d34be6db8d391a5e12cc69d4db79b7a36dc25a8db89b7b12dc25d8dbc987b30f434e46e58aa638920f6c1ed0dc93b161568e15058a3b0631686e698870a9c6214ebf8c6e090a6ebc2a51bad3af621b8582895b15442564e0387523aec7018dfe9d7702fc71645cf8b9e19ac198800700b9139627184e509953ae670982c69d6f14ac297817885670acc33d46758cc219d275ac49309953ace1ba8eb185de0d82757c55d0b2d3aae05380e49d530ee4753c2fb0a613a8e02483d3064d3a86196856e907b056c747480390063a843ac80bf10793a8605d80c10f6d200e3bc8803017a2472704c4190d271a4c08b407180e2382274ec4fd1d3715642ca4de58a7e15a21d7c3af1b2b158c29845b18b623792289c5130a2a3652747c43d090935c62ae82bb1ae13a0e1ae83828917122c2544e7f846a032412e4e7d8896105a738c2a700fe080a72cc3110642008a704c11b1c120f22728c0171dad393615682c69c6b154c6f64e1b831e094a2edc5db00bd382e33f868907bd37ce05e8e2c8c8b15643224ded8b56024a6f3cdcb0b15378628d86230789198e22086629b67110c1c04db189ea162a6d6c4f90a1536ae71a82429b5308b405d82429b4b2f3c0f28d029b430eac1e34d978a9e382a6cac3c71b17090c6bec62b0d0d35c62d2859898d735c46354d578a86355a6b8cbf502222e62321c6430dc5355e134856d0b8a1b526a5c65b0dc5306614f8c189a8b16041724d3389f6143a698c55b0b3134b602280849a5718dc0f782469a2f05d40bb8530981f37042238c0e866b12ec19a4d13886a036a1fac06d072218f217ac3f505ea0cf267bc09b013a33da67dc1f3010933b62a2858a99c307c466fc16903b5234e27888d28dbb1b743644cdb9b860722666c32d1b8d331e013836700e9327e20a83569923011c06c4c8d898e06ca645c5a90b0503f605380fc98df3afc1ce466980a219a2630c5a30b290746103816103be0742627c231054a095a625ce010ca9310e221807f028130f66e58588984711347458c1b88de18943724c1984460b9260bc18f0271305621c858281b70edc21440d781b6005c06b4c13863212a2607c6950d3e11ba5f3c53317cd302e03f820497db064c1694be78b4e160a5edc44b08dd2efe3658e20883f114c20f4bb587521a041e24b9d876209625abc56307f52d562b1828296a716bc114850a967311342374b21845a0ab41344b078462096a56cc5ad0b051b7e24684e68db310d41ae84268daf11c46fa856c8d7f123435dc31d09511ad62bd85088d67112c20d46a580d201b410d869b87561a4670d86968cc716bc2c1464b831e0972300c601048518a606682588c4f124424780228c0314542b645e7873211b22dcc3c505fe0e14257c39908e111ee1d8842688eb14d42c14473874614221a3c56d065b3a5c163432b819e0972171c0c102310b6627d859685a7123425542d184460b72158c06900ce045a128c6cd0ad9086e1d5841c83fb014c3368e651c96399c0058ed483cf10d421641ad808a020a0c0ce750ccd04d604e809501362efa045c02d0136017a039c49309cd018e01c808280b7) (ReplayFast.packedGroup 6 0x51409d401385e60cf2006c1fd06660034009868ca10f0d740f350858862116c2145083815203ba840c0bf1d7d41fe04d85bd00bd3c0e7818deea0fb1284746507b870e0e7283cc04b034141de1d285ad0a1141d60cb82d2a0e7033c6274d4b9a961632838c43f070941be2b0906d89261332835c2b905b541a61af8426a0cf13d4358506586a2073a6d6c5af045236b2722c09f07163912831c29f044e16bc1705061809640827e8c4451fa20b1a765cecb1c412c5e04d809f162d087e098821e8b770bac01b85ba9d87013c76142ed871e0bb4198505f83b605dc273505d891a13a282dc4fb0a15416627d84e89dab10cc76a5057854214dc3264fc788de0aac7e350558da60aac3128599088a11ba321c5470c863a2a829c2ad18453dc61648f7108e1198e15086629d273a4c6e4505186aa139a827c0c11c1d4136116903aa09713d42e350498866160a823c5af044e142a2e7c3890b9d18ce2228632a00701fc8014ed9887e3b62822c5a70d853b8e04b8ee2a00310dc8005043844a063c0e74c178546305a820c4a91f4e396281fc2a30b0540f6196856aa07702ec6d54e158896385226ac4e91baa135281cc283036e0a22792cdcf1e49123e2478315095140de13f81b5095640d62968525050540ce0d78178a063053c216502f8536072a816c87309e6259a80bc491031612aa53ac04901b128fe5338a3f14e93f4e15688d894af158c7e943c994ae0f220cfc19f202d34e669c8b1aa05713e42745029855a21a2813cdcf1b29400608490009b2b0edc6ca502599c213a2811c04b09512ef60198bbca0430bbc011501f8146038a319c3910c65407617c836085030a041424ead84223ab280bc2a5202d0416082813b028a02da590c54916413fd624684ed02d240527cdc2311b29256e4ac844b12b529367fa8f9b1499406e0838428a02f06348089016a03315846e78530a017402c4d75017818a095a792c5631e4940560ed84eca02703140115011846608d40114dcf846e373a355c0450d55403e1f983e70a61373e11c802294c314f46e745898b1215144f745c78a7a171a51fc44d14c128f651e8a3e94f729ec2c44ee5887a2b626d9c4451c812a1e0aa846902a63b9253dcf391292112c4a3458f8b1e33b453d844b150d291e03f8db2928b0ab44a24a3f947e114c52347bf8f7e1f2c22987c08fa31f4422387c8a01b1594298500b855a253a804c0ed16ad02b605680af0a61387605f8e1ca00f324409f5005829204ea801c443070540061df8428879314fc536423f847e0f226fec4531bf93ffe7e085689b6314f43708db09ffb0ab41624ea987723aa417e4ffb87560ea45034dfd875a37f27fcc6e31e713fde15686a38d463ce2432c4f110c93fd61d583ad14853fce27888c69fe313bc4514fef89de242a756c0a51d5922ae27788aa9db30c5c76c431386260962347c54701be3c1c34783de9fdb1a047bf4feb874238e2744c5af1d11094674582510dc50a560be822d05293fa60c381950045196e11685490cb53f9e2ee839a8c9f055474e420d813e083228dc54f045a146a20cc3ad0c9e106214ac54f052a3dda7f2c22d017e090a7f1cc1b0b1930f661e846e9db7112c76d4fe19e0e38447bb47bf889611343df4c4b858e312c1214fdf8c6e17e2327c64f07bd3f7614b84ac9fb714440e083528d331a6419e4fd9827604f47ebc04101b1382e1d48e0a9b9f373c2b64fd5816603ba19bc3b9066e0bf27bfc69f0dc23dfa7e9c3b90a613dfe2a3844d1efd3f461558f0c9bff0eb42238dfe9f9f10dc5f34fcd9cb212a27c3c0bf1f0d3f2e2218be69f930cec7ac4fc7888a16626fbcdf70ad93f160cc83d49f8711347014fc18a7a150c29f899c92673f04499844712553f06226844b12453efe0a3813a9e7f3a4479f4fbd8a8615044ab4e27874e14647134fbb88a637ea7dcc44d1c813ede18e848a9c4f389c12c4fb581f6107234bce6906a5193e32786969f03167c7c04e339c66091a7a4c44b1e913ece1568e8a9f6302ec7b24faf9b82211a533c4530896299a449c897112a37044494fad9cd20e127d5c45314c53ea6749856c9f4f12440c484aa9f4b14f429f8a389f4701041c24fa1808e09627cfcdf71d211ab615686ac9f3b08641644f9b875229827a8cf510ad13e6605f83c69eff16247bf846c9f2f08943624f95874236e27c9c0bf1e653e4627a850c9b17362c1e54f8f889a16227c6c22d0a9a16fa6bec3a91afa383a7b3c5611ecd3e2e0be8e8d9d1a371a7c1c5a71f053e26037811a9f0f362c75d4f85874214227c1c5570522024a7c0c5510b293dfe1cc84f50a113df61cc84f50a1d022602180889ef708642864f7982fa3dde11682409d4f0be47534f758b4e14227b9c0930372142a6d8cdb10a113dc610c8f6f873214427b6c04301053d8e1168f629ed708940ff4de589ae37927b4c0c11e653d9e0d884d09e67144c7994f65855a3cb27b1c17b04813d860e7806304093d7e10c8ea49c47388c1e44f5d844a144270ec44d1c393d6e1808dee9eb3157c26546a38d461b9a7abc53d0a8a2a32746c22d1d193d5637a82e30e353d4e06086a49ea31b2c34a8dc09e9f090c116894a9e330a7c78c4f299e5215b27a6c0c7004538ce719856e9e97114c20b4f49889a2972192c43f064a18a2128c53d04a13d1e146827e9e1b)))) (q (q (ReplayFast.packedGroup 6 0xd140b842b589e2200a0b8c00302e23b74288426f98d22fca0b8c5af0581000e263800305e6004c26f8321056a15dc2bc85af0b5a140c280817101da0bd41fc8e3f191905c626384df00260fa40b8826f0ce905c626384df002632340b886749153114445484f113d922a6278885d93561fbe156894a8e9f26b4156894c8ceb0fbc1f2853088a321ec814888c87d3131c00982f307d205240a180db1bd61d3c5aa84510cea05c4118831b070a05740e780791e090fa6263801305e61fbc228867507d2073c0218b1b194a32d465e8cbf172e01ac108838b21311fbe263874f869216ea33ac06508a119a6530875a8b7702340e742b5898e000c00983ff098e000c00982b50b7600640d9828b01da08c45aa45bb898e000c179801309be0ad480885bb191a023400e90d90be6035412d461da01627ca2f7cdc7133516ee29c83e51f350c8625584a9064202340db85ba856b131c001801307d20ad21bbc4ef11510ad600182f3098e004c1eb82b51bd60e847f590ad0d8606d40dc81bb06820fbc1f283f106ee323400c801d1c7e036456f8ad515c62a8c54b8aa715ca0844035809d014603c41c5866886ef2d542918dcf0bca0ddc03d82a90b0517961c2804d0886035a2ddc0ed08a3373c5aa42b5856a089476742b5898e000c00983b705661b6404382b51d9d0fd61fa84510fde02fc3f24451817602f442e43f58ece1d3c060875e856b131c0018013076e0acc17981b5037208a40dd82b5191a0fbc2018e3f02ba2ad215ac3b7056603b45aa8dcf0682035c02642b3886e406a0ebc5a12141000e2638003067a074617b84ec82e714141128085010204d6221837c81cb00b465d82b31979009659d908b1601000e26390db0af616bc2d685030a0213b4296852502e606cc13080ed16aa40e40de81ff056a000c0128c2b01ca0d0468240e58056017c2e48e8501ca07441a08d5081cb0d046b64025967e2c3c09a8b3080070bdc296852b07ae000c01280e5026a0d0459e413587ae058409a8aab1d5617bc73781d1168a08440eb413582860d0458e40e58c3a2c2a012c06d0056009404e838700be3b0c2e98613073a0d8c1b380e5040e082c5d88d2d1a9103960728d2d1a7a08446b240e5975e08445dd4025804a026c09a8d6f19623954022814321950096015805f01ca114401282111ad103962e485ed161a30e40a4814f1d56319a012c02b00be1724742816103ad000e1eb83f519ee009400183411a0d000e0368387000500960128cef041633c2012c207042233d2001c04f0bca3b0c2ef8de3004a000c0138363010a03945bc43f580da2cac5948b0916662cbc1038051070e027c2ef85b506c634b457e42b587ae0fa415a806d07ea16ec5958b3516522c245998207072201441b28f228b7701b401682b319ee343c5868d010722084476143f5806e19d41598b0d02c20fd404d8cb1187e050c2dd8c8287eb013c02f84510b9235dc6b4821107e92c360368d411abe353404d839104163b0a159c09d056641ea33ac037161a2d0c5a084a3070e0d9433a4b0d82c218742dd8aab0286356458c4aab96262c5c228461d961a437458842b59a1a32540a1815d021e187401b8aab167e2c3c5a88b1502c2029c15a4aab809e30ac02f8aab0b9230dc63d85ed1d5530ae04d809d1ae52aae0b084511ae62aac6b3461d966231cc6858cf3185633fc67b804f0716187264acc95195232bc6acd09708a134366ba8d591a1a36ec86ec09f08a1436e26384ed0a5a05cc0d980ed16aa43660dc8ece8b7701b402880a71d56378c2dd4a37946e2a3286bc019010543561f880f1154d41ee1b2907a9caf085472b50d38bba0e72868c55320db13e4836401180220cc2867c8e110ea05f44c950cda0be13aa348c3ab0d22105a3acc2ad12911d4e3ac84ef0ea5432e05b80229fdb0ea47f683c4a193138c1c050c7875602f41e34f0784521b12772c5391dc9367e6cf8f06a18b16847c2461d814e1872601c1e503c2300a861c2250a1543060138e2f21113b36294852d09952f0e0788c0c95ff3b345e14afda1822bf40ef8afea18307840f28b2aa17f08a42d785f4a17b0a7c1684eb58ab213f475a50bb8af63d7285cc2a3031e07fa85bc4610d8d42d622286d8a16715dc28850b182be06a2857c5431cb63dda856c2250d8540f61638e971bc90de6332865c835b0de40d64f8d89123e3272fc09d1cbd20fe2a1903c900b20fc05f8804a15713bc53447d18f7e1f443ec509589f64252854c2931d11193629b82a70c99429e0568022a14b169414f82bb05a1079e0f390a3829e109a792cf25004542862ad84670b31427e14d81c6a13b156427f84cca1370edc80e5099826a009c76150978136425a117c22f0485425e04f8b229963027465850498a6e412284acf81212705547035091889637ea33ac2eb06b219d4183508f80720212815c493205531a66348b96815f02ac0578428a11b110412c4e77851639da070c3a301c136de27c80729af735ec25b8d1898fb01ac0348c7c86d300b417583691b6e4222845c1e506d221f2844c09500bd3b0614681b1038d0f8628c83e09b3f3b047264c69822231a230ac03103d218547714d29803a034a071c0a701c5345e05380fe8827104c7584cfd9a2e076a675c06b00d22e22346c68d096e33f42518d9e8d1b33ac2518d2883fb) (q (ReplayFast.packedGroup 6 0x2002215c5ad08763c9a038c301075202f403842d1853e16bc168442788ca2cc42158427029a149c2ce4b318af2002a597c463056501ce27f8072965b02c411d4b2b874a1042594c48d18252c761ae81e7077e035402480411d0509ae06f826a9517037c54542679c26099a58cc3b70db108fe340823f0d812c5e1c4839c962b121c295908681ef014402780f69627069c2764b118a5a08e411b8fcc961f169c8614b0d87620d740f34b0b86320f52584d0a302192c0600c801d01a92bf627d8f0095f71af407740618946018469d830895ab0e4464f4aab853e4122546c04101052a2e05d80f31fbe383a539c579045214420c6c3bf077a063252fc539202214c252dc44b1879286e27984ef1189284e51684f3118d26b62378f1f082d260e51f8a8a923300840ed491386ba17c2455c46902aa1912451c5ad1ba520062d68c148f83064479d477d9b6e40ac6f584e48ebb41047d386271cb23f12371cf771c223ce2367c5af044e144235bc2a7027519f6151818f1ced19b610082050b02432232cc01f0036034a325c64b107602ec48c464b817a02fc4004483873e120a2f2ca5f089a29ca27bc5270a5e0a0a264c539207d12fe27a905c87bf157c1ef89d086570a9419543df87be13dc25f853b0a4e1e5406f8dc90d921b4c34485fb1bfa276c2f2831d13c6132430dc4ef1371179684680b901e5163e27789e289870d7c27343df938a12fc26183df13c614942c744c387be157c53182d302f613dc0cb8e8d12490f7e29d8e310abe13c44e2868107be27447ad84c913710f7e2af853b0a520f7c45d87c114b60a9c79e8e950bca24921efc4bf0abe388427b85590a520f7c22987d11186130c153892d0d0238b42f2c0b90c950f7e1d486c90d1214ec1ef80df0f29176e71082ad0daa298431684f51ef60b122c7c4a905fe3b2a27bc5610a76149429384f70b1e264c18e908d04be02e4067817b1e5223822c7c5610b1e13bc4b4458f89ee15842af89830a4e3cd41d08317211a36e46e480b9019e1b2c47090cf09a513de2b0855f130612fc29289770752388436586810d2a13dc4b484c91b6e26341aa8f4a89ef0ea41e282ff060212a44c944c98a4e041c84344c3845a42043658dc8897f15644f4448786ba13b2217c77f0f3a0ab43c543e985420b82190c0452041021e1b9808684f70dd469641e3805a03920ead0b100561ada0d4c3890d9d05ce13181a482e30fc4009402582c60752006c4c3099214c2005c5950a4a139a000c00b16e200940058b71000202741904001801a2db4000834915f50006000817303c62d82000c00d16da05cc5b0834116ea2dac000802d16ee3b0c035806d03522d8a007c02d1d85003613d8b5d00162dc41c4817316c2003c0a18149028e2bec5ad8b7316d202741ed867c8017002c1a88afa80172dd4005809b16ca05c42828b768017002c0b98b61068a2db425b800d03c7084c0f18b688003085400043338926138c266400b80160fa45b941a989c62dba0b9cb5d0352050c0a4814715f62d6c5b98b6900d22d9c0dc81b716ca2d7c04d820b005605cc19943e987260d145b6433396e20d145b683931d850c865ae81a915f509ce04e817387163b0a0b8c17116ea05cc5b08215096a09cc5ac8b5d0292051c5b98b690b0e098c0d586210c3613da13dcb5904e705145ae4171872a0e340b88b6c82e7078c0b9827300d22d6c0a18b5c84e72bec5b4821716ce2d740dc81b702922d945af8b73013600ac1cb8ec283c7051c5ae41d1898e0cf20d4c00f02e706f45b3400f801e0d245b6400f801e05145ac400f96c22dd425b834f16d60ba40a48b7307260ccc3368e4b0cd6378c0078263028e2da2007c1a9001e265a0b8c34516e1039604e805e800312d40008e56804b0e2c5b9800b82922d72000c0010016176a001c4c700060cf400981d08007101c20183e5098e000c0a8815502e20ffc15f82b904e609ec0a68147055613d419481a306820d241a28e4701ca00940b381b50a2242cc2bc857b0cea121c26f837d02e60bd471480b903c60ad61fc89ec83c70ad437086e30cb20fa47ab84bf14c22a320b9c17b02e6080c7b6813b0172078c31b8321056a1b8c37386590c5a10bc2778f570eb910be530824712250c86190824706ff13bc48a41e38ca61b2c37082b50642078c1638a1a83c737942b6893d0a2629620b9c1e31e0a005c02390071a7205ca15ac58b0a7a163a0b9c5e506fe200a012c00302aa05340b8827b01ca0d241398025039d039621780db09be15f46ca4025800605c415f84c70682391c1a2834902a20ffc15c827304f605340a382ab09ea0ca40d1850302e6005c11282b50cea121c26f80250be604d407280b91a721d961bf86698eda13cc3d640e581ca17961bf87790f6e3ccc3ee40e59a7201042f2866901ca0fa47ab858b0dc61b9c32c862d0ebb12fc1638a128cd30c841fcc4f111550c8649d8a551e662a42012c321160e010401243e98d0213c427788a11b42228a1bfc4f109de1d92190c0d7009a34e4037827d064219a4072860902350c863be875d0fc63da43de42b58a7215fc2be8fd901ae2a8413ec2b507e905ce001827304f609f40a38173156a14c20b9c00304e6051c26f822502e60092072c6e11b62163a012c37f01ca2d345968025169503960728cb685eb089485c417189f6) (ReplayFast.packedGroup 6 0x190e06f86428b6310e42d84cbb8876132262bc44318ad313e4558e9c97831a4c20e45f1989e17c21b2c3ad1f190d5e20a8356840f081c1b383651781081e6c2836d178905061038d10827f050409f4caf82f632ba658c63709420902657cf9d16e907f60a581fc995305347df4ca59602097264fc17b044a2dd22e1cdc70b86431a2cac5250b29109e27d835d084d244e27d835d20be244a64ac4fb0b42166c2ca8527029a10a2606c5391c55116e27d845b181a166c293814d2109320e27d8f8098e714b41198c6983b6416224fc4a5093e3cba247cef105fe123a630c4fb0b4214746154c5d89f630ae61582d898af0a9c03f9003027e0d547da44d589261352070c35501c12d2e0d88b4a98a70e645f24c4fa0be407467e45f18be2302c82c4c4389f6168400584e702aa149416c4c3d844a236261bc55d1d5e30ae0aa859480e73ad46f58072982b0ef48348022981b116c6304c0b892a0d82601c4fb16a52f9670b84708283050c0a04bc38196404a5ddc07f08862ece6218143027d2ec617483048b9f378c2e74b9d88662e725d7c2c70716027c1058b8f8b6a13cc2ef4b798a5e09625bbc22d1f0d2dd61538c0a96e70aac2cd4b71819e0a948468b6f8a5e095a5b6cded0a561b625b5c44d1d252da654184ef146126de27789b6910f26ec279888696cf13c44454b5b857e075a499c1551d360b02496c5770a112496499892512590de62d7850a860f0db401982e903520de418345dd80ce01b45c7439b8a822d6a1c3c38706ce0e6c2ee80769693371412c4a5794ae3c9219cc3391d990e3e1c78c530722315a1c7c393071e3172080c5ff020128061d68a00877b0efc1de8022926f151452d482197862d220c0c2a31c35016e5a8818100b518f6034863c8b7b026c2de808a900f201c4104925926e114c4924a859f562a125afc5371a7d2d766e38dcd1e712a4e01d90a6807f00fc1934a3598060002516c1490b3125760a5813692a701ac0338bb286af0d5c76482ec91db10ec1d1875a91b3168482d48d18516313a40fc5290a5a13323adc3811df60df21bbc377146a13cc468437789e20dda38bc4f10cdb13bc43e45d583b2125c819426583b2125c0bc4009854e0024203881f0806002420389e704ca101c00485d50cda2fb453b466d8012099420385d50af6184627790ad14591756308866d01820f0400482a7080e15ec38b86870d0218ac34f8e0f129e158c5ed85d5057e2d7238bc66d0c2203046d0466d8012101c1ff89ca8c2b1514225858c8c0313bc51645d588de2f6c222859913e514564f584ef137d099e13382c68a1f2574277895280130ffc004422f8236082c7718e5d1cd5002620188d90c22002479989c48013184446c83ff045e0a9c7998009102d08be1ff861111b20a7c3ad4031934213bc4d5400980120b2475286530a2a3afa004c57b043200c400482470c76025e3128f6f08e10026300820b0942025c2b68515048618ec306862502360ac4237847107160dbc59d80090c29025e36586d30c1218dc312811b045e11c41b786148063180410582190af607742b78e330d961b4c0bd86090c4a046c237847100de00c404b839907160dbc2ea87170cda143a350c78d0cab13bc3cb461185460a7c20182650af623cc47488f10c22195435082c708de2f6c15584451a6223ea308c2a304ca23c446c86831b420ffc47645b38d3e194c7e382c6830716cc308818291b30ffc46c491f903602ec3ca48d985460a9c46c86cd0ff923661538b66900b0b1c74b8e908f1703ac05b477b848e1dde47d882101822732325c64b0f6a03043bb46cd8d9a2d9c3b946cd817602f44764601858e194c32a86370d9a18023adcf33134513962728805017a02ec48f44e58f761d6c060877a88b3372c6764265880e09942b18459067636dc272902a88b323645498459088a1e2c5af89bf1f4a15b4369862508de26e2549c265076e160406d814b16ae0d1485d48d98af642b2409c3a30a211e2e2c0857b152509962c0857b15260ffc15382a3053e099235ec4f5161d09962c08b6304ca26c449f854911d2204c116878b2076101c4d742658582099435e88fb0ffa23b446c82ad01ae05743b980bd17e92d7641089cd1ed227ca35ec0d716ce1af40ae8bf284cb0b04202829b04ca23644a1894f16ce3cca132c26511f63d1447c426581ae08b45b38be5181a09941568b5d13e52d9e5b38817017e1d425b3c0c101761e3a108c213042234425afcbed16bd2d9613682c095271184549855b029a16625afc3ff054e0a8c20384ef16bd2d8e1f6814b01b5217642e89ec96c313ec85b4b5f91ea271c40e8f6913d52d766d588fa96132c2421640b5816a04325adc5430a7a262a53fca3f14fd05ce109817296b3151c7c7464f8c9e19121abc38f06ad2aae2d78aaa96a30e2462f42d98b420b62189c43f06252d3614690a49697124c84e4b45812a34d25a1c02721110f262b383c888f710cc23d4a8d82522a322f4c06719d516266fd8588871b01542f4420d871a08325a0c5391f350f2629e83c8967f169c7c2445788ae407a2ddc5bb03992cf60238e1e9677025c76b4b358a4e3bfa35cc5870d7112466fa846e891f11b420b839906aa04d2192c323091e12a42958491211a0c947a646b1854e2f9a2f3c5e70d612cce18c8f12966302f471e48018a6e))) (q (q (ReplayFast.packedGroup 6 0x29e478e88509cbb37441fc4e5989e2235a44dcfc109ae15b436a862d058a226a19dc2930582057419d818f032e22a465a4da1915232926b5c42f194909be13788068677022409c8c0d1b760cec6404ca58582322e0ae8cb48677019429681cf039606cc19d852916df3894208433b86763d64542c50506a5022620480888e9f353c6b581e1179d095e42e874f0c39094e1608da0816b069c27c900c8113094c0cb818f05262a1412b808906a20d241a78b6f0af23f6a044c3ff046a03bc297815d1a72329477c8b9d016a0222542c25305260ffc0c38cf5085a0436841810d08d22a12044c2c1085e0222584c2251ec1094e09c823304a62c241128f6119ea0d6c76c4b0984a60f4409c823301a239fc5848139046614e40e381db1cc238f2584cdd5205606ca3a9c43b191502260448c6b0ea50fae1f5856485cb1e8c3ee87df0bb61e1a14ec01f08660d7c5844293853a0a4c29c82e4885b0d7c21642e58b5e08a417285829caf3a7c53c4d3b9a760b6a544c35b09d929461a781cc94972a442778a3a92ef25dc5288e15149529f61a783848bcb179453e844714d929fe2f28a88947f3f042b64983947e260c53f844714dd20864108c409c972e0c61c81e1187d135627c84d4889f113c60c4e459d0e235a5b7cb6f04b1364672284b5096e3642722cd1d0966349a71ec1a709d138ce02486689c63007c00d80d4990332041294e2b8052009c0004e1f8a5a0bf270dc13904ae011c6ef4dbb9b76094a70bc3a308be185a4abc9551f7a20242b480c10d961a044aa8e2d12ad384e009837c9c2313bc4a04c578172315a4ffcffb13fd189e06680c70c4d25ee6dc9021148d25de4bb897b12fe18544ba4dfd841639126fac5a11bad16ee1a885ba899316842644dd3832e0f525ddc5a10c99041607780b102092d861538bba8b4716845b042bf8b460afa2eec0690bb90c4e1d983128bc701542f14b1d886a2c72030c02b00c130c62a1904c961b10d4586419f833e30c26e6c3171f2936ee0248c809b6301f43e048819bde22026d5c049064d36864548d829677019c59d4a0199ea3fa412943e181be0f846cb49ff940227fa62bc2ff18ad336e2bd81fe83f707ec04242df82a2051416f430980c6336a00ac0150c0a0c226cac5410a8626126c2c31d1e2535de3ef8787055a1e8a6bac31d07a935ce1a881cc9adf082483f4a858582055e0ae81568e9f135c3a746c79e922a12233c4670d8d35b627789709ad30a9c03c87c09acf3da44bc474f8e9e27c26b2c4d70f8529961a083fa930f14fc4c345e58bca112c5324d5f8a5a08cc11a8fcc9aa303dc4cd84d713391a5e1d083ff087e0c5c34b8ed89a9b08a42dd4cf3819e0a945b88257194b0c7c1879010978730c40ca8187178530c615285f304a6032c8084bc3854a2f0c80882568d730e5c35c4c0d84663292172cee7028e0b92598c86f09e225e24c3c5410a86261a101c20303fd2c4627a8d00943f40040cc48ed82920b6a409c361186119a605680d4859f065c73b41998332062401142cb85960b3a07bc0f720ea03dc33486c5074a1d7458885ad08120b4c0df81b501ce2cd413f814d028e055405b8e8f01ad1fe615488008cd319a435f80f68cd3159c20880f7050f1d7400f80171f4e14d42468f24843b0d2c7234005843a001414386308b331fe4279883484073db4101444f828e0b4207bcbaf01ed0afe2ae82bf08be166207bc0f708123534227881301ee3e5c45880f7087a16b4606866911da3e4c501c4f310c523b67c9890e902703dc2278d4d05ba204c4d58d5119e5204e2d68dd6889f353407b8f9705ba33fc6af88131ab2113c50f47f7906613cc3fb4813879216b440988ed04320d541ae8ea51405287e5988a6a9407285c501882b0f46282450680bd08a61a42458c8b109e6287a6acc89909e627e26a6c0f71f2e33fc6ac8d5f0e2e0f246a64d5f880603da6acc4d701ee3e5c16e8cff1135354629e8d4d8b5a3d7c4094d499d6e2d2261bc3a1087e3b6418b90ad0d2f004c34b838481ef03dc5d7c5a109f630da5c7c56d0daa18b4369862508de11c45d78ea491132dac4e940f79112278c44489ed171e1e5c39180f6971f0b744d5488989ae33fc4448b8f13e1350627787ae971f33fc26b83ff171d222626b8cff1392135c67f8d4111ee19f427888889a83135c7c987989a7f13bc51c489b89e2226a675c4f111a92e3e71086d30c4a279459c89d4889f14f475282190d8903de71086d30bf603dc36a862d0c4a14f423784711d4a0b1c227809f055e2e3a459c4f111650b7615c8b530b5e33ac14682291d1242f477382db05ba0a840a18149028a3d1c81a84f7035e37540018429202a40246ee8d3d04b219647f583609a7b159c5954a85950a29c269dc14504fd2cbe1db8b2e9a6b0d2c12c42dd8b5e074c16e442d876210cc58480ab085934c627c85089a1f102412c83ff086611a2686c5371b8a40625dacbb50dc1342e17f8dee99eb034467a44778b5a11dc28444738b5a11ca683c53d089637da682c5790a15340610c850a99e71f7c6798a5496631f7c52a8b3110a133fe2b081b120d933f61d0850c99ef13c444f410d81560432314c4410a5e373c18f862899eb03240114cf39f2624ea678c0ab01a933be10c8ffc9963112c1168e150dba32c43704ceb853a42a265ec2a71ed5) (ReplayFast.packedGroup 6 0x8940c7805b05260ccc018832d199a35b44cd433380fe0b040ae8333065a3a846668c930942266a196c32d1c410cce4d88e3b14c2111422584f516da269a086c293115204320cbc9e90eb226a2086c10d007e0a5c0cb8376865713e4194c4931f91065e0868293032e0ca41958fc1068d0ca67e0856d0daa18b41638d58832f0434149902b1b6e13e42498dd506663f24267853b065215b436486d50c7e1a24316819705cb0b1c1954197929633343d183e114110436149803f052e0e1c086861d05ca27ac0cb83b9080613c446644039cb2234c16386511b9618547f943b986ba3b645978410870f0a4c4548387007e0a4c08682e51f8215b436a862d058e3f042b686c91b9613c444f889710d638ec5308e15088a13d45b68894870f00fc149810d05ca3f044a5856d0d92372c6668a0f142e38ec5308e15088a13d45b68a0c85cb0a5c81584f9092637547e4881f19be0b92086c03f052e0a4c086837711521c5c4a58ccd1ab104361d0810d04bb10d41ae875a821b00fc14b810d05260e1c01f829716cd0436149810d11520e847e082c102ba0ee42b686d50c5a097453084f50a1a086444d8cca8773252c66689aa84bb0b1c67b410d852640ac6db84f909263e146ea835d1f9215ec40f8cdf021a09721c3ca8313322a4450a8a770896367a19cca1b14550cae27784f1111d0c1e18b907085cb0cac20842078d8e3b6c27788a4832f13c444e40f589de1eca05ac94304be3c0c30e4071861e33d202dc2a304090166282820706a500fe149805b05820a8c15285810af6016403880f5007e0e84361831b061a1d6c808825b1fd207040cb840f0169065e1d086b509ea0b0415182a51152065c201833910421e6c530879c832f0c5c208815d01d234e46b540f5832e12ac296825a807f03d40388e5100b60a8c172803f00420bbc50042e580b601c402c84d505460b940c38fe905fb418450042e584b608cc23c40f580b60a4c1528409194a016c151829320ea22a2040c2071fb501c6149805b054a0b042bd82a30b0213540408071081e374c05ac8a9191502061d086c3070a39a474c8081003211e2038c05b054a0a4c16082a309aa01646e980b5115215ec6d086c520ee0e9420184f5040e0d4c7ed80650376096c6c1901101ea0d7c17280711af10b9638b82e480e30b040388a370d1a27aa038cfc114c239ac6bd8070840f004c19e802105ee405205ac05900b6160417e405980b60a9402c825509aa0ee41e9805980b6095426a829305820a8c152853907aa02d4580830708d6103c3629077074a11e472181bb03b613d403284030692120c67885650cd2137c02c88a9070e0ddc6bf8a611af6081c51c43879b46340c6d78bcf1a9e00dc04c8da5070d0c1e02d82a5016a2c0412a83d509aa0a4c16082a30b0211e4734834906a20e140d988a91b0635fc38b815d19862e6464d8cc5096e0c1a05ac05b01a20954064824d09aa14e41ff85290abe103405a455f8af60d4428440b587fe0f3c05a4529839e072c0d38dc309da38f40098a8489ab016c2bd82a309f240ac6988dd51e1d0ee6580834f08f10ce62c0857b029603bc0a9801f016610a40a28f2706c10bf617e8259030e06546e242fd96f2096a044c941055a268202dc0891dca016a178c3bd0851016e0448bc300b6006c00f80211c7a076c60b818f044a0ce40d981c681eb14bc70f405b81122f0c044805b01ea008417b8c8d202a063c11281c681eb0bcc5e1405b8112016c22180f51bae14041c0813500f62f0c010801f05e240540c7897b0a0a2dd217ccbc3092a0bd648c8a8881eb022402d835b1785016e044805b01ea38942948525182e17cc0c3901481eb016c0448bc301ea305c297852d05fa0d3c82140f5811233cc20883b900b6008407a82f1202903d624a82fc80b7016c27182f480b702245e182ef16e214e407a85f31d4e016c01082ef0822154c2b882f884bf097c4ec42f99fb606cc2828d7280b714e426f8089178603d475385f3032e0a4c26a855f07ae008427182ef0366016c28285ba80b70d4c84781c109ea0b0402d82570e2e0be46bd8a8e80b70b044548da71b4636bc5e7874f00b513561778c0c81eb14a40448bc305de2dc400d80f5029e2dbc26a8351010a052428281cf049e04da26ac0f501122f0c17782931abe101c1a9908f09f22cbc5b8814f088a0d5427a8149026e02e4129825705f222c41fc869114f10be6530837681eb14a40448bc305de2dc417c801b01ea021428284d507f62dba26ac14512ba093c83240f58a5202245e182ef16e203d45b7425f928a269207ac529045602245e182ef16e20be400d84df06aa13d414983fb165e03740a2808512ba02e4127825f080e13541a9805701ea10bc3c2869b14c2355c3c440f584560ddc7e080f504ae29846ab8d5081eb15a436985fb01e9135629484d48d371eec3e7869b0fc51e163d087d90f0a2d743eb45e58bca29fa458c8b109de13c44504c0d8aaa3aa256cc35f05f929b627c90769403125480a4943939a268c156894288f306cc0e544778a4a405219dcdd5099d0a7614e8a0081130cec207833b011211dc0cb833b074a16b414982c10a722b646988479196a095c6604477874a16b429c8c0d1b76320403283530396323423b858280e329b442988d5147201c452c497792ee2962735ca6114aa)) (q (ReplayFast.packedGroup 6 0xfc01d82a500b200c433e88d11cee032c062818705e9016601d8df5007d00ee126803100760604145867d007e0324103403b830200fc29c807101020604169824d006239dc2c080710cfa00fc01d8b1d13d602e402c835509e239144638691116901c601f824d00620a2c33e8071160d060612680310cfa0602126c03f046b13ec862418f8b42301a0c0c697007f0604152818f0076093401f867d059e08d2126c181054a063c29c85a11d7a30f463984770be506060c78181007e3e0c0c78181007e19f414242359f060dda119c5a118b906d617e8022830309540c08235036a03540208233049a1f02119cc7304a9060612a818f030231ca0dac255046a08cc297818f036a0a741518c72836b3f7412a818f036a093c1268b09036a00ec12a824f05a60dda0dac03b04aa08cc0c7818103b60ddc0da881284ab3f7401d818f182e09520c7c2970516063a14bc297050b00ec12ad07506ed06d618a8dd2832b13a460584ea807700ec33e818f8062132427d82251a0904e623282b281a303c4000403ba0ea00ea02dca35180100ee02d803b015f193c67f803e80b30e843ad403b80b200ec09c805b015e0ffc064c0d1036a0be46ea8539032a08c40c38a570a5601c412a83b8815f016409c805b015e41cc34b40af80b200ec09c805b0ace14e4038808184aa228c2084071874206540c382311c52074c0da82f501ce2cd413f814d016d016609c805b010241cc01d8187031e06546e2838701a203dc02c86c5039a01c412a80c9053a0d447c880ae80e30d3c1e540598102016c09c818f00760e1c0688195030e07046708285019238f40388058850b10246e280f71c520f2c2c0834b0d6a13d423380ae8103016c09c803b070e0204068c195030e08c429c856314ae0a1424a80eb1fd1020601d8187032a03442b38411165616b4040438780760e1c09c805b01ee0f221e5ce290b022d221e4c1b50d8a0a4c839815d19810e1e01d83c904aa14e40ca81390462061c1c38a57092a14ac02d82311fd203ac05b814d16a90f2629c803b032a04e41188187070e295c24a852b1baa06d402d8bc30773158c1188e1b16aa05541fd8345000614321c3c03b036a159c362841085fb0ef456c40d19ca20bf4193403b8272016c01d80d107fe081e11885f31cee2c1c29c820707422c042b18581070e137c52b8e331f45081e1d086b481a300ec09c8e770af608c402d85f3186e00ec09c8e770b0208c402d85f3160e063c06883a10396390c53e40d18af6034410384df07420e1e2c08e430701081e2b38b2b0d69034658081db01ee4054274801309ea0e840d183c9017210cc17f85690da2187c36586810796271c1c388b2807704e402d8b07046200ec10380d10192069c1d74207827200ec2b18e770462016c2f98b07160238c40ed83b9040e12f426a852b1602076c27380ed16a9139e0aa8003201113561b084ea897b2d0484d9014877308c414042078b020edc1a38b6316a900ee09c805b160e00ec06480d1031e069c1188e770b0203dc1dc8021035e0a042938467040e0d842734467868e09fc216c15302963b521dcc13900b62c1c01d80c901a2063c11885f301ee008c0ed842d1c7a081e27a8409015f0ad472086c709e2081a01dc1391cee1604118805b0be62c1c5808e3103b636ac057803b0396119c1dc84e909d60d842958347206a052c0a9842888cf15ec19e8432815f016c09c8b07046217cc73b85670a7203540578b2b015238c458084bd08ce0a12261c361202912f67188dab0af61ad41fb8432815f34f409c8e770b02016c58382310be6035405780a9097a055413f44bd8272016c58382310be639dc718833d1b5615ec219c3530376144217ac1a705ea008a1dcc505039d0d1e0a681550851096e0d384c30045063e5d78139827200c429c8432827300c427d805b0a7231cc12d85f3027216041a380d1019238f40d384e7031e43141dc434789f612f48628346897b2c0427d8567097a4314199852518d112f622d8410886713ec21990c508ef0ccc2928cdf20b1119e1b08476886713ec2d088d919c211942ca9058870f122425e405b80b60e1c145803109f614e4862840389f60ccc1f0c52520b2139c1dcc1db00420d821c3c28b006210cc0c7c4651929016e14580310ace14e40c7805b08220d1e27d855b0b4617c2199c4fb0be1016e14580311bea244c02d89130c9e0cb44c384f10fd21d844418f1d10fd0cb627d85a108cd063e1458031021b13ec83b405b8f2e252c4e3881d0b862772018d07500623e5c02d4031852622a402d803f052e14e4018810d0546228c28a410d807e00c414b8b6713d500c602d803114da0434666899b207a2672086c05b14da00c4666894b129a135c40240318526016c2d6810d197600c2086c293135613c443d405b807e0a5c149810d031e089402d832d0c3a065c42e8333068e065c396872b12a2150c5c7434780de0ab471084ef12821b2c369807f0c1218944038bdb08de045c59c8947088a03ec689825e8667065c4d8806f006201fc4038e210da61894365860908de045c59c8bdb088a03ec12f89a71a2600c2196c03f052e0ccc4f3833313d20a4c199832d13510cce01f829706660434112818f00b60a4c16089af13e614540ee807f02ba253c39487270a920b1c5f28cab0ca208346f34333821a) (ReplayFast.packedGroup 6 0x150c11141fb83f6025c08a85ad05522d7a157c56b0d9618dc27888b70ff6219c827887883f7159c08a84f10536035c0fd41879022061c4bf41e7886a0d74706852103cd095627882ce844713c443c4205890e03140ec83bc80fb01f418d8e828347424412a8e7c8303053c843417f90ea2f6c43941159fd6025a062cded0db213d46d94097806202240bd84ef012e045406284d71d1a25b41e581a2822b13bc08a817f09ae0c220bfc115012e13bc04484d702f63a346d6896c822b13bc04b80c5811205ec8578940812f13bc46d809711fa031408a84d708060ab41fa4115818a13bc04b83c8818b3e5c111409789de025c26b8180812f13bc78388db0a8615ac278885b0da6189448684af0d9d022604b82d3011226ea04bc03105a6022410283fb018a025c07b89ab022a05fc2a0856b0da61b54312862d08ee27b20bfc08905a6274a08ac88913c503ee81d87a2818b0fec062808905a60afc4f640c587f603dc102817f08ce0b4c044853d0ad62074365860911ea274c07d80c50db903ee222845313ba3b5407d86a101760452062c2af0a7a15ac36486890d9618dc3048e4101120b4c39088f50d42031405d83dd1d4a046c123839516750fee0188433040a0fec04b82d3011236542b686d30daa1894316847708e112864c28251132511de01f89e288e3217416343fb87f610cc102847105a6025c3fc8089187a27b2238c2d3011211c44a543fb85a6022421982051b2a119c1fd856d0d921b4c36a8dcb0c4a18b440e8f691ace29045278fb3007e2952238cd950fde15b453085ad0daa13d4285862d19dd119e10284f31f2e022416987f71162218c78b88bc8867025c16980891056143c018890118621e8a102c03102fe119c5ad817f08660b4c044846708e2221c4f680f705a614f474886cb0c123c8410c820488e30224169881c88cf0cb4044809705a621742338ccd1335119e7a2808905a6252a219c08905a623d21fdc93511c6150c7d48ccd1e8a1114155859b127505fe169809713560226018817f01122ebc27789c0840b0024102806f023602ec350417f89de2054278808901ee025c16989a10d423a4436985fb0d9618dc304853d1d423a9415788eb0176091c07c811b02fe026c2eb43878182091c2528e2284fb13c443e41ff89264062044c09704fa13bc0ff84d701120e1c2a183fb08663d7c46c44338a8628cc39b8739171d100e488864f12290fee4fe864f13f50e1e4b681a38c9e25c2044c4d7012e00c42b383cb01120ab41fa822d09e221f41128387034637c4320863709423dda1fac90d1222094419589088113135c4fb89fb065627d40448250879725a44b6832b16d625920ffc4ef09e207fc1e589c11282150c2b586d50c5a3e7446c43cb812e223c61e89fc879323f446d890d0a8615ac41f86d30daa0ab4312862d007e24521dcc8e111ca0cac32788dd16d6239a13ec09704fa135c2778309861229b40868a388613135c536803113f624444b68f9720ee21f427a817d0dc50a76018810d127909f60ff84ef021a27020ffc0970b0a0b040188567053613bc0448d82812f0acc04b40cb83fe24d2062c8f50f2e40ec40e409780620b4c065809701ee031449d88511336150c116903b0fbd07fe3e9884d1b52264a062c53d012e03dc78382d3019600c42d782290a2207fc057c3990dad025e065809705a627b204bc0c501963c1c1698097145e02bc1698aab1456112c7cf8e410732419a057c09705a6032c45388330062243c74886cb0eca182405d8d2b0235025e04b8e910d92372c0628aab045216bc1698f07019600c4227828d03fe0a5c057892e83ff1f4c42689351862264a04bc2290b5e3c1c16980cb1d2213cc36980971195032e06584d709de060407b8dad0f5e20d4618896c830300c46d689108197060406581ff09de20dc3d98c3112e20a3422741ff81960b4c15a40cb9d221b246e580c509e213bc3368aab045216bc0188f07089e0a344dc8297019620c20c0c0c500623c1c1bf80311d221b2427782231b9616bc114890d15560a72062c1ff018a0a3407b803105a6113c0c041ff818a0a3407b82d303fe00c406b827c83ff00c406280f706123cfc365860909de1dd448387ff044602f47c48f18818b00c416980c516a613e40ff871710063b447998978818b08a42d780311e0e0b4c2888b53073213e40ff8f090ada1b4c31280c508e224d2184c2291d8109f64018c10830309f40c088b0844713c4277885a83ff088c14f8f19061207fa1cfc43b1c2d0e1e018909e86730ffc61b416d806205b218ac2170d710bf608786cc85f3043c32542cf90f21fec433904d0ee103163b284ef018a13c442d8c310fd90af612c804d1a910ace2d288d909f6089c15e85970b3614742328402815f0acc55589e3015e2772159c81d1ed2271a152c5370b610a764858297a1223df46834293867213c47f8428b85423af2142c0f11841095627a9050849f123475884ec849b14ac313908c840f0a8474441fb87ea30420c3c0c10303144c79885688197259c4858c310f55032641b84f30ff5031627784f110d902be2258490810321dc279896a80e310c4214400f8136003a02cc04303f500fe237844516e60b1a01dc39f06c100c601880af007500c601d828b00620a4c32285a109fa24ca01dc03b1f0600ec7ee80308077))))) (q (q (q (ReplayFast.packedGroup 6 0x23ea057c59b1c8e1194758400f801e03dc249902b1b6e13e432780af20da132c0b782f3019a04543be40cd8762097401181fb0682031c68740af801e13e42b380f7016a40ac15c80cf019a031c14d80af04b605bc11f40af8a76003c27c907701ee04541ef8db7205637ac2678dd5044a02bc28642b98a4e423427c902b06820ae4267400f99fe02d401884f92056159c00782b9099e3c3c1a1850d19c240ba15ccdd5044a0d2c286400f8c9e0b04195839b14da00c46db835509f240ac2b3829b1b0636740cb842f04be085c7a8823f02de3754112850d1ac635a41a28d8909f236741958a6d08822d24063908304b631241a888ab01be2d3c15c8711001d08fe27c902b099e3c3c1a4823f0a190c7e18f86c714d50d9619e835282d305a401881a086b713ec2d0835b06ca41642928c2a86cb119464a843719be02221adcc4309f60d8448c81948677113460d8b5883471b2c36486951b96068a19bc09f0b6a177c0ee8363211d00462f6866507b60e4c0088ee8863f1b1c72b42f19d4e0d8216dcbfd164603c461242b9872e0e546c741cf839e0a3422782f0846f0a3417842079cb6091a0e7cf07051e104411481cf051a0ae469d41cf851a073c18f823705720a34103828d05b6051403281af1b8a0c7c32c8149028610a4168828d206a06bc7f584c2863f0a34114831e846f019419481af04ae08da18fc671063d0ca61a78b48839f08a40e742578a4e095a0e7c2b9039d0c7e2bc8d44839f0a340e6828f08220a34168828d063e13dc0d78ee70612073a18fc28d028a0b6a18dc01d002e0682189cd1d0726348a126c31d049a12a211cc44719ad01e611c807885e31d7400b8fa716a608a47f5831305720b6c77381491c8e093c08582f0862713842719014857708a415d88ed1ae10c362468dec8613068483c8fa0859f214449d80c114a90ace1538fce83d3000451a81e918110abe15c80ed04fd0a76076814909ee2d5a140c659062508de1a78258830b08dc0c2425d819a0c7c84642578a5e0a020dacb9d019a031c0d381b484ab2ed45ac4185830a17520c0c1810db106462ae833280f30eec3c5404d80f20644032831f019a0132129c237035e0a0208ac3a1022a002c1128e71148e138c2864115874204520acc35b061a04d208ac00b093204542d6815909ae11cc0c78d3109ea20f422285c71aa223547c5829c82b3045401880b50016159c14d815b1981045601880b50ace1264129815909ae063c1ff8b0d05360954249902b09f2045466f8dd50692072a12ac4690582095c2f28d8082b3094c01880b50ace08d41ff8b0d1db215bc14d846906aa1b2c3648d9b0d2a1a24278815911263b6c2ed887484a7159c12980310822002c05a8567093208d426b832b165e095412b8fc10ada1b5431686c91b961b2c31b8977058a086428684f514c235443f08fe51279095626b80b512be41f44814253816a159c018829b093208d41294245888601ec78a423f99c2072a102c35b004502d601880b483f710dc8008c1483ef0d6c1868495066d05664608771119e21e46ff88c8816b3fac05a84d7001607dc159904709ea13e40ac9063055629844f841f79fd61c5a0c3c4a30489045619d84e881eb02a47ec40b59fd60acc05a85370cc6002a05ac00b022a411c27a80b5055637441bf80f509de3e4c511417f89e221fa08ac00b16a613d405a82ab1cb902d611485af05420564170400b8062002a04bcbab09762f5a005c0b5012e41f400540978016025c11a8097022a135c1d0893f129a13e4195850d07363d7a05ac097046a025c08a800b09ae02d40bf84d70742061c47488f709f20ca4286892504323b1447d418789ae41dc53684f5127a2d74481417f89ae0d741d08db7127a176c48140b591ca29b41dc400b812e02d40bf8187065a08140058097084e313c4c381fb047d002e08a8097084e061c1968c4f130e13ec2d0823f0ad61b4c31286cb0c6e07dc21f893f045a42bc24d86c1044a389c699839906e211b4222800a847f261c2b586c91292276c4e8836513c9081608a80b5012e109c0c3832d189e261c47988e903f715ac36986d50c4a18b401f4187873e117c0a3859a816b04540fd80b5040a061c4d8823f12a23b4c05d879c847f0454403883f1021061e29e8e910d921b4c6e58625047e09540c38a7a84ab3a4436986250d92372c3658637022a095412e8da917b61e7a12ec95b0921095640388271c2a202211fce910daa18b408a8197058e26a2102c8e911f63f4c4024187900a161c23740b5812e2c3408a856703f6025c0bf8223074201f46fc82ff016a08fc0c382050dba14ac85a423f8ace02d447d88ef0dba3b2c226891a84470d7421a83b71dea053c36c4187830e1ddc76941fb812e05fc2d690ac83ef15ac36486cb022a27fc0fb8957215e129424d823e83ef28147c6895483cf0e8c2d6843b06ba079c6fc8381008a07dc58a810b162505fe04b82350446095404b817f087e045411181fb0ad61b5431686cb0d2a18dc36484f104ba0abc18b8ed91c4e0d5416790af045a126c2df42cf90ea39f443942af859e215212ec3b10db2111422886dc82ff088c1578115044607ec2b586d50c5a1b4c31286cb0c6e025c278825d02fe0c24167904f1c9a2242184c7eb0fea1fcc3f282ad19610b3e726885884bb0e8412e42238a7a) (q (ReplayFast.packedGroup 6 0x17f40a48d23028a050c6178c7501c6029c3ca8447020501860308d2107822b341e983cf07a2346c1ff806306c6047c59b83491a3a34940c181a91b220e1409781c71cf63982097c3c100c234841e783d31a360ffc0318363023e2cdc1a483d11a4a34740c181a9081a04c42588b511fb616840b0812e83070ba43338e650bc219ec04fc6af19d2070468a809f162d04c61928f131f59047e01b8acd013a00b472f85cb0ba617843098bb1060a0c2c68e82e705d6347c69280130cbe128c6938ce907ee131459e406380c60f4c68d80611a4200dc1ff836b0f51018e0308d21006e103403187b10a8215b43658637006e10343d883d31a3602e4692803101ee1dd47238781030e1eb2031c3d306d6346a030c061079e0f441ff8c43025e40c423d406187a6346c08f83c1006e2b341a883d107fe0d142068b371c8e349468e82e900c233a409883611dda018c0b08ec709f623646c881f906b627ba0b0c047079e00dc566842d185e0f6c691814902aa346413f856502da3064217413186a22cdc01b83c107a6346c69283451a3a0ba40308ce91c8e0ffc1e883cf05f600841af812f006241640f88308825f00dc23487d11a45047e1b183c1006e0d441e98b371a3600b464c83451a3a2ec430285d3168a01745d1809b056e3452031c7c51aca1f1a028c5cb0bc22ec201bc0511746018c59b80371a4232640a481451a4630bc1a2834b1a3a0c4c68d83db066103f61a88b3680a3326407e8129180a018c02840fd80c62cdc02780371a4206b468d8c99028605240a3814518ea348c68c8c2f00d203c460282b7151a34541b183730136082c68f82eb072219cc56a4063873600de08f80fd006e32640a3814504fe04bc0318e69081e10245998031047e035c602412f9932051461780fd006e2cdc0788481180a2a3472a8cbb0812035a08fc0fd02c2347402a8037193205740a18149028e0b0c63a8d231a3201a408f8e691c9e07746fe8d14823f326407e8145185e051c0ae8037166e03c460282d11ca903f601b8c990252301402881611a3a00dc64c8129030630bc1a78d1b023e31d40978131021e401469183db16a2199c2ff80fc82c30d2401b8c9902c2301472a81dd166e0d0468d802d013a013c0a48d230716050c0a38c751a3201a40f18d15041616d20f1c1f3042209ca0b0cc9900a32cdc0788168806f00dc68d8341174632640a18c750292348c68e8183185e0f6c0f78d1f028e34640b080510132019c69281e31a32138c1c68d1083eb0d3c68d41ef86ce0d5a0f1cd271b220c520c1c145193101de04c90d300e900de5d18037166e0db404c8c9902c231bc0f1403d8c0a0dfa01bcba3006e00f467480771a4905a60a28c2e806f349401b8ba3038233a403bc36d00ee198435782e9057101de1b68033013217640f78076806f00c45d18c991a2a071c01b814318e900de1b68099193200dc1ce8161871605060a48d22806f0db401980990cf619e43308e75177a01dc087811103ba07846028d1101ae05a41e08499061500566928363010a077401b81c119f600546748d1106020c0c0b08182806f34540e3833703ea050200ac1c119f633a468880370946058400a439b86a234821cac1f303b50e0601880d686630ba4860833086ff174c5a1434389c6349a191c36d1fce2ef215cc3491a3909ee3568b110dc509be018891c84bb05ec169424f9652093c723425b8646391a11fc803022a1392101c61d022a21720f6c54d0a8a267a0f4c3ab1b921b2c34086951c5a315c6f741d3889a07b45ac4199884a0d8205bc52b0a5a02da0cbc3d314e9063633a869882df09ec1a9405b83d2016a0b3c0191a51033666f84aa819302fc2d980718c6e1a0403840af8d0218dc1c34071848614647cc40598532113a025cf3706c23cdc038821d0a6a0164286851109be169c25484ab09f2012c05781670366409c0b78410815f02bc10e80591c6e143479b85110b4e137c25484f9019203340c6829b14a1063625584a9009614442d38579031a297c1f584288193033410e80590a1a137c25584a900960bfc79b85110b4e15e427184f503a601c4057816f0062373c29a902702f6065c064416f843a016428684df0d75032629a84290a6211140a4853b019204f45f680848193080c0b785c7019105be11f84f302dd03260cc80c90ef50666433810b89e62452064c63b0c56188c36a856d019229ba066c21d00b2143479b84df02160664255405984520b4c02c814f1e6e287c066423f917e233445a825511ad05be51d8a31067628a20abc88b09e626fa066c22505a601642118ce10a6a00c415480cc81d31d7c279877481cf38ac02e40cd9cc24172064cdef1395016624684ab091a3cdc02c857b0b02033411f4059843a14d40b78e6114e608740b785031e6e34c482485351d7a01c406684f509520bfc02c8219015e3c440cc81bf02ae039c0a280a901d209bc63580c9104a208c41682551051032616286510b321164064423f8852065e1df819882df123481240cd8452109421082d3043a11d428484df03f202bc03884a905de00c4231815305fe13d40a4805902f60aa40cc81bf026e40dc05c80c7019a32d2038c21d0b5a142426f84a909563ac40258071086210940a1861680e311740388189077905ae0b58b2c819f338428540cd84be250c0cb82551dbe) (ReplayFast.packedGroup 6 0x26607b877f00623a343b9405d830e1b246e580af0f2e1e6c0b482d30a6a05043ce853d0106035424686bf1c8e02643c7831100ba1e4c813818b09ea162c155804b031f2fb47fa418b80ee1b7c2d782c10095061e0a0879d1d221e6a0b4c0af16521e5a057c03102821e743cd81691d221b4c31286cb0ee6061c3a880af0f1e038c1fe80d504462f6c3c941878f3605a40a0879d0ee613c43b08e910d961a0431b80e307fe1e3c0c182ff1f29060e71180b916c105a626b832b0f31058607b856e82830cb40b0814101061e5a0b0c0e7082105063cd80310ee6039c3c885410f1e0ea42b686cb0d023c6c7ad87510f1a045407b84f10ec201fc0f485b90f26116c06a41318a8215a43698625167104be311851a825b15047a8412b828e0a7204fc0b1013d04a632185190d1d047607b8e9082231af479c407780ee0b4a081c40702062c2a082c4f90aa6169c7b990d081ff14d424680cd0516093a06ac0d5020a0b4c0c9811081ab03544f180ff022304ac44240ff81aa2fb44f140d581aa26a42d7811d044e1b0c30d40d581fe03544e2803111e603dc08889e309e204bc44286cb0d5218dc09680af02f6206c12085170251044608880d5138a193c24589e905fe3b2c19589d08223044444284f10256278a088c0f713ca14fc2b586cb0d0218dc35480d5138a00c4479812d02f6091c12080c10a2e08ac40d812913c614d40c5819d1c8e123452b8110825b00c447980d5138a04b458583a113c604c4057881a82631a0431b8b611b7202e417f8e22825b26e4169858e81ab00c4479840d13ce035409689e3025e1b2c2698cff081a279c2788885044a05ec0988b750c3504c6112808907423b6419c850d09c6336a097c0f71bca3a444f2864f13d104b620689e701ee00c44798fb71aea27940bd853f040d035601888f301aa278c126891e81ab10344f3803111e603dc278888501aa15bc05d86cb0daa206c354862d001e279424484ef025232bc4dc412b89e62ca44dc4129894e13bc17f8f951371047e7b182d2823b13c444241119a162742082c9e30c3604147f589a90b4e00c44798949212a27a4088888502fa09ea088d09513d200c447985a70a66376c40d8fb10f29041608a89e68207169c18c8f35074200da07fcf8313cd025e04b8be281fb1394005880281d302ec42740e781aa103407380d5081a03a46c287dc81d3103406a803107fe1f1c20487d709de1ec418b8ed9014e0d5460787ce81cf1dbc27886bf0fb9035606a80f70d7e039c005879681cf1afc073800f0f2d039e35f879701aa03dc26b81151a81035606a86bf0f2d035606a856f07fe038c76c8b0d06aa1e4436586951b821e4a071c4ef0f1903562048794819f00c43b940c38eea030c169819301d1030e2778778814f3a0c1d88b9d008a421a051c14502a20b8204fc27101dd026681184aa8107123460986c5091a020c25483a500963ac40a3843102aa185a041c48d05a633842764077819e417203ad0831faa0412031ce0b1d75018601888dc80bb0eac0d140499d4241542b74045808202ac09080d28073063c6218ddd1c8d00de28881c109523f6c17b83648037008400d81a0805f052c0a98fd50851009e29f81ec802300bc59b80270022347c01b8345068234840228d1a805f0d24013cc99028a30bc68e80111a3e009c6028037007200bc1764039985e34741ed80391a45011672f809d0ba6184c83d403982923262017c66b1bc6407a00ad03108d1004664c8015068a34740088d1b004e301401b814902860514691831318ea30bc1ed80a5008a3ba200ac0111a3600dc6908015166e013c04e8e5f0b9205240a181471a4631d468c838b0c7a085c1a18210802b004468d83491a3a349400a8063005e17b401b8145029230bc7748d22805f0ba432e8677013d00560178ba300720d2468e83890022346c1748055004e30141b18ef318ea01a40528014805f009c602814318ea04440178351009101162fb866f18bd00460138037008a2e8c1a08d1d0696348404c8c99069e2cdc07385c9028a30bc0088140808b0bbc0138c05006e0dd40228083021e0d3c59b80290696348404e805d0b9617ac03a8327078201840614075808a0dd40418eb3086e0dd46969017064201140418eb32002042401381490d6d018e0138c0500c3028c0528c2f029631d2017c061057234840138c05005e0e2403180771a35018e1a780619a42009c602802f006e2cdc1b780608093009c6028c7502222cdc0528037168a354c2e44027809210241c08acd0092009c5d1804100c6009c5d1804902662b3445140638b9a0212013cc9900ea018c68d810f0092047463a816908fe2cdc6908027006e01845a2836306ce172468f85fd0826345a03ac1f500c7018c04c809501fa3482031c10f009211ac03183510692348468e83890645018e0878037166e398c690847f193101865a2809506f501260248061159a3264096812b06a2141a024c04919310186030838080933484030803700c6346c024834f06822cdc68e8075029203546ef8d23014230bc1ed85cf1dd101d66908b37013a00dc0878129023a2e8c63a8027168a17242e585fd1cea01d466383631a3e0bbc751819f032e028420980fe80c701840318b3706923474018838901ae043c0948ba3006601de1b6807680c700dc72f85c90bda))) (q (ReplayFast.packedGroup 6 0x7a408b8729019210040348067020e1ccc3978447075a3822083c1250e5201a403682b10c0e183470286571fa2106a064c031016e0084034806d00ce032438586f30266041a064c1170e5204942cf8551016e07a4068871b1ea61d1c39880c90ddd045e394840b0e5201a403681170c0e3814093821b083a0eb4202873a824f02dc38f4117806202dc010806900ce045c37c870b05c61cf208bc02100d2019c08b80310de61bdc0f686e8824b02dc010806900da019c09287490df6049c39f813387562f02093c729024a008437d80b70e9201a4036806708021d141d68bc0824b049406a8bed016e1c7c068812709de1c8a093c06900ce1a4c394806900da086c20f81270012102c39d41278e5216a429985830ea610e439a412581a202dc15881f50c0d02de05b872d08b60354394859f0aa203440f48715056218242d9410780621c1a05bc0b70e3213bc3918107024a1ca406882b10b4e412430586831c020b4c0cd871b1c8e1c1417f82fd1c4502de08380b7024b008400486f50562183c3538b390e39048e0f48714820f035404181e7040a1c8a068c0210de902de394843517cd008639481e9081e008203dc0bf1ec901ae05f89c4804301ac010829100d201b40338bc501a23212035c02100f601a4036806705821c54396870f055a321c0688bca80431c54010844500d63e0c6cf870e80d701ec396402180d6008408380b700ce03445db41078042041c8158724820f101c01080b70962004c08380d1824e0342083c95300ce01ac38e83db02962dea068c12517cd008605b812301a2076c010810707420d82091c4e31ee902de05b84e3016e03446ea806900ce3dd40ed8019020a1c940428b87172a12d45c9408586e6021205bc5a70bd214cc034806b043e319a03dcc830aa20b640a680d10246053c2c9806b00d231fc03d84e900d201ac2498725002631e42598c7c80f7053c2f4859f0a6611842748195092e110c2c1807b05ea04cc1f680b6829f138c8494123829e048a0a6c59f0a6605340f880d1219a01b4034806b18f603440ed817702ea375463b84ff0e4a1544299806900da063464484b7191d07c609281270b0505362ee814d029e3c320a6c14d0bb90346103821103e217740688123829a3c32068c407040e019c03681f10bba0acc0a58b8104222f7438e83db17a21774033806d054e2f9c1a481230fa2034458141f184220acc10381f1054e3f2c03580670bd2052c5bd8bb71bd607cc4a983db0e3907c610882b3040e019c2718f81044615542ab855305821c940098dc3047e07c40a58216847f08447c0820700d2019c5c88b95171a161c396422389c6088c1538fca842f085c11f422384223e0415982070a6637ac1788223029605340f9823f042e03540fa869d08da09461cc8f74842f1c74033821717b20f6c5c2423f80ce2f345e48b7d07b61d0c3a2844b0e81088e1088f810566081c034806717222e542038217171a2d945c542178b0e1c743a584470e910846159820700d2019c035814f02aa17745c484e31c0e101c234420780fe07e4102c4ef0e3107e65f6872283eb1c7c702806900da1acc39641f3829637ac29985551cda0bc20f8cba917c212ec5ea41ef89e2020c37840c1817a182c700868303de030478541ef8ee637cc38440bd80d2019c17180bc83db02fc35241e98e52076614c81d8812f1c94033806b012e07a45d08ba509c612cc5d640978e4a0464033806b1772138c04b41e980ce12d425b8bd909c6254a08cc06d00ce2d1c5d340bd823202f43b94075876a0ec41d981a9009a008a007c0b5001e045427789a0801f13bc00581e90882078c08a80b509e2159c00784d7136a250443e82a7013201d43c680df1891003e0f481150016003c4de41e983c604540f484ef136a37243648dcb022a135c4a080d5137a3ecc32789c083d313bc018811511d607a408a8e1083d3078c08a856f0d961a0411689b3136a127c6f741e389de02d408a89a1065a04544e081151e8a25020e3c03111d104ae2218135070a01ec10240038452071c1bc844f0452073c157812b1baa000a095c12b20d5071e6d681c683b338d47c181c7a17e35320d6c2b10de506a6010849703b2067a0d1c5af0c99067e1b084ec81d72a44541893714ed01e60cf80790ac60eec075814f14c9068607b8ac2833f0f4c1c0419d81fa062e5518582830f3f5404f853082d3214c0608a5881c7051c51640af8b4e3d7201bc037020a017201bc05d0f3200dc3c68169030e02bc3ce85450282035402e818b0f2610d45f380e306761e42071c00901c5062e0a080d5015e296c3ce418782061e5a0b4c4f5006e1e3459f805c806f017401b84f50caa169c03b40378282035402e85a7015e1e740b48399080e10343c8878f04aa0bfc1808797006e0f520b4c14101aa02bc3ce805d03a6101c3c84141881e0172057d09500b90266018829a80bb01743c881410f3a1e6c04c81870d92372c057808301aa3ee474584f505561b7c1aa812d0f260c3402540af8132061c369862500ba1e440a0879d015e2ce406a40e389e21d82057c7970132061c3648dcb00ba1e440a0879d0f3613c43b080e303ce1e4c7dd84f51e55026602e879102821e743cd80f701321e5c26b80b50f3210bc536825101a902663cd82d302f6026202ec79b015e1e5c169817b00ba) (q (ReplayFast.packedGroup 6 0x77403b834509c6005c56b8add013e077c0218ac8802f0e4c222839100ee0d1404b805b04e209dc27184df003e005c298900f02960514042847d052210441e685010b0502160ee828d00ae00c41548085026e010c0e4408580620f3c64881c880b70e4c222839100ee0d1404b84e309be007c00b815101de05141f3803b0a6202142bd858104922bec0a580ef088a036c6ee801f02a2051401d83e700ae07741f4823b02d6021c0b38e3f07aa016c15e829901f9021628082e1022500ee2bb857f05c20d3200bc1dd002e02c40598085013e14c200fc5270ae609e41f98099029603bc841801f007615e42c080a280770d2c21482590076104204fca9f15ae078456e409789c635840ee8d4315fe077c0218cf880ef0d140a28cd2804b0e5c1c98029004a051466c402987260e5c014802518b100a60068445024600341c98025023a141461d4025868a0036006839107260e2c1cb808f00ee311462d8c6518aa00945f48029013e00b41a08c5080530bcc554801307de0f941ff84df015a19d459e824b185a3f5c5c181e5019100961c5839718ca0e4c62a839118b62aa40478029004a025c04fc4b1098e034461940978026137c33a402587160e5c632839318aa0e4462d8091004a050c6124025983a138c61c8c25004a004c2718c3918c60ffc203809704c209b411880f7189a13940878eac812f026416b82d50a21009625884c7004a30ca03bc3930716045c03b83910716023c1f88341012e364c6c382f3002600b40e884b1018a004204bc38b0722030203bc38b072e0514672400d87220e4c1c58397058601dc04b8af718ca36646da80b707e2027c080800d092641bc08c41018a4e14ac7ea82770999025e03b809707260e5c0a2834519b1025e03b8393072e0d1462c407787260e2c2228097020e040403b811f02470d141c7411f868a047608e84e3186904760ee81e103be2dfc0218c288203041c1c98101028a0d1465c404380860212080c107012e0e441c9814502020d1426f8cd282030d14161814507262aec6568101201e09c40894101828a05441c98cc50722334c0ee814b023231b4130827709c6327465381e102022e6c0878086823304642b9809882031a142ba845502021862089c4070131041e04b839107260e2c0838113022e05c405b8d928227023c0488113022f051466a411389620b0c02b83f1098e13142608341022600b402f85c90ba2394c3018117039a04661a68186822f09840d58d3701ee136a089c145199d041e1618c4518b6315427c8c63155230fc0ee83410026314420383ef07ca022c04c85d101ee180c26e8499094630b4271816d0086392a04bc2c307220e4c1c5808f0122141404b8c4518b631540838341037231442038c33005a0264089805f04c23572089c1630191041e179834103a2004c6288c33096200b4068c05f0b92394c10780c989c630e204bc50507220e4c1c5808f012e36346c983f105e6004c1a081d10962361c008802d018b017c2e48e53041e138c6a340978a0a0e441c581bf012e030627c80b787e2004c19e8af3003e2b4473c40978a0a0e4c1c5863303ba1414684805709c635540f2816f17a501de61f834518750196032832880db139407b80fc80d3366c25b8d8e80cf13ec2d0807680430084033806d00d21b2c3968653012e0b1415585a109f6191403b87251bca1c8a04bc21911b101b60108bbf00d302dc04b80c1062e10fc34a863700d201b45868e27083a1c7a060c71909e61c0427781f8812f025c05bc0310e09025e010871b1f2600842b3805c80cf1c5405b802100ce02d408e8afd0e59019e39180670e2a008471c8bed05a6025c07b8e471b5a377419f86ab0e4a023408c40978e2a2fb411b8096817b0a340014097816e008438a82291b5a23647ff40678e2a3fac05b87150042025c07b811d018202f403382d2818313c414682bb089e1c0a05ecafd0e99025e05b8715004202d404b8dc70e25025e2d7853505a60a2c7b68bed1c720624723848d1b5a0cfc80a808d012d019e2d7806900da019c29a828b1eda2f7c5e38b930096108c16540b78e2a1b2c06080c9006202dc55580d10e4502de391871b004202d457e80f70b5e02dc14585210a3e13bc39680c50e3102de30480b7017a1bca05bc60900d2019c05b40c98d96032436586950062044c0bd863700d201b408b8afd0e46041c400871f0e5a1acc06a4117804202d43898f770e19044e06487230b5e044a064c69500d201b4064871a8227008482b810716be0222083c29f01a313c438040c18a6a1b2c34a860900d201b403380c10b5e020c06a80310e0a034414f8b4d0e5a1acc38f828b20923d52068c0310e0a0b4c38086950c6e01a4036817b048213cc28c8719083a3fd41ae871e818318dc01880c10e09032610d871e8183047c38740b785c61bd2010c123016e008406080310df9030601080b70dd6008405b80d10e5201a403380bb0226182c7008da91f061bfa010c03101a21ca4010877305623e0c30586ed1c0213c47bb825d0de1008606080310e52008406488f3035a169c307860d0d4e195c7b840c981a201a403380bb0226182c3068e010cae091c0f582c8818307bc06080d10e5201a403380bb09e2044c3058e011b523e0c0418712818300c40688729080a03042058706816f008437a80b70e3e) (ReplayFast.packedGroup 6 0x7c010c0310179007e01581d9003e29dc27888c70b5e184200fc03b00560084005801e807700ac010803b1806002c4f0898f109614f4116903b0f9900ee01581d914ee00ec0ec829f0b5e2d7c300403b83b23fca015c02b165207645f68a1280570084594808902f62fb4746902c804300c40ec8931001624bc594803117da2184279890a803b0a6416f8c468033024c52e4011802209840058031120208b4415854301f5004600882350022022427d80b111b214948124011806200443658dc680233d14130800b1276214431b8e0f1b52039c167400d806224ea003c00d000e15dc2fa400d80220554006401180da008428f851d003a1344003853300222a6456d8aeb159e026c10481cd15da12dc4f780f703c6006426c401180da003423180070d8a15dc291857f003a00340158149150e0b84008402b83ae01b200ec51f005600743278dc320b10076015801d074a0034003857f0aee05540a482e100760242008c5350a660042015c01d036231840068149000e15dc28584f507420e941cc8445034214cc29a802b08da1a746e58589149500ae29a853316d100861a2801c801b00ac00e85330a6e0d1400680211dee2caa010c14515810036003834b068a14cc29b8b2b07ae3bdc06e8151001a0514559400d801a0e4c0108ae918be38bc04540218726026c1058020801b026c0278aef15d6022c1058e810b7a003402d406d803a14cc29b8b2a805700742998537165600ac00e83451ded00ae0a28a94803b001c85940198c9218c411082c30131001e29a85330a6e14e400c8ac3000e035c0368aa0800f006406881c5152a00640688037158606fc0dc80070afa15fc29985370a722ab455780db01b22a9420880ab1fb204f400e802b013a0e9455f402b8056057c29986470b92394c0b98ab7059a026413086db072a2ac2055c0070a6614dc20885391e8615f42bb80ab0242065c54e84831572128c1b48abd03320e9424240db8afa15fc550813b01e2052c55240d98afa15fc29b8539029603d2068cab500330364003857d0a3a148c2bb8521028e05240a2814301c60a0c57284290032056c06840d9837214cc16a80990a3a148c0a281470511034629a85330035024629a853300222b7a00dc983001e0c7a00cc57d0a6a15fc2bb85330a6e14e406b819c800f0cac00340118c3a003c42e4007803600640e081c5158e0044573834906a22b840038ae28037006428e85230a6608a400d89ef006e02440bd81cb069a03440768289028e2b0a068c229003214cc00d89ef006e02440bd81cb069a034428e852301da0a240a38aae81a308a400c8533003627bc01b809102f6072c1a680ed0a66006c4f784b5003208a401b809102f6072c1a6851d0a460a2406881551ded034600c85230a3a08a4299801b13de00dc048817b03960d3414480d1028e2b12068c0190a4614741148533003627bc01b809102f6072c1a6828916b615f429a85210a0a05540a383470c2e0d0407584a315710246112851d0a460364048834d037e03b41448147155902462be85350afe15dc29b853903962a5c008831b096e324457090d50315006e00c8229012214dc0148533044a15f429a851f0afe15dc29c80d901ee02640e5801b063632440c580fd19be2cbc65480d1033d036656581bf15cd0246114801902f6072c1a680f715a6098411283d70122141457c82151dc218843378345066a2bc2048c15f153614dc0148535125a2bd427a809d0c8e17242e98e530c26069477e80911ba20e741b182b4803306e411481bb0afa14d42bf85770a6614dc29c8a9701b606cc00c801d01b2062c07e80e1154e03c401482c1085e2b7a070c57d0afe07f206dc1b901da148c5aa8147156903461018ade810f3ccc04383c3030503361d5844b091d032617f80e0805300a4119408781ee3d02014c4fb20ee00a2042c43d1bb100a60148087019a02142a8855d12de13bc0338998810b15440648525144213bc52980850955032606880c916ee00da068c55b0aa228a403390aa810f03242a8855913de15742ad853b0a4a293411a80871486262411680d11bc212240338a6881a328a417f8301095229a2043c2350aa2156c526855d010e25f44ca899112de03441e2867f1c0a036c6e040d185fe0c047238998810f08d42a880870c0214ec2a8855913de03242ad8a4d01a2021c244822d088e356c06dc3551885021e2a8852501b6294c04384aa81b7161401c80d10192111c701803681a3032411a85510ab629342ac89ef0a76271451880d10912019c54140d1845a378417f83011c8e2a0a066c5250a4e37b42c886d88193154401880c900ce24e2064c0310aa230f443240c581d223ca061c8e3125e249c6ff80c281833a344a540b7819a093a049c093212a3e0c76e80b6812702dc04981bf05a501a603480108127040c02585a7012614940c784aa816f169c10e851081670b040258ff48163168461540ad81ee3904479844b11e101262ae80f70091028e440887e813f00c4490409782fe271a043c193116a13cc5948a20810b064c45a84f3144101c60388eee804300842f1407780420832038c0210b6d016e0108e6680870ea42268d4a807327840148039212a29dc11a8600805308d461e835a804b00c47f7401f94923da44254017817e01c2006c00d0052009428283910726)))) (q (q (ReplayFast.packedGroup 6 0xc5c1ff843f06fa37e400c816101ee0d5409686d30c4a2f6c5d789d88003102401883ff062e0004053840d074204d412281590c5233fc4f7833d175e0d4c2348983004a14ac0d380c71df100960128ef9018e04ac0d78d2f09c605e40e18068804b149c6e281af04a634bc0e184e302f1000601883170812029c206803513de0004019803107fe073c130815d007a00b44c1855d004900f61ff8baf08d100b6018802d069206f466b8ce7096e3282016c31719a210fc1ff83c106c62c94016803d008a01046388de900b6335c61382e91762197430285ed0c5e174c75580e5065e338c1ac837319b900f6668802d06c60e0c5cf80131686014466b4035800e00c4000816705020ffc0e7840d04c212c42498561169606c46868a93081211a44c18047008205745928ca1192e2e7c04a81d48003006401883ff087e0c5c0e7840d006e102412c815d074e00041a2805b16960df4234898306aa2ffc4d680c4800310340198035087e0c5c12c852b00620ffc0e7840902ba006401b8f6700022c7c5fc8285018a00f40a98238806b10fc18b82590a5e0d440e181bd00ca0c1c1328e68800310344f7843f062e096429383a700620ffc0e784090066057400c803707820004062803d00b2303a000c03706c62fdc01a82e906c62c140168bb10cba181431785d31686017c0728001011e0b6c1ac837317f500d600c803704c2037413a82770296054c01a8bff17de2fac5fa84151306299c5fd859d0d0a138c5f8403585d20154062803517621974317803d088e152c1978419199232841ac80a5042601c425c81651ab500f649480bb108d00ce00c803107fe10fc18b81cf081a00dc1e083630066102412c815d0a4e095c65b8bf304a606c4062803500ca016c69c8cb902a62ec465f865d0892111c3328c5e8067001c00c840d00620ffc21f8317039e0a0401b83c106c602e420483cf02ba32dc019806f0082373c06981ff014202a402d8cb9007a015c1a8837d01f20d542fc86090d2a046c7d780d480b70c5c21f83ff068a384a01ecb1b005a307c1308bb10cba17b44cb8cbf08d205542ae828280670c5c65b83c106c60c1c5cb8351068a00cc58d8cb9007a2ec202cc3551db1013e21a8018807f391c16983711fe900e600385cc804b13ec77540219c4217ba00fc007054216bc11382971d7a00660108407003100761d4812f1d75006601080930042103c01888f100420064206802513ba00e400e898d13021e0c4ba844d06763aec27884f50d0221cc34f85e6803b008400c840d13ba00e400e84f100b222e200ec22d003a1efc51e80df017e42042fc80f2803b15242c28469003a27143e580df00c5007600e8fc3006d007601085ab003e0a843da80df003900660128039003200845038a0b11fe2564226879f1c06013a012c01900420094147879e804b00e400c803f00b600942268a0a80b7006402d8020807f0064010803f00b70a3c503403f803200840128a0b11fe00fc027c40d134500fe31c8eba804b0a3c0104019804a00640108031012624ba012c0070042007c01f85a71bb60064012403f803213c401888608033016c2788037009e11ac01c8021007e08b4156808b0c86100400c403f807e0212027c04f00da008420580870041013e036803f00420274049804f0122292204ec03f0072022c4c64091804200dc05f806d080a35f400c4085809e0082036c4f100b7016c203802080b700fc00f808501560244220806d054e016c01c80b1130229747b280b9013902c60558039089a367c4a340ab810a00e4010803f131a1034045409d89de289403f813e812300e401b808b12ea38744c0406d810a00e401b88c300da22e470e88af081a0082036c039004210047c1806c810b00840428091080a22e2048c039010a00fc43982ad045a008401b8d970816190484088ae810b001c01085a9010a007a045c08b055a008416386511b963ce427a825117c9022e15689c50f9617047f24087812629c2036c873115e01ec3b5405b8126008201fcf83004300e44ef802100b6021c0ee803f00da28347a2898e810f01b44ee8bed00da00fc462406d800e016c4ef81150932007c00785cd0525016e02d888300b600fc27889dc80b72fb44ee801f00b637344db405b800e007c2e6805b0062277c0b086cb0d0218dc00f88f101aa021c4e1405b97da26dc4ee402b8b5e03fa010c9df003e00c402d8021125e00ac0d1806d1e662922015c05b00560a4a010c9df004202d2036c031125e007c0d187cd017e292202dcbed007f123405b402b800e007c2218dbc803f007c0a0801f0812016c01f801f0056016c00f8031010624ba02dc03111e200fc278801f1f2610247cb88ae809f024c4c7403f93be103c00f402b81063e4c524401f8062007c027802b11e642544f0803f11be414c20389228057007c7c1801f212a013c00f89e100b621244078757045a0ab47b2864300561004420405b928e2784027801f00623ec47b28d9f0fa2100417c403f9f06007e00f803f134d013e00f89a6807f03544ef805b00da013c0b086d50c5a1b4c31288191ed2270c1ff89cf007e2ce44f0406d80b6019c24689e110323da44e182d302f6388474686cb0da6251c31b862504822ce411583af139d016e01888f0809f007c008800b131d00ee00b869e805702ec05f883a803f) (q (ReplayFast.packedGroup 6 0x643de8a8b013d008e207800080330004011801900063e0c4bc40238032004c00089a3004600947d880930051009600080930f6d008e000809304dd0026004802480430a4400040198002006420789c48033006400f89cc803300047c18019004213c44564021802612644d184f1116221bc0238d9e8033000400c80211f0625ca010c02309de0082011c0130b0a268c0238e190002004c7c18942804300047c189628033004c00089a31c9a19446e581108027076400040119f060002007c5450a8e2752006c06b11e5002e0008dc3208a02340d98201197a435a003c0af0001000e049800180021afc0014001805e000400140058752151c2df4003800a00ac002800d09de2fb400140059652000c278800b1f2e104400f800f1652000c0198023003e00e4009832b0042009c24483a100620894008850d000e13d467686e10d8200641d580048033006400d40339652000c278800a80472ca400184f1001600241d081f7044a36c485681851b9e15e4011850d0066137c523807906f9011e222844b003500fe116854904cd00f622682ad025100662318018806b10dc00c40298052295200fd09500ce30f401a8913003d00d661e84fb046a0f8401a4007845a001a01ccbed1fd600be00184ef0019000e00189ea8057000c0ab4021800627ba00fc00306ed004e001861c8023000c47c400f800627ca006c003137d002e001888a800f000c4a740059396000e00380030002001400f40079c8e0c740014005800a3e5c112800d0006003c003808903260ffc008800b01ee236442e803c800b3e5c003800d02ba003c0448193044a00440ee8cc1196606dc0e18ca3164e08246b7809b0009003e0008002800f003c7cb800d0006003c1ff84410ace001c0108013013200bc2d0800d0006003c6c2800b07fe0b0442e803d1882039c06f89d28027000c00782a7088201341ff818503f600ac67f8013036a0c3c1e98057004500ae001800f000201d409c40218006003c1ff8d8500422ebc0b086d30c4a002c18f846f01a900860068003001e00040d4801907fe002c6c28031009a11042b380991b2a15b436586c90da618dc344862501aa030c0608f4f02f602e4194847900e62f6c023400f8006000400f824d0005003600186bf0016000c0068001110d003600181a300060b74000808902f6002c5f6803118060ffc1528aab208e0c7c060904b11f5000e0018bed0019000e005879700063e4c025400d801a003c169817b1d1a000a007c00f0042000c2b38054804300a401088b7001a13cc5948a22804300340b086c91b960162007c00d001e21bc2798b2912c5003e010800d0056003a010c00d00063da43f384f31652202a006c097001a000c05f800b0f2d007e0058886801b3ccc001c00300620122001cbed00062ca40448189001a14f471086c91b9600e2006c029001600342468031124212a417f8f031256007c143800b001a12341698f11165202ca00fc0310052002c006848d1e22219c71c803f0215000e0058003010600c447a4003805201440018bed0055000e2d782290062000c14686c311e6002c0068021121e1b246e5801f140501460188029001623d45f6800f02c21b246e5805100b314f41698fa717da2ca401c4051806223ea025c00b138d012600588f4808f002c4f6403d801612844cd40399fea012c15581db097e162a00dcb190031003e24680671826011a005c4ef0072002c00d8c031341002e007803900a2002c01e400f8072003c06a85a1009100e601c801b1381002e15f8bbb0015015e08490048073015c74886cb00a2006c01e8059100200e41518089102a23ac0bd84d3017600da02cc0d500ae006c02883ff026226d202bc05101ee1024007405180620144277801b0ace23ac02acf9300b9014600d84ef1365006e01e801b00aa04540b086cb054e110c03f805109a602e45d94051807a327c00dc0011fd6015411e856700a2006c02e405180aa04540b086cb06c6134c79989a300a2205a02ac115007a061402a807d077a060202ac115175e00c408a803d044a01542d688fb015a13d467e4055a15a00f6018803d017a02d201ec031007a13bc000827c807b00f400581610d961a0431b84f102fe1fa41c38856807b1c5c2788055007a2ebc446403d807a01540b086d30c4a015c34a86810742000427880d510fe033400c8b2f1bf20bfc051403d80aa016422d82350079016602b86950d020164000815b0856111422e801902fe3bc40648e7280b310f41d2805502c2056c30b84450d92372c83b84f51bf60fe202ac00f14da045408684f108a2015436a862d05c9015e3658161001e29b4086805582c228fa028c1610daa18b4365860901ee3a8411782c8808f02cc16940459c92365a020c4ef124d001e0038dd8807b001c0c84035800e0cca019c00714ad00b60038dda804b001c2c1401b85fa205c05f87fc8003103400040158a9e09aa000c25b000210240198025002a300c016401580020ffc2048033001e36540128b0d0062006418b843f003615b436586370d2a0052019c3ff08122c3400c8ed906aa035460789d6805b003c008894a804b102458683ff046a11a4000824d00363fac16080990406360200ac0cb1bee0e641be8355082e36fc28c8927108a40ec3e140138762004c00a847a80030e8420480d50002) (ReplayFast.packedGroup 5 0xea43608641002a020c026402189e20066001802109ea006403c84f300c900ae038806a8043000c01b82ad045a13d4010802f1a020112010c07113a5006627a80190006020c027401989ea00840388018804308b427a8003055a020c3b6801d9d72365a00cc003010622f2004c06b0a8a0ab42788489045a13d400482c50ca618dc3608243074e006401780b900d63ec405f8083115a1fc42208d350a1100260358545055a13c400d80531d722c846cf822d058e194c31b824309121b0403b84f500323ec45f2800880370ab401f4019800600bc035803101061dcc3e1876902fa142c10c86ac8017002c278802110d2002c112802109de01d44a04009872e0f6400483ab004600944e24009888a115c05f80250011002e00880030015004e0178fec801f00d4042400b808e008c012801b005600c401b8019001601ac034800f1f86004a007c8f300da018c244801c801700640188023004a006c00588f3138a00341168fb116ee02346c5884309de13c417f8a271f2a22ea005c01b00320ab4018802b001e009401e8fe3088a112c0058a41122e3ec4004400b806200f403d892709e2217c003822506a2002c0e64019804a006c0118031003225e44c989851c3a238a00cc01b004600c400c88f311ba00cc61140198036009401180d5005e006427884ef10e242b44b240199c3a0062037c489005e01ac02e806907521b047bf4049805e1da485687a8803700c403988fb006e006c012807300e201244c58a45045a02fc0448c4a809301cc4a8802500e62ddc4e6401b803601ac023c06f010d006e00d801f00b5006e00d801f0091006e015801f0062006c02b804709120074048c02500d1023e484891511b600f4033408d932635f45314001820a0002009c013038d022e0098d768113004c12f40879c4a0002042c6b10001020e587800080ff004c42e407d8026250a03ccb3f000101d6822800080e712b40004071880e0002037c555000101b60098a1080d7004c4d240698026268a033c01311f9019600989f880c7004c507405f80261e8a02ec0130f41016e00987a680b3004c48040578026241202ac0130f4901460098858809f004c44c404d80261d8a025c013112d01260098960808f004c50b401b80262862004c00109e213bc2d380091142006c4564009808e287441780350011011e016804f001220e200cc0010032169c049897909e213bc437802d12c5006600c880c807300643aa403380263f4c474402f8b4e0002015c6e50001009e2058000804b10340004019803200440118025002627144d1905316721a746e58b5909ea00040498b0f1661009600f801112fe))) (q (q (ReplayFast.packedGroup 4 0x7c0018011000e01c4013802916ee0082014ca6b003601aa013c7df00be022c00486a2804301a400d8028802f009400f80110006002c4cd800712f21e1c00480170dc201fc676401b80123fda003c003003e01c401188fb003623cc008802100c2249c15684f110be314c003402180361dcc4798011007a238c19d84f109ea020c42a401b8036014400184f100b1006e7cb88f30036007c041805709ea074c015401b8732001a00cc0250071005601d846e8013002427a800b0022020c03c8003010100260188015001213d403c800300b213bc0334015801200c4130858509ea1dcc038800300f241dc479803d0082023a004c009002a12ec00c8489045a151400d858704c60084360868b07c600aa010c03707fe00ca00dc009045a151400d86410dc209a4038806b00420f642c640218012006400d86e10a8a08b4320807100d612247c68635048212947458d971bc201a4013805c80370024010801909ea00d42e286e7003601a41ff802700d63a2c041804a803708b42a2848900361b0201ac0190012151411684890d8200d401bc01b00d100d61ff806b1b2e039a00dc3a90055002600c8489045a15141568eb91642367c16386530d820f640388008802b006c00a403380d60ea4048401580320084244822d0a8a13d4048807100d6) (ReplayFast.packedGroup 3 0x13bc024844d0026010c24e8fe0803b3d94005400580620012006c0250019006e0128168803300bc0164017804a1ee2007c02514b1002601289c8800b00940108489002e007c003801b003a001403487bd00320024371802702fa0eb40078766800b009400e807109121534116801f0052016c03780051f2e18d47bc804c805300741d484890a9a009c1d4822d003e00bc14a8de10ee20c0485687b2804f002432d8ff8803b01c400f87c900d60024371817d09de012200dc071002e007c0088007003602fc5bb808900e23cb4035401b804a01c40038017045a007c00880690036291400e8025003e01f2010c025002e)) (q (ReplayFast.packedGroup 2 0x8c002800f001601c44ea8009002200c4001806d1502001c006801c802311340188015000d002e0018005001e01c43ea80550fb6005c00580ce801f00140188007003e003c009801b00e227541d483c70d0e18ac70780111339004e009801f19d6006469f40138006007c547400b801608b4156854909e2) (ReplayFast.packedGroup 0 0x2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23148 : (runProg 6 (evenMask 217) (s23148,get4 s23148 0) p23148).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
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
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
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
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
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
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h28 h29 h30 h46 h54 h64 h76 h79 h84 h93 h100 h108 h117 h120
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u116 := (R u120 (R u100 (R u84 Z2711 84) 100) 120)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s23148 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4944,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1125 u118 118),Z5609,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u108 Z2271 108),Z7083,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3445⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5226 u29 29) u93 93),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1389,Z5838,Z1389,Z1389⟩,⟨(R u108 Z2499 108),Z7347,(R u108 Z2499 108),(R u108 Z2499 108)⟩,Z3708⟩,⟨⟨(R (R Z623 u15 15) u29 29),Z5346,(R (R Z623 u15 15) u29 29),(R (R Z623 u15 15) u29 29)⟩,⟨Z1729,(R Z6721 u28 28),Z1729,Z1729⟩,⟨(R u120 Z2912 120),Z7534,(R u120 Z2912 120),(R u120 Z2912 120)⟩,(R (R Z4199 u29 29) u93 93)⟩,⟨⟨(R Z885 u20 20),Z5473,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1974 u118 118),Z6911,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u126 Z3209 126),(R Z7738 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4802 u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4978 u29 29) u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5715,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2323,(R Z7195 u16 16),Z2323,Z2323⟩,Z3506⟩,⟨⟨Z387,Z5258,Z387,Z387⟩,⟨(R u126 Z1542 126),(R Z6110 u16 16),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u54 Z2573 54),(R Z7420 u16 16),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3760⟩,⟨⟨Z683,Z5381,Z683,Z683⟩,⟨(R u100 Z1754 100),(R Z6787 u16 16),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2952 121),(R Z7592 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4397 u29 29) u93 93)⟩,⟨⟨Z915,(R (R Z5510 u29 29) u93 93),Z915,Z915⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6959,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7770,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩,(R Z4831 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5021,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5755,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2393 126),(R Z7248 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3574⟩,⟨⟨Z459,Z5284,Z459,Z459⟩,⟨(R (R Z1601 u87 87) u93 93),(R Z6338 u16 16),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨Z2651,(R (R (R Z7451 u16 16) u28 28) u116 116),Z2651,Z2651⟩,Z3835⟩,⟨⟨Z704,(R (R Z5420 u29 29) u93 93),Z704,Z704⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6824,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u57 Z3021 57),Z7638,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4591⟩,⟨⟨(R u84 Z1008 84),(R (R Z5541 u29 29) u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2136,(R Z6993 u28 28),Z2136,Z2136⟩,Z3333,(R Z4869 u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z5200,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1341,Z5794,Z1341,Z1341⟩,⟨Z2439,Z7282,Z2439,Z2439⟩,Z3635⟩,⟨⟨(R Z514 u15 15),Z5320,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1656,(R Z6542 u28 28),Z1656,Z1656⟩,⟨(R u117 Z2758 117),(R Z7478 u16 16),(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3882⟩,⟨⟨(R u1 Z817 1),Z5442,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1919 u69 69) u103 103),Z6888,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z3059 121),(R Z7690 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R (R Z4770 u29 29) u76 76) u93 93)⟩,⟨⟨Z1079,(R (R Z5565 u29 29) u93 93),Z1079,Z1079⟩,⟨(R Z2213 u44 44),Z7035,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3384,(R Z4897 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4953,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u7 Z1135 7),Z5619,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z7107,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,Z3452⟩,⟨⟨(R Z298 u69 69),(R (R Z5230 u29 29) u93 93),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1393,Z5846,Z1393,Z1393⟩,⟨(R u57 Z2509 57),Z7377,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3716⟩,⟨⟨Z632,Z5364,Z632,Z632⟩,⟨(R Z1736 u36 36),Z6750,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z7547,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,Z4279⟩,⟨⟨(R u84 Z894 84),Z5479,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u7 Z1984 7),Z6920,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7746 u28 28) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4812 u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4984,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5723,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R Z2344 u125 125),Z7208,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3522⟩,⟨⟨(R u65 Z415 65),Z5266,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1547 u93 93),Z6214,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z7428 u16 16),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,Z3776⟩,⟨⟨Z689,Z5388,Z689,Z689⟩,⟨Z1765,Z6794,Z1765,Z1765⟩,⟨(R u121 Z2957 121),Z7597,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4415 u29 29) u93 93)⟩,⟨⟨(R Z941 u20 20),(R (R Z5514 u29 29) u93 93),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u57 Z2086 57),Z6968,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3302 126),Z7782,(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4850 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5029,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1315,Z5762,Z1315,Z1315⟩,⟨Z2403,(R (R Z7255 u28 28) u116 116),Z2403,Z2403⟩,Z3609⟩,⟨⟨Z476,Z5291,Z476,Z476⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z6374,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2659,(R Z7458 u16 16),Z2659,Z2659⟩,Z3858⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z5424 u29 29) u93 93),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z6839 u28 28),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u57 Z3031 57),Z7652,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4647⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R (R Z5546 u29 29) u93 93),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z2161 u46 46) u58 58),Z7002,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3351,(R Z4875 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5208 u29 29) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1364 u28 28),Z5805,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2448 u103 103),(R (R Z7297 u16 16) u28 28),(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3645⟩,⟨⟨(R u79 Z532 79),(R (R Z5327 u29 29) u93 93),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨(R u1 Z1663 1),Z6570,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),(R Z7491 u28 28),(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,(R Z3975 u76 76)⟩,⟨⟨(R u65 Z843 65),Z5457,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1931,Z6892,Z1931,Z1931⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),Z7700,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R Z4775 u76 76)⟩,⟨⟨Z1088,(R (R Z5571 u29 29) u93 93),Z1088,Z1088⟩,⟨(R u108 Z2220 108),Z7048,(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3390,(R (R Z4923 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4965,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1143 7),Z5633,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R Z7135 u28 28) u116 116),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,Z3488⟩,⟨⟨(R u7 Z316 7),Z5237,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1429 84),Z5862,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2542 121),Z7387,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3724⟩,⟨⟨Z657,Z5368,Z657,Z657⟩,⟨(R u100 Z1741 100),Z6759,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z7568 u28 28),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,Z4339⟩,⟨⟨(R u84 Z902 84),Z5486,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1992 7),Z6929,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3254,(R Z7753 u28 28),Z3254,Z3254⟩,(R (R (R Z4817 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5004,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1265 121),Z5736,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2377 126),Z7221,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3547⟩,⟨⟨(R u65 Z427 65),Z5271,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1574 u15 15) u29 29),(R Z6302 u16 16),(R (R Z1574 u15 15) u29 29),(R (R Z1574 u15 15) u29 29)⟩,⟨Z2613,(R Z7439 u16 16),Z2613,Z2613⟩,Z3794⟩,⟨⟨Z693,Z5395,Z693,Z693⟩,⟨(R Z1787 u36 36),Z6800,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7618,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,Z4439⟩,⟨⟨(R u84 Z952 84),(R (R Z5520 u29 29) u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u121 Z2115 121),Z6973,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3306 126),Z7818,(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4857 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5046,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1326,Z5769,Z1326,Z1326⟩,⟨Z2412,Z7267,Z2412,Z2412⟩,Z3614⟩,⟨⟨Z486,Z5301,Z486,Z486⟩,⟨Z1640,Z6426,Z1640,Z1640⟩,⟨(R Z2663 u116 116),(R Z7465 u16 16),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3862⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z5430 u29 29) u93 93),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6850,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u121 Z3045 121),Z7661,(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R (R Z4737 u29 29) u76 76) u93 93)⟩,⟨⟨(R Z1044 u29 29),(R (R Z5552 u29 29) u93 93),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u108 Z2175 108),Z7016,(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3357,(R Z4882 u76 76)⟩⟩,⟨⟨⟨Z267,Z5213,Z267,Z267⟩,⟨Z1370,Z5817,Z1370,Z1370⟩,⟨(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R Z7304 u16 16),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u16 16) u44 44) u46 46) u64 64)⟩,Z3661⟩,⟨⟨Z548,(R (R Z5332 u29 29) u93 93),Z548,Z548⟩,⟨(R u65 Z1695 65),(R Z6646 u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7503,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R Z4027 u76 76)⟩,⟨⟨(R u65 Z851 65),Z5463,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1951,Z6896,Z1951,Z1951⟩,⟨(R u108 Z3103 108),Z7712,(R u108 Z3103 108),(R u108 Z3103 108)⟩,(R Z4783 u76 76)⟩,⟨⟨Z1103,(R (R Z5580 u29 29) u93 93),Z1103,Z1103⟩,⟨(R u108 Z2224 108),(R Z7070 u16 16),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3425,Z4928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4971 u29 29) u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1182,Z5646,Z1182,Z1182⟩,⟨(R (R Z2318 u46 46) u61 61),Z7160,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3500⟩,⟨⟨(R u7 Z338 7),Z5241,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1438 84),Z5994,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2560,(R (R Z7413 u16 16) u28 28),Z2560,Z2560⟩,Z3756⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5374,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u100 Z1750 100),(R Z6782 u16 16),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2947 57),(R Z7588 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4379 u29 29) u93 93)⟩,⟨⟨(R u84 Z906 84),Z5497,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z2030,(R Z6937 u16 16),Z2030,Z2030⟩,⟨(R Z3260 u125 125),(R Z7762 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩,(R (R (R Z4821 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5012,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 Z1277 121),Z5746,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2386 126),Z7233,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3566⟩,⟨⟨Z440,Z5277,Z440,Z440⟩,⟨(R u79 Z1585 79),(R Z6318 u16 16),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2629,(R (R Z7446 u16 16) u28 28),Z2629,Z2629⟩,Z3824⟩,⟨⟨Z700,Z5406,Z700,Z700⟩,⟨(R u100 Z1794 100),Z6812,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7630 u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4551⟩,⟨⟨(R u84 Z1001 84),(R (R Z5535 u29 29) u93 93),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u121 Z2123 121),(R Z6980 u116 116),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3321,Z7831,Z3321,Z3321⟩,(R Z4863 u76 76)⟩⟩,⟨⟨⟨Z152,Z5195,Z152,Z152⟩,⟨Z1337,Z5782,Z1337,Z1337⟩,⟨Z2428,Z7277,Z2428,Z2428⟩,Z3619⟩,⟨⟨(R Z490 u76 76),(R (R Z5313 u29 29) u93 93),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1652,Z6470,Z1652,Z1652⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),(R Z7473 u16 16),(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩,Z3868⟩,⟨⟨(R u79 Z787 79),Z5435,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1894 u53 53),Z6884,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z3055 121),Z7675,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4745 u76 76)⟩,⟨⟨(R u117 Z1056 117),(R (R Z5558 u29 29) u93 93),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2202,Z7021,Z2202,Z2202⟩,Z3375,(R Z4888 u76 76)⟩⟩,⟨⟨⟨Z290,Z5221,Z290,Z290⟩,⟨Z1377,Z5827,Z1377,Z1377⟩,⟨(R u108 Z2493 108),Z7336,(R u108 Z2493 108),(R u108 Z2493 108)⟩,Z3690⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),(R (R Z5338 u29 29) u93 93),(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R u65 Z1703 65),(R Z6710 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R Z7524 u28 28),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,Z4091⟩,⟨⟨Z859,Z5467,Z859,Z859⟩,⟨Z1963,Z6903,Z1963,Z1963⟩,⟨(R u126 Z3202 126),(R Z7733 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4793 u76 76)⟩,⟨⟨Z1113,Z5602,Z1113,Z1113⟩,⟨Z2235,(R Z7075 u16 16),Z2235,Z2235⟩,Z3433,Z4932⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4946,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1126 u118 118),Z5611,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z7084,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,Z3446⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5227 u29 29) u93 93),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1390,Z5841,Z1390,Z1390⟩,⟨Z2500,Z7348,Z2500,Z2500⟩,Z3710⟩,⟨⟨(R (R Z625 u15 15) u29 29),Z5347,(R (R Z625 u15 15) u29 29),(R (R Z625 u15 15) u29 29)⟩,⟨Z1730,Z6725,Z1730,Z1730⟩,⟨(R u120 Z2913 120),(R Z7537 u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z4251⟩,⟨⟨(R Z887 u20 20),Z5474,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1975 u118 118),Z6912,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R (R Z7739 u28 28) u116 116),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩,(R Z4805 u76 76)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z4981,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u84 Z1219 84),Z5716,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2330,(R Z7196 u16 16),Z2330,Z2330⟩,Z3517⟩,⟨⟨(R u1 Z389 1),Z5260,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1544 126),(R Z6130 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2576,(R (R Z7421 u16 16) u116 116),Z2576,Z2576⟩,Z3762⟩,⟨⟨Z685,Z5382,Z685,Z685⟩,⟨Z1755,(R Z6788 u16 16),Z1755,Z1755⟩,⟨(R u121 Z2953 121),(R Z7594 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4399 u29 29) u93 93)⟩,⟨⟨Z917,(R (R Z5511 u29 29) u93 93),Z917,Z917⟩,⟨(R u120 Z2070 120),(R Z6961 u28 28),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 Z3293 126),(R Z7774 u116 116),(R u126 Z3293 126),(R u126 Z3293 126)⟩,(R Z4832 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5022,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5759,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2394 126),(R Z7251 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3575⟩,⟨⟨Z462,Z5285,Z462,Z462⟩,⟨Z1606,(R (R Z6342 u16 16) u116 116),Z1606,Z1606⟩,⟨Z2655,(R Z7453 u16 16),Z2655,Z2655⟩,Z3837⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R (R Z5421 u29 29) u93 93),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R u100 Z1848 100),(R Z6827 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u57 Z3022 57),(R Z7645 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4595⟩,⟨⟨(R u84 Z1010 84),(R (R Z5543 u29 29) u93 93),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2145,(R Z6994 u28 28),Z2145,Z2145⟩,Z3337,(R Z4870 u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z5202,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1358,Z5796,Z1358,Z1358⟩,⟨(R u79 Z2440 79),(R Z7285 u116 116),(R u79 Z2440 79),(R u79 Z2440 79)⟩,Z3641⟩,⟨⟨(R Z515 u15 15),Z5321,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1657,(R Z6550 u28 28),Z1657,Z1657⟩,⟨(R u117 Z2761 117),(R Z7480 u16 16),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3883⟩,⟨⟨(R u1 Z823 1),Z5454,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1924,Z6889,Z1924,Z1924⟩,⟨(R u121 Z3060 121),(R (R Z7695 u28 28) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4771 u76 76)⟩,⟨⟨(R u54 Z1080 54),(R (R Z5566 u29 29) u93 93),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨Z2215,(R Z7036 u116 116),Z2215,Z2215⟩,Z3385,(R Z4903 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4955,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1137 7),Z5625,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u108 Z2280 108),Z7112,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3454⟩,⟨⟨(R u7 Z302 7),(R (R Z5233 u29 29) u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1422 84),Z5852,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2535 121),Z7383,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3718⟩,⟨⟨(R u79 Z638 79),Z5365,(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R Z1738 u36 36),Z6752,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z7552,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,Z4283⟩,⟨⟨Z897,Z5480,Z897,Z897⟩,⟨(R u7 Z1986 7),(R Z6922 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7748 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R (R Z4813 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4985,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1235,Z5726,Z1235,Z1235⟩,⟨(R Z2345 u125 125),Z7209,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3524⟩,⟨⟨(R u65 Z418 65),Z5267,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,Z6270,Z1553,Z1553⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z7435 u16 16),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,Z3787⟩,⟨⟨Z690,Z5389,Z690,Z690⟩,⟨Z1777,Z6795,Z1777,Z1777⟩,⟨(R u121 Z2961 121),Z7599,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4417 u29 29) u93 93)⟩,⟨⟨(R Z942 u20 20),(R (R Z5515 u29 29) u93 93),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u57 Z2089 57),(R Z6969 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3303 126),Z7784,(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4851 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5030,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1317,Z5763,Z1317,Z1317⟩,⟨Z2404,Z7259,Z2404,Z2404⟩,Z3610⟩,⟨⟨Z483,Z5292,Z483,Z483⟩,⟨Z1633,(R Z6394 u116 116),Z1633,Z1633⟩,⟨(R Z2660 u116 116),(R (R Z7459 u16 16) u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3859⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5425 u29 29) u93 93),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z6840 u28 28),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u57 Z3032 57),Z7654,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4671⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R (R Z5549 u29 29) u93 93),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z7003,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3352,(R Z4876 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5209,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1365 u28 28),Z5806,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2454,(R Z7298 u16 16),Z2454,Z2454⟩,Z3647⟩,⟨⟨Z535,(R (R Z5329 u29 29) u93 93),Z535,Z535⟩,⟨(R u1 Z1666 1),Z6574,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7492,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,(R Z3983 u76 76)⟩,⟨⟨(R u65 Z845 65),Z5458,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u54 Z1936 54),Z6893,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7703 u116 116),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4776 u76 76)⟩,⟨⟨(R u54 Z1089 54),(R (R Z5575 u29 29) u93 93),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u108 Z2221 108),(R Z7053 u16 16),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3413,Z4924⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4966 u29 29) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1146 7),Z5638,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2295,Z7139,Z2295,Z2295⟩,Z3489⟩,⟨⟨(R (R u7 Z317 7) u15 15),Z5238,(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u84 Z1431 84),Z5868,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7402 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3733⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z5371,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨Z1743,Z6768,Z1743,Z1743⟩,⟨(R u57 Z2940 57),Z7572,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4347⟩,⟨⟨(R u84 Z903 84),Z5488,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1995 7),(R Z6930 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3257,(R Z7754 u28 28),Z3257,Z3257⟩,(R (R (R Z4818 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5006,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1270 121),Z5737,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2380 126),Z7222,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3550⟩,⟨⟨(R u65 Z428 65),Z5272,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1577 u15 15) u29 29),(R Z6306 u16 16),(R (R Z1577 u15 15) u29 29),(R (R Z1577 u15 15) u29 29)⟩,⟨Z2619,(R (R Z7442 u16 16) u116 116),Z2619,Z2619⟩,Z3795⟩,⟨⟨Z695,Z5396,Z695,Z695⟩,⟨(R Z1788 u36 36),Z6801,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7620,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4443⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5532 u29 29) u93 93),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u121 Z2117 121),Z6975,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,Z7820,Z3317,Z3317⟩,(R Z4858 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5050,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1328,Z5777,Z1328,Z1328⟩,⟨Z2413,Z7272,Z2413,Z2413⟩,Z3615⟩,⟨⟨(R Z487 u76 76),Z5305,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1646,(R Z6442 u116 116),Z1646,Z1646⟩,⟨(R Z2664 u116 116),(R Z7468 u16 16),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3863⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5432,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6869,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u121 Z3046 121),Z7667,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4740 u76 76)⟩,⟨⟨(R Z1046 u53 53),(R (R Z5553 u29 29) u93 93),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u108 Z2177 108),Z7017,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3359,(R Z4883 u76 76)⟩⟩,⟨⟨⟨Z268,Z5214,Z268,Z268⟩,⟨Z1372,Z5818,Z1372,Z1372⟩,⟨(R u108 Z2485 108),Z7314,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3663⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),(R (R Z5333 u29 29) u93 93),(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨(R u65 Z1698 65),Z6654,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7506,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z4059⟩,⟨⟨(R u65 Z853 65),Z5464,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1954,Z6898,Z1954,Z1954⟩,⟨(R u108 Z3107 108),Z7718,(R u108 Z3107 108),(R u108 Z3107 108)⟩,(R (R (R Z4785 u29 29) u76 76) u93 93)⟩,⟨⟨Z1105,(R (R Z5586 u29 29) u93 93),Z1105,Z1105⟩,⟨(R u108 Z2225 108),(R (R Z7072 u16 16) u28 28),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3427,Z4929⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4972 u29 29) u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1203 u20 20),Z5652,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2319 u46 46) u61 61),Z7182,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3501⟩,⟨⟨(R u7 Z340 7),Z5242,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1443 u76 76),(R Z6022 u116 116),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨(R u54 Z2567 54),(R Z7414 u16 16),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3757⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5375,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u100 Z1751 100),(R (R Z6783 u16 16) u28 28),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7589 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4383 u29 29) u93 93)⟩,⟨⟨Z908,Z5498,Z908,Z908⟩,⟨(R Z2052 u36 36),(R Z6939 u16 16),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R Z3261 u125 125),(R (R Z7766 u28 28) u116 116),(R Z3261 u125 125),(R Z3261 u125 125)⟩,(R (R (R Z4824 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5013,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1282 u93 93),Z5752,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u126 Z2388 126),Z7241,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3569⟩,⟨⟨Z452,Z5278,Z452,Z452⟩,⟨Z1586,(R Z6322 u16 16),Z1586,Z1586⟩,⟨Z2632,(R (R Z7447 u16 16) u28 28),Z2632,Z2632⟩,Z3825⟩,⟨⟨Z701,Z5407,Z701,Z701⟩,⟨(R u100 Z1799 100),(R Z6819 u28 28),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z3018,Z7631,Z3018,Z3018⟩,Z4555⟩,⟨⟨(R u84 Z1002 84),(R (R Z5536 u29 29) u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u121 Z2125 121),Z6983,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3323,Z7834,Z3323,Z3323⟩,(R Z4866 u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5197,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1338,Z5789,Z1338,Z1338⟩,⟨Z2430,Z7278,Z2430,Z2430⟩,Z3620⟩,⟨⟨(R Z492 u76 76),Z5316,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1653,Z6498,Z1653,Z1653⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),(R Z7474 u16 16),(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩,Z3875⟩,⟨⟨(R u79 Z788 79),Z5436,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u117 Z1903 117),Z6885,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z3056 121),(R Z7676 u116 116),(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R Z4749 u76 76)⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R Z5559 u29 29) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨Z2207,Z7022,Z2207,Z2207⟩,Z3378,(R Z4889 u76 76)⟩⟩,⟨⟨⟨Z291,(R (R Z5222 u29 29) u93 93),Z291,Z291⟩,⟨Z1378,Z5830,Z1378,Z1378⟩,⟨Z2495,Z7337,Z2495,Z2495⟩,Z3691⟩,⟨⟨Z599,(R (R Z5339 u29 29) u93 93),Z599,Z599⟩,⟨(R u65 Z1704 65),Z6713,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u117 Z2853 117) 120),(R Z7525 u28 28),(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,Z4119⟩,⟨⟨Z864,Z5468,Z864,Z864⟩,⟨Z1965,Z6905,Z1965,Z1965⟩,⟨(R u126 Z3203 126),(R Z7734 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R Z4797 u76 76)⟩,⟨⟨Z1114,Z5603,Z1114,Z1114⟩,⟨Z2241,(R Z7076 u16 16),Z2241,Z2241⟩,Z3437,Z4936⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4950,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1128 u118 118),Z5612,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u108 Z2274 108),(R Z7097 u28 28),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3447⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5228 u29 29) u93 93),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1391,Z5842,Z1391,Z1391⟩,⟨Z2504,(R Z7356 u28 28),Z2504,Z2504⟩,Z3713⟩,⟨⟨(R u79 Z626 79),Z5351,(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R Z1734 u36 36),(R Z6733 u16 16),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u120 Z2914 120),Z7540,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R (R Z4259 u29 29) u93 93)⟩,⟨⟨(R u84 Z891 84),Z5475,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1976 u118 118),Z6916,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z3211,(R Z7742 u28 28),Z3211,Z3211⟩,(R Z4806 u76 76)⟩⟩,⟨⟨⟨Z35,Z4982,Z35,Z35⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5717,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2336,(R Z7197 u16 16),Z2336,Z2336⟩,Z3519⟩,⟨⟨(R u1 Z392 1),Z5261,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1545 126),(R Z6174 u16 16),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u54 Z2579 54),(R (R Z7424 u16 16) u28 28),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3763⟩,⟨⟨Z686,Z5383,Z686,Z686⟩,⟨Z1756,(R Z6790 u16 16),Z1756,Z1756⟩,⟨(R u121 Z2955 121),(R (R Z7595 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4403 u29 29) u93 93)⟩,⟨⟨(R Z938 u20 20),(R (R Z5512 u29 29) u93 93),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u120 (R u100 Z2073 100) 120),Z6964,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R u126 Z3294 126),Z7776,(R u126 Z3294 126),(R u126 Z3294 126)⟩,(R Z4833 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5023,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5760,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2401,(R Z7252 u28 28),Z2401,Z2401⟩,Z3579⟩,⟨⟨Z472,Z5286,Z472,Z472⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6346 u16 16),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2656,(R Z7454 u16 16),Z2656,Z2656⟩,Z3840⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5422 u29 29) u93 93),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6830,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u57 Z3029 57),(R Z7646 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4619⟩,⟨⟨(R u84 Z1013 84),(R (R Z5544 u29 29) u93 93),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),(R Z6995 u28 28),(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3339,(R Z4871 u76 76)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z5206,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1360,Z5797,Z1360,Z1360⟩,⟨(R u79 Z2443 79),Z7286,(R u79 Z2443 79),(R u79 Z2443 79)⟩,Z3642⟩,⟨⟨(R Z519 u15 15),Z5322,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1658,(R Z6558 u28 28),Z1658,Z1658⟩,⟨(R u117 Z2764 117),(R Z7482 u16 16),(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z3885⟩,⟨⟨(R u1 Z825 1),Z5455,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1925,Z6890,Z1925,Z1925⟩,⟨Z3069,Z7697,Z3069,Z3069⟩,(R Z4773 u76 76)⟩,⟨⟨Z1082,(R (R Z5567 u29 29) u93 93),Z1082,Z1082⟩,⟨(R u108 Z2217 108),(R Z7043 u28 28),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3386,Z4921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4956,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1139 7),Z5626,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u108 (R u100 Z2282 100) 108),(R Z7128 u28 28),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,Z3456⟩,⟨⟨(R u7 Z305 7),(R (R Z5234 u29 29) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1425 84),Z5855,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7385,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3719⟩,⟨⟨(R (R Z650 u69 69) u93 93),Z5366,(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u100 Z1739 100),Z6753,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z7554,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,Z4291⟩,⟨⟨Z899,Z5481,Z899,Z899⟩,⟨(R u7 Z1987 7),Z6923,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7749 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R (R Z4815 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4990,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1239 57),Z5730,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2346 u125 125),Z7210,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3545⟩,⟨⟨(R u65 Z421 65),Z5268,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1560,(R Z6294 u16 16),Z1560,Z1560⟩,⟨(R Z2611 u118 118),(R Z7437 u16 16),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3789⟩,⟨⟨Z691,Z5390,Z691,Z691⟩,⟨Z1779,(R Z6796 u28 28),Z1779,Z1779⟩,⟨(R u121 Z2962 121),Z7612,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4419 u29 29) u93 93)⟩,⟨⟨Z943,(R (R Z5516 u29 29) u93 93),Z943,Z943⟩,⟨(R u57 Z2095 57),Z6970,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7785 u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩,(R Z4853 u76 76)⟩⟩,⟨⟨⟨Z87,Z5036,Z87,Z87⟩,⟨Z1320,Z5766,Z1320,Z1320⟩,⟨Z2407,Z7260,Z2407,Z2407⟩,Z3611⟩,⟨⟨Z484,Z5296,Z484,Z484⟩,⟨Z1637,(R Z6410 u28 28),Z1637,Z1637⟩,⟨(R Z2661 u116 116),(R Z7462 u16 16),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3860⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5426 u29 29) u93 93),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R u100 Z1857 100),(R Z6842 u28 28),(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u57 Z3033 57),Z7655,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4691⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R (R Z5550 u29 29) u93 93),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u108 Z2163 108),Z7006,(R u108 Z2163 108),(R u108 Z2163 108)⟩,Z3353,(R Z4877 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5211,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1368,Z5810,Z1368,Z1368⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7300 u16 16),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3649⟩,⟨⟨(R u79 Z538 79),(R (R Z5330 u29 29) u93 93),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u1 Z1672 1),(R Z6594 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7495,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R Z3991 u76 76)⟩,⟨⟨(R u65 Z847 65),Z5459,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1937,Z6894,Z1937,Z1937⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7706,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4778 u76 76)⟩,⟨⟨(R u54 Z1092 54),(R (R Z5576 u29 29) u93 93),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u108 Z2222 108),Z7062,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3422,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4968 u29 29) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1148 7),Z5641,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2310,Z7152,Z2310,Z2310⟩,Z3491⟩,⟨⟨(R u7 Z335 7),Z5239,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1433,(R Z5970 u16 16),Z1433,Z1433⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7405 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3735⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),Z5372,(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1746,Z6773,Z1746,Z1746⟩,⟨(R u57 Z2941 57),(R Z7578 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4371 u29 29) u93 93)⟩,⟨⟨(R u84 Z904 84),Z5492,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1996 7),Z6931,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R Z3258 u125 125),(R Z7756 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩,(R (R (R Z4819 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5007,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1271 121),Z5741,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2382 126),Z7231,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3563⟩,⟨⟨(R u65 Z430 65),Z5275,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1578 u15 15),(R (R Z6310 u16 16) u28 28),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2620,(R (R Z7444 u16 16) u28 28),Z2620,Z2620⟩,Z3799⟩,⟨⟨Z696,Z5397,Z696,Z696⟩,⟨(R Z1790 u36 36),Z6803,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7622,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4515⟩,⟨⟨(R u84 Z997 84),(R (R Z5533 u29 29) u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u121 Z2119 121),Z6976,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,Z7826,Z3318,Z3318⟩,(R Z4860 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5193,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1331,Z5778,Z1331,Z1331⟩,⟨Z2415,Z7273,Z2415,Z2415⟩,Z3616⟩,⟨⟨(R Z488 u76 76),Z5306,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1649,(R Z6454 u28 28),Z1649,Z1649⟩,⟨Z2665,(R Z7469 u16 16),Z2665,Z2665⟩,Z3864⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5433,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1871,Z6871,Z1871,Z1871⟩,⟨(R u121 Z3047 121),Z7668,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4741 u76 76)⟩,⟨⟨(R (R Z1047 u29 29) u53 53),(R (R Z5554 u29 29) u93 93),(R (R Z1047 u29 29) u53 53),(R (R Z1047 u29 29) u53 53)⟩,⟨Z2187,Z7019,Z2187,Z2187⟩,Z3372,(R Z4884 u76 76)⟩⟩,⟨⟨⟨Z269,Z5215,Z269,Z269⟩,⟨Z1373,Z5821,Z1373,Z1373⟩,⟨(R u108 Z2487 108),(R Z7322 u28 28),(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3665⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z5334 u29 29) u93 93),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u65 Z1700 65),(R Z6682 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2825,Z7513,Z2825,Z2825⟩,(R (R Z4067 u29 29) u93 93)⟩,⟨⟨(R u65 Z854 65),Z5465,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1957,(R Z6899 u116 116),Z1957,Z1957⟩,⟨(R Z3119 u116 116),Z7720,(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4788 u76 76)⟩,⟨⟨Z1108,Z5599,Z1108,Z1108⟩,⟨Z2230,(R Z7073 u16 16),Z2230,Z2230⟩,Z3428,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4973 u29 29) u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5708,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7183,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3503⟩,⟨⟨(R u7 Z341 7),Z5245,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u126 Z1539 126),(R Z6042 u16 16),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2570,(R Z7416 u16 16),Z2570,Z2570⟩,Z3758⟩,⟨⟨Z679,Z5376,Z679,Z679⟩,⟨(R u100 Z1752 100),(R Z6785 u16 16),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u121 Z2949 121),(R Z7590 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4387 u29 29) u93 93)⟩,⟨⟨Z909,Z5502,Z909,Z909⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z6940 u16 16),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R Z3263 u125 125),(R (R Z7768 u28 28) u116 116),(R Z3263 u125 125),(R Z3263 u125 125)⟩,(R (R (R Z4825 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5015,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1288,Z5753,Z1288,Z1288⟩,⟨(R u126 Z2390 126),Z7242,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3570⟩,⟨⟨Z453,Z5279,Z453,Z453⟩,⟨(R u79 Z1589 79),(R Z6326 u16 16),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2635,(R (R Z7448 u16 16) u28 28),Z2635,Z2635⟩,Z3830⟩,⟨⟨Z702,Z5411,Z702,Z702⟩,⟨(R (R Z1817 u67 67) u103 103),Z6821,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u57 Z3019 57),Z7635,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4559⟩,⟨⟨(R u84 Z1004 84),(R (R Z5537 u29 29) u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u121 Z2126 121),Z6986,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3326,(R Z7852 u116 116),Z3326,Z3326⟩,(R Z4867 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5198,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1339,Z5790,Z1339,Z1339⟩,⟨(R u79 Z2431 79),Z7280,(R u79 Z2431 79),(R u79 Z2431 79)⟩,Z3632⟩,⟨⟨Z493,Z5318,Z493,Z493⟩,⟨Z1654,Z6506,Z1654,Z1654⟩,⟨(R (R (R Z2692 u20 20) u36 36) u56 56),(R Z7476 u16 16),(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R (R Z2692 u20 20) u36 36) u56 56)⟩,Z3880⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5437,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u117 Z1905 117),(R Z6886 u16 16),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z3057 121),Z7677,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4750 u76 76)⟩,⟨⟨Z1076,(R (R Z5560 u29 29) u93 93),Z1076,Z1076⟩,⟨(R Z2210 u44 44),Z7024,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3380,(R Z4892 u76 76)⟩⟩,⟨⟨⟨Z292,(R (R Z5224 u29 29) u93 93),Z292,Z292⟩,⟨Z1385,Z5831,Z1385,Z1385⟩,⟨(R u108 Z2497 108),(R Z7341 u116 116),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3696⟩,⟨⟨(R (R Z620 u15 15) u29 29),Z5341,(R (R Z620 u15 15) u29 29),(R (R Z620 u15 15) u29 29)⟩,⟨Z1706,Z6717,Z1706,Z1706⟩,⟨(R u120 Z2856 120),Z7532,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z4191⟩,⟨⟨Z882,Z5471,Z882,Z882⟩,⟨(R Z1971 u118 118),Z6908,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u126 Z3205 126),(R Z7735 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4798 u76 76)⟩,⟨⟨Z1116,Z5607,Z1116,Z1116⟩,⟨(R u108 Z2269 108),(R Z7077 u16 16),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3441,(R (R Z4938 u29 29) u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4952 u29 29) u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1132 7),Z5617,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u108 (R u100 Z2276 100) 108),Z7101,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,Z3451⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5229 u29 29) u93 93),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1392,Z5845,Z1392,Z1392⟩,⟨Z2507,Z7364,Z2507,Z2507⟩,Z3715⟩,⟨⟨(R u79 Z629 79),Z5363,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R Z1735 u36 36),Z6742,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u120 Z2924 120),Z7541,(R u120 Z2924 120),(R u120 Z2924 120)⟩,Z4275⟩,⟨⟨(R u84 Z892 84),Z5476,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u7 Z1981 7),Z6919,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3231,(R Z7743 u28 28),Z3231,Z3231⟩,(R Z4807 u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4983,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u120 Z1223 120),Z5718,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R Z2342 u125 125),(R Z7199 u16 16),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3521⟩,⟨⟨(R u1 Z398 1),Z5262,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1546 126),(R Z6194 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2584 u58 58),(R Z7427 u16 16),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3764⟩,⟨⟨Z687,Z5384,Z687,Z687⟩,⟨Z1763,(R (R Z6791 u16 16) u116 116),Z1763,Z1763⟩,⟨(R u121 Z2956 121),(R Z7596 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4413 u29 29) u93 93)⟩,⟨⟨(R Z940 u20 20),(R (R Z5513 u29 29) u93 93),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2083,Z6965,Z2083,Z2083⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7780 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩,(R Z4837 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5027,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5761,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2402,(R Z7254 u28 28),Z2402,Z2402⟩,Z3608⟩,⟨⟨Z473,Z5290,Z473,Z473⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6362 u28 28),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2658,(R Z7455 u16 16),Z2658,Z2658⟩,Z3854⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R Z5423 u29 29) u93 93),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R u100 Z1851 100),Z6833,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u57 Z3030 57),(R Z7647 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4623⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R (R Z5545 u29 29) u93 93),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R Z6999 u28 28) u116 116),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3341,(R Z4874 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5207,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1363 u28 28),Z5800,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u79 Z2446 79),(R Z7295 u16 16),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3644⟩,⟨⟨(R u79 Z531 79),Z5326,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1659,(R (R Z6562 u28 28) u116 116),Z1659,Z1659⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z7486 u16 16) u116 116),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3886⟩,⟨⟨(R u65 Z840 65),Z5456,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1928,(R Z6891 u28 28),Z1928,Z1928⟩,⟨Z3071,Z7699,Z3071,Z3071⟩,(R Z4774 u76 76)⟩,⟨⟨(R u54 Z1086 54),(R (R Z5570 u29 29) u93 93),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u108 Z2219 108),Z7047,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3388,Z4922⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4958,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1141 7),Z5632,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u108 (R u100 Z2285 100) 108),(R Z7131 u28 28),(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,Z3458⟩,⟨⟨(R u7 Z306 7),Z5236,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1427,Z5856,Z1427,Z1427⟩,⟨(R u121 Z2541 121),(R Z7386 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3722⟩,⟨⟨Z652,Z5367,Z652,Z652⟩,⟨(R u100 Z1740 100),Z6758,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7558,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,(R (R Z4315 u29 29) u93 93)⟩,⟨⟨(R u84 Z901 84),Z5482,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u7 Z1990 7),Z6926,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7751 u28 28),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩,(R (R (R Z4816 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5002,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u57 Z1244 57),Z5732,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2347 u125 125),(R Z7217 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3546⟩,⟨⟨(R u65 Z422 65),Z5269,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1562,(R Z6298 u16 16),Z1562,Z1562⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z7438 u16 16),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,Z3793⟩,⟨⟨Z692,Z5391,Z692,Z692⟩,⟨Z1782,Z6798,Z1782,Z1782⟩,⟨(R u121 Z2963 121),Z7615,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4435⟩,⟨⟨(R u84 Z945 84),(R (R Z5519 u29 29) u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u121 Z2112 121),Z6971,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7789 u116 116),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩,(R Z4854 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5040,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1322,Z5768,Z1322,Z1322⟩,⟨Z2409,Z7266,Z2409,Z2409⟩,Z3613⟩,⟨⟨Z485,Z5297,Z485,Z485⟩,⟨Z1639,Z6414,Z1639,Z1639⟩,⟨(R Z2662 u116 116),(R Z7463 u16 16),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3861⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5429 u29 29) u93 93),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z6846 u28 28) u116 116),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u57 Z3034 57),(R Z7658 u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4734 u76 76)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R (R Z5551 u29 29) u93 93),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u108 Z2166 108),(R Z7007 u116 116),(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3355,(R Z4881 u76 76)⟩⟩,⟨⟨⟨Z247,Z5212,Z247,Z247⟩,⟨Z1369,Z5816,Z1369,Z1369⟩,⟨(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R Z7301 u16 16),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64),(R (R (R (R Z2477 u16 16) u44 44) u46 46) u64 64)⟩,Z3651⟩,⟨⟨(R (R Z543 u67 67) u76 76),(R (R Z5331 u29 29) u93 93),(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u65 Z1692 65),Z6602,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7501,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R Z4019 u76 76)⟩,⟨⟨(R u65 Z849 65),Z5462,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u54 Z1940 54),Z6895,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z7707,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4782 u76 76)⟩,⟨⟨(R u54 Z1095 54),(R (R Z5579 u29 29) u93 93),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨(R u108 Z2223 108),(R Z7069 u16 16),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3424,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4969 u29 29) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1149 7),Z5642,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7158,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3498⟩,⟨⟨(R u7 Z337 7),Z5240,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1435 84),(R Z5990 u28 28),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7408 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3737⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z5373,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u100 Z1749 100),Z6774,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u57 Z2946 57),Z7582,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4377 u29 29) u93 93)⟩,⟨⟨(R u84 Z905 84),Z5493,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1997 7),(R (R Z6936 u16 16) u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3259 u125 125),(R (R Z7757 u28 28) u116 116),(R Z3259 u125 125),(R Z3259 u125 125)⟩,(R (R (R Z4820 u29 29) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5011,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u121 Z1276 121),Z5745,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2384 126),Z7232,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3564⟩,⟨⟨Z436,Z5276,Z436,Z436⟩,⟨(R (R Z1579 u15 15) u29 29),(R Z6314 u16 16),(R (R Z1579 u15 15) u29 29),(R (R Z1579 u15 15) u29 29)⟩,⟨Z2623,(R (R Z7445 u16 16) u28 28),Z2623,Z2623⟩,Z3823⟩,⟨⟨Z699,Z5402,Z699,Z699⟩,⟨(R u100 Z1793 100),(R Z6808 u28 28),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7625 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4549⟩,⟨⟨(R u84 Z998 84),(R (R Z5534 u29 29) u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u121 Z2121 121),Z6979,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3319,(R Z7830 u116 116),Z3319,Z3319⟩,(R Z4862 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z5194 u29 29) u93 93),Z141,Z141⟩,⟨Z1336,Z5781,Z1336,Z1336⟩,⟨(R Z2423 u15 15),Z7275,(R Z2423 u15 15),(R Z2423 u15 15)⟩,Z3618⟩,⟨⟨(R Z489 u76 76),Z5312,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1651,Z6466,Z1651,Z1651⟩,⟨Z2668,(R Z7471 u16 16),Z2668,Z2668⟩,Z3866⟩,⟨⟨(R u79 Z754 79),Z5434,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1893,Z6873,Z1893,Z1893⟩,⟨(R u121 Z3048 121),Z7673,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4743 u76 76)⟩,⟨⟨(R (R Z1049 u29 29) u53 53),(R (R Z5557 u29 29) u93 93),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z2189,(R Z7020 u116 116),Z2189,Z2189⟩,Z3373,(R Z4887 u76 76)⟩⟩,⟨⟨⟨Z270,Z5216,Z270,Z270⟩,⟨Z1375,Z5826,Z1375,Z1375⟩,⟨(R u108 Z2491 108),Z7326,(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3689⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),(R (R Z5335 u29 29) u93 93),(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨(R u65 Z1701 65),Z6686,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2850 u56 56),Z7517,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z4083⟩,⟨⟨(R u65 Z856 65),Z5466,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1959,Z6900,Z1959,Z1959⟩,⟨(R u126 Z3200 126),Z7724,(R u126 Z3200 126),(R u126 Z3200 126)⟩,(R Z4791 u76 76)⟩,⟨⟨Z1110,Z5601,Z1110,Z1110⟩,⟨Z2233,(R Z7074 u16 16),Z2233,Z2233⟩,Z3430,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4977 u29 29) u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1206 u56 56),Z5711,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2321 u61 61),(R (R Z7192 u16 16) u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3505⟩,⟨⟨(R u7 Z344 7),Z5246,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1541 126),Z6074,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u54 Z2572 54),(R Z7417 u16 16),(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3759⟩,⟨⟨Z680,Z5380,Z680,Z680⟩,⟨(R u100 Z1753 100),(R Z6786 u16 16),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u121 Z2951 121),(R Z7591 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4391 u29 29) u93 93)⟩,⟨⟨Z910,Z5508,Z910,Z910⟩,⟨(R u100 Z2067 100),(R Z6943 u16 16),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 Z3291 126),Z7769,(R u126 Z3291 126),(R u126 Z3291 126)⟩,(R Z4830 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5019,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1296,Z5754,Z1296,Z1296⟩,⟨(R u126 Z2391 126),Z7243,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3572⟩,⟨⟨Z456,Z5283,Z456,Z456⟩,⟨(R u79 Z1598 79),(R Z6330 u16 16),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2639,(R (R Z7450 u16 16) u28 28),Z2639,Z2639⟩,Z3833⟩,⟨⟨Z703,(R (R Z5418 u29 29) u93 93),Z703,Z703⟩,⟨(R u100 Z1845 100),Z6823,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u57 Z3020 57),Z7637,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4587⟩,⟨⟨(R u84 Z1007 84),(R (R Z5540 u29 29) u93 93),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u121 Z2128 121),Z6987,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3327,(R Z4868 u76 76)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5199,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1340,Z5791,Z1340,Z1340⟩,⟨(R u79 Z2437 79),(R Z7281 u116 116),(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3633⟩,⟨⟨Z503,Z5319,Z503,Z503⟩,⟨Z1655,(R Z6534 u28 28),Z1655,Z1655⟩,⟨(R u117 Z2757 117),(R (R Z7477 u16 16) u116 116),(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3881⟩,⟨⟨(R u1 Z814 1),Z5438,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1914 117),Z6887,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z3058 121),Z7679,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4768 u76 76)⟩,⟨⟨Z1077,(R (R Z5564 u29 29) u93 93),Z1077,Z1077⟩,⟨(R Z2212 u44 44),(R Z7025 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3382,(R Z4893 u76 76)⟩⟩,⟨⟨⟨Z293,(R (R Z5225 u29 29) u93 93),Z293,Z293⟩,⟨Z1388,Z5837,Z1388,Z1388⟩,⟨(R u108 Z2498 108),Z7342,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3707⟩,⟨⟨(R Z621 u15 15),Z5344,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1712,Z6720,Z1712,Z1712⟩,⟨(R u117 Z2862 117),Z7533,(R u117 Z2862 117),(R u117 Z2862 117)⟩,Z4195⟩,⟨⟨Z884,Z5472,Z884,Z884⟩,⟨(R Z1973 u118 118),Z6910,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u126 Z3206 126),(R Z7736 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R (R Z4799 u29 29) u76 76) u93 93)⟩,⟨⟨(R Z1124 u118 118),Z5608,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z7079 u16 16),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,Z3443,Z4941⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23148 ok23148)
