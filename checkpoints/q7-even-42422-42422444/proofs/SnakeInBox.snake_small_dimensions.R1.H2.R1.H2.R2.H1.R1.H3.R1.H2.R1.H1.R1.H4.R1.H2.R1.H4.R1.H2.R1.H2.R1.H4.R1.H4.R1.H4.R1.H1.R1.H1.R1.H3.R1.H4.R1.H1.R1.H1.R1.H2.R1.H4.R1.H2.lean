import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s14436 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8191237149027105013768) (lf 57349) (lf 57349)) (lf 1400875) (lf 6510338081) (lf 1117002667811340360)) (node (node (lf 9887580933094851559428) (lf 87970996813846) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 2040001) (lf 1666396739890462770) (lf 119857237147676)) (node (node (lf 47830433718291) (lf 7969849217236121141290) (lf 47830433718291) (lf 47830433718291)) (lf 48933166964745) (lf 3424537) (lf 105565330604086)) (node (lf 6375596055) (lf 14698569875) (lf 3441003) (lf 16643981424))) (node (node (node (lf 1335443) (lf 6493929530858903093260) (lf 1335443) (lf 1335443)) (lf 7449485359) (lf 55531981545509) (lf 136348770959466)) (node (node (lf 1302663) (lf 7674737329858134196246) (lf 1302663) (lf 1302663)) (lf 105565935485086) (lf 7986667575) (lf 100062672109612)) (node (node (lf 48929945346057) (lf 7969885260326791331908) (lf 48929945346057) (lf 48929945346057)) (lf 972891882211803272) (lf 3457325) (lf 8486466144289054965814)) (node (lf 123705863954589) (lf 9076798002144061472918) (lf 3506553) (lf 6493884492663606050824))) (node (node (node (lf 13221568645) (lf 7674728317161321299980) (lf 13221568645) (lf 13221568645)) (lf 62126769446957) (lf 135805189808295) (lf 105563317338136)) (node (node (lf 10805715085) (lf 93469226123296) (lf 10805715085) (lf 10805715085)) (lf 14161584323) (lf 3162371) (lf 917548)) (node (node (lf 14563942553) (lf 122060286967896) (lf 14563942553) (lf 14563942553)) (lf 5436465223) (lf 3440955) (lf 963875880487796800)) (node (lf 6644097059) (lf 1117015867454570696) (lf 810731504870522904) (lf 7969669054559328321544))) (node (node (node (lf 40133852274697) (lf 6272631656766815633428) (lf 40133852274697) (lf 40133852274697)) (lf 12148170901) (lf 61030076833871) (lf 1116976278525575192)) (node (node (lf 12013756563) (lf 96768029491236) (lf 12013756563) (lf 12013756563)) (lf 98530627489893313900199942) (lf 3178765) (lf 105565196386356)) (node (lf 2214830101) (lf 62128917192777) (lf 3178833) (lf 14362165334)) (node (lf 98967120789636) (lf 120410617757850) (lf 900818890580885556) (lf 7453232278088559411208)))) (node (node (node (node (lf 286731) (lf 7969885227341442498568) (lf 286731) (lf 286731)) (lf 95668988559498) (lf 123710025179297) (lf 15033491552)) (node (node (lf 647185) (lf 90170020102166) (lf 647185) (lf 647185)) (lf 172627486720042) (lf 1859795) (lf 8043744272225569259548)) (node (node (lf 84023517438318590189256710) (lf 118758665027626) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 48933703852041) (lf 3211553) (lf 864791191127326774)) (node (lf 12819112095) (lf 52232641470487) (lf 3457393) (lf 119854284439642))) (node (node (node (lf 872488965) (lf 6493974566855176880140) (lf 872488965) (lf 872488965)) (lf 7449600047) (lf 1603336999258325028) (lf 85772107743256)) (node (node (lf 1695903) (lf 118757322850326) (lf 1695903) (lf 1695903)) (lf 175926223028272) (lf 16577781975) (lf 981890277923356716)) (node (node (lf 48930482233353) (lf 8191291225207982391364) (lf 48930482233353) (lf 48930482233353)) (lf 981897982089117834) (lf 3309873) (lf 1116992771199942710)) (node (lf 123708011454621) (lf 48934106505241) (lf 3416479) (lf 76974940848136))) (node (node (node (lf 13221666949) (lf 122055186694156) (lf 13221666949) (lf 13221666949)) (lf 105564995960976) (lf 1108012517094375590) (lf 117657945423896)) (node (node (lf 14027071633) (lf 7674728328156437577760) (lf 14027071633) (lf 14027071633)) (lf 15235375299) (lf 3318163) (lf 119853479051308)) (node (lf 120407194837147) (lf 6375989323) (lf 3375425) (lf 105560230625344)) (node (lf 11476983971) (lf 9150593986187843141784) (lf 10200743947) (lf 84671522357256))) (node (node (node (lf 13490069641) (lf 7231979442191768993812) (lf 13490069641) (lf 13490069641)) (lf 34638307581975) (lf 16040902830) (lf 963856087935975452)) (node (node (lf 29139004497941) (lf 7674728330355460833316) (lf 29139004497941) (lf 29139004497941)) (lf 127008023060679) (lf 3211535) (lf 119858847760436)) (node (lf 88521223348365) (lf 14027448521) (lf 3490135) (lf 14630551642)) (node (lf 56628540203047) (lf 191321466421276) (lf 1116991672695062580) (lf 7453250292487068925960)))) (node (node (node (node (lf 1138821) (lf 114358336749576) (lf 1138821) (lf 1138821)) (lf 26941055131661) (lf 123709957996704) (lf 917511)) (node (node (lf 1187979) (lf 7969786155846221561878) (lf 1187979) (lf 1187979)) (lf 4362592311) (lf 2023543) (lf 864790088797028396)) (node (node (lf 7896026205551489900678) (lf 108863462883376) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 119310502125765) (lf 3195173) (lf 117659958689846)) (node (lf 14966579351) (lf 119311441748119) (lf 3424627) (lf 1117019159479058534))) (node (node (node (lf 1409392645) (lf 7010501415318493364236) (lf 1409392645) (lf 1409392645)) (lf 12819226795) (lf 61029808136231) (lf 10200907800)) (node (node (lf 2214731789) (lf 7305631313796454940698) (lf 2214731789) (lf 2214731789)) (lf 12953575585) (lf 206716307161176) (lf 13422362668)) (node (node (lf 10330573015638421438472) (lf 111063962566726) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 1663173) (lf 3473717) (lf 119859653066816)) (node (lf 8265006124671624773784) (lf 66526963769369) (lf 3441023) (lf 7305577260705321746440))) (node (node (node (lf 188423) (lf 7010438369321756573716) (lf 188423) (lf 188423)) (lf 450611) (lf 1630363545429098538) (lf 126454038577176)) (node (node (lf 3422740499) (lf 8191246169420499304480) (lf 3422740499) (lf 3422740499)) (lf 13490495621) (lf 3547567) (lf 136347495727148)) (node (lf 981871590588432522) (lf 14027448519) (lf 3522881) (lf 117661166649416)) (node (lf 1351717) (lf 6107586635) (lf 1116976279532273688) (lf 8191075019440519381000))) (node (node (node (lf 352267) (lf 107762072190996) (lf 352267) (lf 352267)) (lf 1499317) (lf 62129856716849) (lf 1116978477548273692)) (node (node (lf 99516339626117) (lf 104464745218086) (lf 99516339626117) (lf 99516339626117)) (lf 8486466157489772093574) (lf 3326223) (lf 12080463924)) (node (lf 86321998758028) (lf 1008921229322158224) (lf 3342687) (lf 15033253984)) (node (lf 15503581351) (lf 6376087631) (lf 12214951990) (lf 7305703361494888349704)))) (node (node (node (node (lf 1204359) (lf 130851011411976) (lf 1204359) (lf 1204359)) (lf 1351104630041640972) (lf 7181475939) (lf 981902375571374166)) (node (node (lf 1695889) (lf 7305793441184017317910) (lf 1695889) (lf 1695889)) (lf 4228309023) (lf 8121147447) (lf 98963563118636)) (node (node (lf 13745439023113) (lf 111063425695806) (lf 13745439023113) (lf 13745439023113)) (lf 972891882211819716) (lf 3227943) (lf 126456051843126)) (node (lf 35736342732825) (lf 9076798002144061571270) (lf 3408249) (lf 5903588682303826657288))) (node (node (node (lf 4630683653) (lf 7010555458514021908492) (lf 4630683653) (lf 4630683653)) (lf 8781505959783715651750) (lf 131407143526599) (lf 98966247473176)) (node (node (lf 5435957257) (lf 114359544709146) (lf 5435957257) (lf 5435957257)) (lf 5570601027) (lf 210014640652382) (lf 15033172012)) (node (node (lf 10268876937) (lf 122059079008326) (lf 10268876937) (lf 10268876937)) (lf 1712269) (lf 3424567) (lf 12885770304)) (node (lf 2617548835) (lf 136903762043081) (lf 83571943604235) (lf 8781316786604770230280))) (node (node (node (lf 1237127) (lf 6125039689778361270292) (lf 1237127) (lf 1237127)) (lf 169328347856932) (lf 7584211051) (lf 83569998069784)) (node (node (lf 12013707411) (lf 130852622024736) (lf 12013707411) (lf 12013707411)) (lf 47834058006599) (lf 3227913) (lf 7896026217641687826484)) (node (lf 2214830107) (lf 16040845519) (lf 3424585) (lf 13422690376)) (node (lf 10773132750418740527108) (lf 122610245001371) (lf 109955994976263) (lf 90169080578056))) (node (node (node (lf 1400971) (lf 122055723565076) (lf 1400971) (lf 1400971)) (lf 1581237) (lf 974947) (lf 8043600157037493141532)) (node (node (lf 810731505810817156) (lf 8191291208715307974694) (lf 810731505810817156) (lf 810731505810817156)) (lf 48933166964805) (lf 3227927) (lf 981883681524891700)) (node (lf 6375612447) (lf 14698602707) (lf 3539301) (lf 16643981412)) (node (lf 1450149) (lf 122610245099679) (lf 12885426187) (lf 7305766411889671651336))))) (node (node (node (node (node (lf 155653) (lf 107761266884616) (lf 155653) (lf 155653)) (lf 7181017131) (lf 53332689952801) (lf 14362001415)) (node (node (lf 9887652990688889487364) (lf 6272631657866327261206) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 2039961) (lf 2023651) (lf 123155772080156)) (node (node (lf 30238650343447) (lf 104465013653546) (lf 30238650343447) (lf 30238650343447)) (lf 48933703852101) (lf 3490073) (lf 7896071254737473241142)) (node (lf 6375858207) (lf 1761367) (lf 3457387) (lf 117655261233238))) (node (node (node (lf 1597587) (lf 82472767504396) (lf 1597587) (lf 1597587)) (lf 3154468903) (lf 195719848542276) (lf 136348502524016)) (node (node (lf 1433735) (lf 8191246163922941165590) (lf 1433735) (lf 1433735)) (lf 864796144030826654) (lf 16712130791) (lf 1116992771199516716)) (node (node (lf 18143619751945) (lf 8191246189211708604484) (lf 18143619751945) (lf 18143619751945)) (lf 1663051) (lf 3178801) (lf 9150548930943806783542)) (node (lf 106113677893785) (lf 9076798001593970114710) (lf 3539321) (lf 7231754255613330292744))) (node (node (node (lf 10000375941) (lf 107761535320076) (lf 10000375941) (lf 10000375941)) (lf 62126769446929) (lf 1108016365720846534) (lf 864774698452910104)) (node (node (lf 11879456909) (lf 96767761055776) (lf 11879456909) (lf 11879456909)) (lf 15235326147) (lf 3195139) (lf 16643981356)) (node (node (lf 7969714099905612644488) (lf 130856380121176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 6376005711) (lf 3473723) (lf 963875880890449984)) (node (lf 11476967587) (lf 1008925627905540248) (lf 819738704125280280) (lf 82472499068936))) (node (node (node (lf 9739988966106397196292) (lf 6493992585651732906004) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 12148056213) (lf 7449927759) (lf 819740897712635932)) (node (node (lf 14161240211) (lf 7969849213937586257956) (lf 14161240211) (lf 14161240211)) (lf 98531217821735768159698950) (lf 3195149) (lf 8043645206227906461748)) (node (lf 88521223397525) (lf 53331750363153) (lf 3244369) (lf 14362214486)) (node (lf 1368103) (lf 794715) (lf 12080701492) (lf 7969741112153366380552)))) (node (node (node (node (lf 286739) (lf 8191246156226359771144) (lf 286739) (lf 286739)) (lf 11678343306) (lf 123710025113761) (lf 1106020)) (node (node (lf 385055) (lf 91269531746326) (lf 385055) (lf 385055)) (lf 172627486720026) (lf 1859763) (lf 8486484144393913319452)) (node (node (lf 84023517546408279781031942) (lf 7969849220534656024624) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12101460469257547055112) (lf 3244321) (lf 864791191529979958)) (node (lf 10671579287) (lf 52232641372183) (lf 3482023) (lf 136347495776356))) (node (node (node (lf 1409359877) (lf 7305631306099873546252) (lf 1409359877) (lf 1409359877)) (lf 11879702699) (lf 1892455) (lf 9150287705672744402968)) (node (node (lf 1695919) (lf 8781623039076013375510) (lf 1695919) (lf 1695919)) (lf 175926223028256) (lf 2039929) (lf 105560230330412)) (node (node (lf 10330573015638421454868) (lf 114362363281476) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 14027415749) (lf 3375413) (lf 8043681241621995257920)) (node (lf 123708011454617) (lf 66526426882073) (lf 3359103) (lf 5534689829625983565832))) (node (node (node (lf 13221798021) (lf 5903633724897170210836) (lf 13221798021) (lf 13221798021)) (lf 1466419) (lf 1108016365720617126) (lf 119856968712216)) (node (node (lf 1543675923) (lf 8191237162221244547104) (lf 1543675923) (lf 1543675923)) (lf 8338874188302428700867) (lf 3449251) (lf 119853881704492)) (node (lf 120407060603027) (lf 7449731147) (lf 3408193) (lf 105560633278528)) (node (lf 12013887651) (lf 1117015867454455960) (lf 963853892201398296) (lf 7305631303900850290696))) (node (node (node (lf 7379382255801213173892) (lf 7674701299961603538964) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11437512784544503578662) (lf 131407076245678) (lf 981870486713892892)) (node (node (lf 29138736029701) (lf 7674737337554715590692) (lf 29138736029701) (lf 29138736029701)) (lf 127008023044291) (lf 3244303) (lf 123157382692916)) (node (lf 720662262378037388) (lf 15101206729) (lf 3293533) (lf 14630600794)) (node (lf 10846928735012479320070) (lf 1826911) (lf 900819990092513334) (lf 93467615510536)))) (node (node (node (node (lf 1204357) (lf 118756383326216) (lf 1204357) (lf 1204357)) (lf 24741897609229) (lf 123709555343520) (lf 16643981319)) (node (node (lf 1187975) (lf 7969849206241004863510) (lf 1187975) (lf 1187975)) (lf 532543) (lf 991351) (lf 900818886352863276)) (node (node (lf 7896026205551422750854) (lf 114361021104176) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 119311039013063) (lf 3227941) (lf 119858981978166)) (node (lf 14966841503) (lf 122610110881943) (lf 3539315) (lf 136347495825514))) (node (node (node (lf 2483134469) (lf 90169349013516) (lf 2483134469) (lf 2483134469)) (lf 16040452267) (lf 65427854647335) (lf 83569594957848)) (node (node (lf 3288473613) (lf 96767358402586) (lf 3288473613) (lf 3288473613)) (lf 12953460897) (lf 25233924184) (lf 109958276907052)) (node (node (lf 84122774184073) (lf 8191291226307494019142) (lf 84122774184073) (lf 84122774184073)) (lf 13624713357) (lf 3522869) (lf 123158187999296)) (node (lf 8265006124671624773776) (lf 66526426767385) (lf 3473791) (lf 7969660047360073564168))) (node (node (node (lf 319495) (lf 7305586274501646270484) (lf 319495) (lf 319495)) (lf 12148170915) (lf 1630361895557480490) (lf 10201415704)) (node (node (lf 5570224147) (lf 108862389141536) (lf 5570224147) (lf 5570224147)) (lf 109964384813188) (lf 3383707) (lf 7084369478396991160372)) (node (lf 1286173) (lf 13893198023) (lf 3547567) (lf 123158724870216)) (node (lf 55528894275619) (lf 6107586587) (lf 10470088732) (lf 87970057289736))) (node (node (node (lf 614411) (lf 108861583835156) (lf 614411) (lf 614411)) (lf 1581239) (lf 202317723713616) (lf 6715425576528734748700)) (node (node (lf 6641530511650192507012) (lf 7674728331454972461094) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 8486466157489704943750) (lf 3277077) (lf 12080513076)) (node (lf 87971467526284) (lf 1728595) (lf 3514795) (lf 136354475212896)) (node (lf 1368229) (lf 105784551419033653416149022) (lf 963870384875814966) (lf 7453277314084833198088)))) (node (node (node (node (lf 1335431) (lf 81373255860236) (lf 1335431) (lf 1335431)) (lf 1433647) (lf 7181492323) (lf 1117010364392734806)) (node (node (lf 1302667) (lf 7674728322658879438870) (lf 1302667) (lf 1302667)) (lf 516151) (lf 974951) (lf 864791188308672556)) (node (node (lf 48929945346069) (lf 114361960628286) (lf 48929945346069) (lf 48929945346069)) (lf 936859236700815496) (lf 3309863) (lf 12214681654)) (node (lf 35736342700049) (lf 8191327264458147414166) (lf 3424633) (lf 6051162634893771505672))) (node (node (node (lf 4630814725) (lf 96766418878476) (lf 4630814725) (lf 4630814725)) (lf 1450033) (lf 127008828350631) (lf 7084369463003828371480)) (node (node (lf 3288604689) (lf 118757591285786) (lf 3288604689) (lf 3288604689)) (lf 5033746499) (lf 210014640652350) (lf 819244)) (node (node (lf 14563877013) (lf 114362765934666) (lf 14563877013) (lf 14563877013)) (lf 1613965) (lf 3522871) (lf 12885819456)) (node (lf 6644080675) (lf 136904298930377) (lf 1105931) (lf 5903633718300100444168))) (node (node (node (lf 1368199) (lf 7305631310497920057364) (lf 1368199) (lf 1368199)) (lf 169328347856916) (lf 7584211047) (lf 1116976278525476888)) (node (node (lf 14161191059) (lf 7010528450110397169700) (lf 14161191059) (lf 14161191059)) (lf 56630687899719) (lf 3260681) (lf 8043600170231632674868)) (node (lf 15944730714125) (lf 1712209) (lf 3539273) (lf 136352864600136)) (node (lf 10773348923200854310916) (lf 122060489244874) (lf 7113900043) (lf 6494001586253917896712))) (node (node (node (lf 1663115) (lf 7305604289999667413014) (lf 1663115) (lf 1663115)) (lf 1482905) (lf 974899) (lf 105563585773596)) (node (node (lf 810733705035423876) (lf 118758396592166) (lf 810733705035423876) (lf 810733705035423876)) (lf 40136939708425) (lf 3293463) (lf 8486484157588052852788)) (node (lf 2080595991) (lf 14430134467) (lf 3457383) (lf 15435907174)) (node (lf 1351817) (lf 8265145767599913156766) (lf 963875882433953856) (lf 7969849198544423469064))))) (node (node (node (node (node (lf 286725) (lf 7453376393276635529224) (lf 286725) (lf 286725)) (lf 90068884478223274941366282) (lf 6510223393) (lf 14362402902)) (node (node (lf 702640716170477700) (lf 6493992586751244533782) (lf 702640716170477700) (lf 702640716170477700)) (lf 1116998272919437464) (lf 2023635) (lf 10469802012)) (node (node (lf 47832447000599) (lf 8781505956480817807402) (lf 47832447000599) (lf 47832447000599)) (lf 44535120437257) (lf 3195163) (lf 864791190724673590)) (node (lf 10805829787) (lf 48934106488855) (lf 3285391) (lf 1117010363385987158))) (node (node (node (lf 1597603) (lf 7305604284502109274124) (lf 1597603) (lf 1597603)) (lf 4228243495) (lf 195719848542244) (lf 136348770959472)) (node (node (lf 1695879) (lf 108861718052886) (lf 1695879) (lf 1695879)) (lf 105015575691422) (lf 16712130775) (lf 900825483422728236)) (node (node (lf 48930482233365) (lf 108864805060676) (lf 48930482233365) (lf 48930482233365)) (lf 12175256455500754599946) (lf 3211569) (lf 1116992771199893558)) (node (lf 123705863938201) (lf 1777753) (lf 3187075) (lf 7305541231908302716936))) (node (node (node (lf 13221601413) (lf 108861046964236) (lf 13221601413) (lf 13221601413)) (lf 11215908654132681342992) (lf 1108016365720846502) (lf 9150449835259330035736)) (node (node (lf 10805715081) (lf 104464342564896) (lf 10805715081) (lf 10805715081)) (lf 13624729795) (lf 3227907) (lf 117654858416172)) (node (lf 1269787) (lf 7449747535) (lf 3522875) (lf 9150548936441364922432)) (node (lf 12013838499) (lf 1117015867454570648) (lf 900803497418096664) (lf 5903651732698609958920))) (node (node (node (lf 9740205138888510980100) (lf 6494019607249497178132) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 99517749035156) (lf 7449927727) (lf 864776894657429532)) (node (node (lf 1220629) (lf 104464611000356) (lf 1220629) (lf 1220629)) (lf 127007083520195) (lf 3244301) (lf 109963242962996)) (node (lf 88521223397517) (lf 12396644407632502259728) (lf 3342673) (lf 136353804124246)) (node (lf 30239724199971) (lf 745501) (lf 12080021515) (lf 91268592222216)))) (node (node (node (node (lf 77978150488493595035746308) (lf 108860778528776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 11476942986) (lf 123709622460577) (lf 15436144742)) (node (node (lf 647215) (lf 6494019608349008805910) (lf 647215) (lf 647215)) (lf 172626681348122) (lf 1728691) (lf 981870488190664732)) (node (node (lf 6715326495144419672198) (lf 104465416306736) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12101460473106039095304) (lf 3277089) (lf 9150449851752004452406)) (node (lf 14966579355) (lf 103367511432038939215151126) (lf 3359091) (lf 136347495825508))) (node (node (node (lf 2483101701) (lf 8191075021639542636556) (lf 2483101701) (lf 2483101701)) (lf 16040468655) (lf 61029808365607) (lf 819738698689380376)) (node (node (lf 7600842271574581133446) (lf 122055857782806) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 175926222913568) (lf 206716307161176) (lf 105560632983596)) (node (node (lf 10330573011789929414664) (lf 118760409858116) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 1712331) (lf 3391797) (lf 900825485704495168)) (node (lf 7084274890716363292816) (lf 66526963769417) (lf 3383707) (lf 5903624711100845686792))) (node (node (node (lf 1105927) (lf 6051207677487115059220) (lf 1105927) (lf 1105927)) (lf 3691421747) (lf 61030076604459) (lf 123155503644696)) (node (node (lf 5570207763) (lf 107762877497376) (lf 5570207763) (lf 5570207763)) (lf 1613893) (lf 3482023) (lf 119854284357676)) (node (lf 711654513434574986) (lf 6375989319) (lf 3440961) (lf 1116998268758032448)) (node (lf 15235113123) (lf 1794139) (lf 1008889888475185176) (lf 7453205256490795139080))) (node (node (node (lf 106507) (lf 7969849205141493235732) (lf 106507) (lf 106507)) (lf 11437512784544503578646) (lf 16040706222) (lf 85769020866588)) (node (node (lf 10182728842672787832836) (lf 114360215797796) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 7896134315035445444742) (lf 3260687) (lf 12080414772)) (node (lf 87971467575444) (lf 14027399313) (lf 3277151) (lf 14630649946)) (node (lf 10847144907794593103878) (lf 6510338127) (lf 12214919222) (lf 7010555456314998652936)))) (node (node (node (node (lf 1335429) (lf 8781623031379431981064) (lf 1335429) (lf 1335429)) (lf 26941055082509) (lf 1859683) (lf 16644104312)) (node (node (lf 1302673) (lf 104463671476246) (lf 1302673) (lf 1302673)) (lf 4362592311) (lf 8121147495) (lf 12080021548)) (node (node (lf 1253401) (lf 107764890763326) (lf 1253401) (lf 1253401)) (lf 119310502125705) (lf 3162407) (lf 123157516910646)) (node (lf 1318945) (lf 135804250415303) (lf 3252619) (lf 5460866824533992112136))) (node (node (node (lf 4630618117) (lf 7010528436916257636364) (lf 4630618117) (lf 4630618117)) (lf 16040452263) (lf 13208400242012121219142) (lf 83569997611032)) (node (node (lf 2214731785) (lf 107762474844186) (lf 2214731785) (lf 2214731785)) (lf 106115624206496) (lf 16712122584) (lf 14362001452)) (node (node (lf 10268893333) (lf 114362497499206) (lf 10268893333) (lf 10268893333)) (lf 1712325) (lf 3359031) (lf 12885721152)) (node (lf 8265006124671624741008) (lf 123709622509769) (lf 3506559) (lf 8191020976244990836744))) (node (node (node (lf 581639) (lf 7969669061156398088212) (lf 581639) (lf 581639)) (lf 12148170899) (lf 1957999) (lf 10201464856)) (node (node (lf 10134659219) (lf 114359947362336) (lf 10134659219) (lf 10134659219)) (lf 47833655337027) (lf 3178761) (lf 7379517383576880857140)) (node (lf 18143888236565) (lf 16040714443) (lf 3162439) (lf 13422592072)) (node (lf 55528894341157) (lf 52232909905947) (lf 963856091224653852) (lf 6272631650169745866760))) (node (node (node (lf 1155211) (lf 114359142055956) (lf 1155211) (lf 1155211)) (lf 1499289) (lf 202317723713584) (lf 98966515908636)) (node (node (lf 702645114753925252) (lf 108862791794726) (lf 702645114753925252) (lf 702645114753925252)) (lf 1646665) (lf 3162391) (lf 136351522422836)) (node (lf 2214846491) (lf 5839151171) (lf 3375461) (lf 868452)) (node (lf 1450151) (lf 123710025195735) (lf 1116992772206690358) (lf 7969786148149640167432)))) (node (node (node (node (lf 1597575) (lf 6051207673089068548108) (lf 1597575) (lf 1597575)) (lf 3288719403) (lf 15504007363) (lf 136348502524004)) (node (node (lf 1433739) (lf 8191237156723686408214) (lf 1433739) (lf 1433739)) (lf 105565935550638) (lf 974935) (lf 900819985864507436)) (node (node (lf 18143619768329) (lf 118760007204926) (lf 18143619768329) (lf 18143619768329)) (lf 972888033719779464) (lf 3195179) (lf 12214730806)) (node (lf 53330676293657) (lf 9076798002144061571222) (lf 3449251) (lf 6124949611188743929864))) (node (node (node (lf 9463472261) (lf 7969849200743446724620) (lf 9463472261) (lf 9463472261)) (lf 35737416622125) (lf 135805726941383) (lf 100065759117336)) (node (node (lf 5436219409) (lf 90170691190816) (lf 5436219409) (lf 5436219409)) (lf 5570650179) (lf 210014640521278) (lf 15435874348)) (node (node (lf 10805780617) (lf 118761215164496) (lf 10805780617) (lf 10805780617)) (lf 114362766885004) (lf 3359035) (lf 136352327729216)) (node (lf 2886000675) (lf 123709622395033) (lf 117656804573195) (lf 6493929528659879837704))) (node (node (node (lf 1630343) (lf 7969714097152671875092) (lf 1630343) (lf 1630343)) (lf 169328347742228) (lf 7584210991) (lf 83570400772120)) (node (node (lf 10403111059) (lf 93469494558756) (lf 10403111059) (lf 10403111059)) (lf 56630687883331) (lf 3293449) (lf 819754095744565300)) (node (lf 1946378261) (lf 53331750412361) (lf 3162443) (lf 119861129461846)) (node (lf 12148056227) (lf 122060489244826) (lf 136348502523948) (lf 7231871349203642138632))) (node (node (node (lf 1155085) (lf 7305631311597431685142) (lf 1155085) (lf 1155085)) (lf 2039989) (lf 811059) (lf 8043645193033766928412)) (node (node (lf 1237015) (lf 7010555475006696325162) (lf 1237015) (lf 1237015)) (lf 48933703852103) (lf 3326231) (lf 981883682330198068)) (node (lf 4228112411) (lf 14430134419) (lf 3359083) (lf 917610)) (node (lf 1450121) (lf 1008928926708908190) (lf 1116998269764829248) (lf 104462731952136))))) (node (node (node (node (node (lf 286727) (lf 7674737322161552801800) (lf 286727) (lf 286727)) (lf 95668988559498) (lf 123710025179345) (lf 14362001419)) (node (node (lf 139271) (lf 7305649325995941199894) (lf 139271) (lf 139271)) (lf 4228210715) (lf 2023603) (lf 136349911810076)) (node (node (lf 84022336846697872777953286) (lf 114360618450986) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 48933166948361) (lf 3244315) (lf 8486367065097252634678)) (node (lf 10805829783) (lf 52232641470535) (lf 3375473) (lf 119853881786458))) (node (node (node (lf 7158066364012550996100) (lf 7969687071156861091852) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 7449468967) (lf 1603336999258325028) (lf 702645107706527768)) (node (node (lf 1433759) (lf 114359276273686) (lf 1433759) (lf 1433759)) (lf 1581121) (lf 16712130743) (lf 12885426220)) (node (node (lf 48929945329673) (lf 111063828348996) (lf 48929945329673) (lf 48929945329673)) (lf 14698504387) (lf 3244337) (lf 1035927977370370102)) (node (lf 123705863938193) (lf 66526426882121) (lf 3219847) (lf 8190984947447971807240))) (node (node (node (lf 11074183301) (lf 114358605185036) (lf 11074183301) (lf 11074183301)) (lf 11216124826914795126800) (lf 1071983720075411622) (lf 109961363914776)) (node (node (lf 14026940553) (lf 7305793446681575456800) (lf 14026940553) (lf 14026940553)) (lf 14161600707) (lf 3260675) (lf 1117010363385823276)) (node (lf 85232590831888008332066826) (lf 5302214727) (lf 3350935) (lf 981890278594658368)) (node (lf 15235063971) (lf 1117012018962432152) (lf 10201653272) (lf 7305604282303086018568))) (node (node (node (lf 13490004101) (lf 7010555462912068419604) (lf 13490004101) (lf 13490004101)) (lf 1499191) (lf 16040902862) (lf 10469343260)) (node (node (lf 29138736029715) (lf 7305793448880598712356) (lf 29138736029715) (lf 29138736029715)) (lf 127007486189767) (lf 3162383) (lf 117659824472116)) (node (lf 86322065875085) (lf 12396716473473078722576) (lf 3277139) (lf 123159932829786)) (node (lf 56628540137507) (lf 794653) (lf 963869285364187188) (lf 6494019600652427411464)))) (node (node (node (node (lf 1106053) (lf 111059801817096) (lf 1106053) (lf 1106053)) (lf 26941055131685) (lf 123709958062240) (lf 1138794)) (node (node (lf 81605370723245044590002182) (lf 7305703369191469744150) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 1564735) (lf 135255098540210) (lf 819754091852234796)) (node (node (lf 7896026202252887867526) (lf 7674728336952530599984) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12101460473106039078920) (lf 3178789) (lf 109963377180726)) (node (lf 12819095703) (lf 119311441748167) (lf 3391859) (lf 1117019159479009382))) (node (node (node (lf 4630585349) (lf 87970325725196) (lf 4630585349) (lf 4630585349)) (lf 11745452199) (lf 56631493189671) (lf 864774695634173976)) (node (node (lf 1140957193) (lf 130851950936086) (lf 1140957193) (lf 1140957193)) (lf 12953575601) (lf 25233924214) (lf 1116998268757737516)) (node (node (lf 10330573015638421454856) (lf 122058944790596) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 14027415693) (lf 3424565) (lf 117660629778496)) (node (lf 8264866511433774596240) (lf 53332287234073) (lf 3408255) (lf 7010429355525432049672))) (node (node (node (lf 73735) (lf 6493929535256949604372) (lf 73735) (lf 73735)) (lf 434227) (lf 1630363545429098570) (lf 10201366552)) (node (node (lf 1812127763) (lf 7674737335355692335136) (lf 1812127763) (lf 1812127763)) (lf 13490495683) (lf 3514795) (lf 7114358828)) (node (lf 8043492070650799079562) (lf 7449862223) (lf 3473729) (lf 1116998268758081600)) (node (lf 8338730055520019054755) (lf 6376087635) (lf 83571944325144) (lf 7969714090555602108424))) (node (node (node (lf 221195) (lf 104463537258516) (lf 221195) (lf 221195)) (lf 11437512780695877238806) (lf 131407076245678) (lf 85769423519772)) (node (node (lf 99516339626131) (lf 7969849215037097885734) (lf 99516339626131) (lf 99516339626131)) (lf 8486466154191170060422) (lf 3293455) (lf 126455917625396)) (node (lf 87971467575436) (lf 123709085524113) (lf 3318163) (lf 136354072559706)) (node (lf 15503515811) (lf 6376087639) (lf 12214255627) (lf 7231916385199915925512)))) (node (node (node (node (lf 1597573) (lf 122054918258696) (lf 1597573) (lf 1597573)) (lf 1351106279510458404) (lf 6913040483) (lf 16643981323)) (node (node (lf 1433745) (lf 8781505945485701529622) (lf 1433745) (lf 1433745)) (lf 4362592303) (lf 8121147479) (lf 981883680853491756)) (node (node (lf 18143619768341) (lf 108864402407486) (lf 18143619768341) (lf 18143619768341)) (lf 119310502109321) (lf 3211559) (lf 12214632502)) (node (lf 35736342749209) (lf 119311441649815) (lf 3375481) (lf 5682227753418909384712))) (node (node (node (lf 2483200005) (lf 93467883945996) (lf 2483200005) (lf 2483200005)) (lf 16040583343) (lf 13208400242012121219110) (lf 1116976278525018136)) (node (node (lf 3288473609) (lf 108861986488346) (lf 3288473609) (lf 3288473609)) (lf 4765294659) (lf 7449862207) (lf 14630469676)) (node (node (lf 14563877015) (lf 118760544075846) (lf 14563877015) (lf 14563877015)) (lf 14027366541) (lf 3408183) (lf 126456722931776)) (node (lf 8265006124671490523280) (lf 136904298930391) (lf 3539327) (lf 81372987424776))) (node (node (node (lf 1122439) (lf 82473304375316) (lf 1122439) (lf 1122439)) (lf 1482805) (lf 62129856929895) (lf 136349643374616)) (node (node (lf 10403094675) (lf 118757993938976) (lf 10403094675) (lf 10403094675)) (lf 56629748359235) (lf 3211529) (lf 100067638165556)) (node (lf 18143888236557) (lf 16040714439) (lf 3342663) (lf 13422641224)) (node (lf 55528894275589) (lf 52232909840411) (lf 1116978478555529244) (lf 6493992579054663139336))) (node (node (node (lf 1269899) (lf 118757188632596) (lf 1269899) (lf 1269899)) (lf 2039991) (lf 202317723467824) (lf 100066027552796)) (node (node (lf 810733705035423890) (lf 7674755353052736733222) (lf 810733705035423890) (lf 810733705035423890)) (lf 44535120453701) (lf 3211543) (lf 963869283820683316)) (node (lf 2214846487) (lf 12470404365078690807826) (lf 3391845) (lf 917604)) (node (lf 1368201) (lf 122610245099727) (lf 12886007872) (lf 96766150443016)))) (node (node (node (node (lf 1597579) (lf 6272568601973985820684) (lf 1597579) (lf 1597579)) (lf 3288719399) (lf 15504007331) (lf 7517061127)) (node (node (lf 1695883) (lf 107762206408726) (lf 1695883) (lf 1695883)) (lf 105565935550622) (lf 974903) (lf 12214255660)) (node (node (lf 48930482233367) (lf 130854635290686) (lf 48930482233367) (lf 48930482233367)) (lf 972891882211819656) (lf 3244331) (lf 136351656640566)) (node (lf 87046200935750735069642768) (lf 9076770979996205891734) (lf 3473785) (lf 6272523563778688778248))) (node (node (node (lf 10000343173) (lf 104463000387596) (lf 10000343173) (lf 10000343173)) (lf 35737416605713) (lf 131407143297191) (lf 819738701776470040)) (node (node (lf 9731940489) (lf 91270202834976) (lf 9731940489) (lf 9731940489)) (lf 13356277955) (lf 210014103650366) (lf 868396)) (node (node (lf 119307817394313) (lf 122059750096976) (lf 119307817394313) (lf 119307817394313)) (lf 5436465227) (lf 3391803) (lf 8486466149786613104704)) (node (lf 3422871587) (lf 136904298930329) (lf 702645113813434392) (lf 7305586267904576503816))) (node (node (node (lf 1122313) (lf 87970862596116) (lf 1122313) (lf 1122313)) (lf 12148170917) (lf 7449960551) (lf 1116976278525526040)) (node (node (lf 14161207443) (lf 7010555471708161441828) (lf 14161207443) (lf 14161207443)) (lf 56630687948871) (lf 3326217) (lf 7379562419573154644020)) (node (lf 18143888187405) (lf 62128917192783) (lf 3195211) (lf 126458199326806)) (node (lf 12148056197) (lf 122060489179290) (lf 136348770959404) (lf 7305658325498614562824))) (node (node (node (lf 80999653353768227677749252) (lf 7969714098252183502870) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 1581209) (lf 679987) (lf 117658213859356)) (node (node (lf 30238247673875) (lf 96768432144426) (lf 30238247673875) (lf 30238247673875)) (lf 44535120453641) (lf 3408153) (lf 7379562420672666271798)) (node (lf 4228112407) (lf 14698569923) (lf 3391851) (lf 16643981418)) (node (lf 96768164659336) (lf 1843297) (lf 13422878792) (lf 7453367386077380771848))))))
set_option maxRecDepth 524288 in
private def p14436 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x84c1078838906320c410888de8b23106421244a1894216422a1c56d0a85270e24c89c292b325642d849c384da12c426885a293830de41f049bf86d6104a4dec07500ee05ba0e6c5030b61072e0e581cd091d0d4e02981b906a50d2603983490a3526ee05980bb0f3107660dc81d89287126c25d45ab8b56165a47dc94311f610c449b49b992a212ba4d6c059135926de20c8428936b15cc22849b388ea26c6266859e935f069c4a449ab894a26aa4d6c05d073526ae1db84b4819302bc01480c902a60202294c4c109ad04fe0288528818b031409f806a9353026404b846c8227062c06e8112934f08c42a64905840611644824979853625e24d2c4170849268e1bc83dc81f7035c0a640f781f6004c07b49a188b212ea4c9c53304b126060ca840e92ff093414a826c834f16d415541a1834e068405645ad849e0a322c0c07300e216b22b9c5730b0116b620c84528b5313ac00481ec862301d406080ac83670afc18882ec819303240d945a7831603740a640e181c205322d2c17f04d2041a2cec37907ea0f6a21ec4d500c910e621c843d091d04ce06a813301e9155626a83430a3508de0c8810c8367102c0d94193832608da284c19f0102138c28442c385860b4a11bc2370aa916564c9819e8b27093c144450784b214b42a582a889e70424283814681db03b4279800c85e70afc17941c5838a07822c6c4d900c9162e06a810c8b0b1364031458392fe018a2bec55105550b0e16182c1091d15ee29a852a8ae3087c122c0b300660854122404784c6011c07c418383062602122c06d048915be03685a889f7014c27d42af844a0aba2aec1770add1476111851c838f0c240e34065809e0192031c04f00c507ae02981ea810701b4041420580e208120a3c06f028d01fe036807e85c3015417042e380aa0b8a084c0510211041e0288106864b01cc192408180da0202281c59d0a0515662ce85588a73167429c45018b3a1402261c5950985144e2ca85128a37169428d43538b4a0d4a2a9c5a50ab915462a985508a8b154c2a245338aa614ca2b6c58b0b0515ae2c5857a898b16b426245678b5a15f22a3c5470ae115962a3856486ef16141bb45118b0a15b2286c5850a1913062d384c0898f169c28844818b261202262c58d09010fa62b583e886ef159c1bb400d898e0032261c4c500191306261800c86a71304006413d831204f2117c079045d081e03c8206841301e4104420b80f2082a106c0790419043602c810c82230164088411380b2044a035c05700d5021603a8084821f0164087414f80ee053a0a6c07702990bbe02e82ee85e3017417842ed80ba0bb2162c2c506a506de02081b68a43162c290499f82a603d24b7c0b712dd261e20681b093030fbc1f8810a85e701741794955857e0b4a4a7c2e9073d13b603c895483db014c0f6408f89da023a1dec3bd082516a64c3808289e71614279458f859e0c6a2afc5a70abd14a6047852902110ca603d8328855f05f403782ae800709a400142af819e09a408542a1855e0a82278c4f1011d139e04784e70b4a1354032456f809e0474084451b89ce023a27dc94f03d913762d4858f09010016027802d00c5000e02780030ade146c0f5800b000a2602001c04f09ba13ec001450789f2141a4c1c00d011e260c26145578a8e155a4c3c987011d13a6274808e933b16d4156499b85260aa229fc5a90a7d16d62b9854c8b37124c25745738b3a166a277c4ef011d15a62b485730b69266608b825a932f093c12d4995849e09624bac25105360a2a2d5c5ad0b5625d24bec0bf12f904f609e82b1018a06b228cc5950a31264e28584d98b2a13624b7c05312dd042e028808f0a52042a29ec5ad0a792646064840d0369263e0368215010526364b684ae92df00ac031457592de12ba271c5a709c5148e29182468a4b25342ba451d80e2014c0de8525040a145c2d3851c9317014c2924989811e02044c3c4e70b4a13824bec075007a0212275c4eb011d14960de81ec8007018c0018106848b01fc12284e30b4e149227cc59509f114a627c859509d51326264852889eb169427a451592fa14524c2c5a50a2914162d385049307169c2744981820e018c4bfc4f512fb169426a497b8992146a2bfc5a90afd253e28d808f099213ba2c4c2450a47023c29185a509cd133626685888a77124c26984ba82a301dc0a8429f8926253a14ec29f014e0a72268c4d10a7525864b0853c92f325a4269c4d30b5525de24a84ac92eb124c25e495d92ba14f24b9c24f12e312c44b7c25b12db1664296c5a90a59132e2cd84cb0a9a0aa2269c4d30b2e12c24b5c493096125a624f84bc92cf0aac13689658a9214d62d685348a5f14bc15584cb0a99258e2d589618b5a14aa4afc24d04b51646082826c8a07164424044cf899e140a4aec5ad0b2d256e0d4841292b3132c29c826c8463167429742078462081a121c24303360ab2117c22f0411161e25c84730b5616b42c34957893e158614a826a838f0bf440641c5838a071c247435380ba0d4c176455586b202b20dbc0c500ae04fc18b806a836306dc04a81b087430d942aa85a50ac10e6e1d0848507352556119820a92a712bc21289518b3215de2d4857681c7036c071816c929f12bc25d8597129b16b42d5494b892e0eac2584949893212c24a3c24108ed251612882910511) (q (ReplayFast.packedGroup 6 0x1012005c10b00ba015c406801d07d60654085841100ae034419c800b0f290346085801d00b2015c068838b0f85034617a83630276007406883c70032003c07a83eb032a10440508339065a05bc2ce815089e3065402b804d0aae13c44dd80b10f41155e10f880685c70d3405280a300ae155c171842b086211bc40c43bf85ee200a068c3b70c09002e085836300ae0064007800b077e09f401ac0f90f6d002e3f8810b00ae200c058806d003a0d8c085880502f227841c5834d074a015c02682b7006a15bc0fc87f70f6e087c09d84f101a2155c005456f806a02c41a681790146015c026801b0fb208243f58223042615ba403c2230fcd2016085805b00ae1f922cac15307b304740b4c59500c5042e08583d902d200bc182810b06c6007417a805d00b20064007813b114a24d40c089d70ff20ffc46980b5023a018c26d850d133e067a3fcc40d13ad05a63f8810b00ba2492085c2ff05f61fc449582fb0fe2042c1b182fb0fe205a420687f9023a23320b4c7f905fe0bec3f8836305ea01644388169023a227a0b4c9d702d223a413189668ff30d8c3f882fb0b8e04ec438410b80b2227a005c2e30016079c08547f185ea158a3efc20312891e9622d829512850d8e0bf83630f4a0d8c02e83350f7d1f2e17a89d68f8f017402b880c85fb015c2b882fc8f7f249418389368f63275c0bf4571860215c20bfc05d00ae1ec40e387bf02fe201a3dfc30110211ec6219817f0ae30bfc49e444b8146024c1598248803b0074225857105fe0c0449e87a585f60c0419a892c8bfb06f427d4571803a112c02e8483003a01742b889368b57088c4c5457188960c1c02e83351249157e31182410bf905fe02e8482800705fc001444b803a017402b844b101a015c17ec81300ae0bf440844f38b56166a225c01d06c7015c409833500ba015c40682f980ae0be4401401d89e6015c00e8363080e205a1b1c01d06c60bd422582f700ae158c401444b803a101602b881086c7015c00e805d10190076279844b080a007417d830500ba01641b18407081a228c468813b023a171a1b1c05d00b200640078933114204ec20480f901ea233c1318153016a04740bb855f11d50076225813b089613cc2028571080e102400e8363016a0bd402e80590032003c07c80f504c6054c2b187b105fe22643d288e68f6302d402c889b11d21e960bb855e803b0bd402e801d001e0b4c46382ff119115c617a892f0ac7007400782d28abf1654002436385ea007400782d300ba01642af82ff1246226420483628abf157c494889b08120474464455f880e103444e811d119513ce202860889df1664296895e890724d4184893688970f6417a80a50126278c17f830110ee21d443c81c1880e0dc20dfc1c1037e1312223c4ad098a165a202c3ff080910ce02b8812880b10140b182f5014a024c02b8371102106be2448483073d03fe02b81fe81a3087c02684e909de158c260897b086610bc06880d303d6131407f8597095a17420b4c13b0142024c02d88c911e60d740d782b302d2243c15381530ae22102202c163080a0bd402e89d712691016180840502c60bd44ed80a50126157c1b8893c880b058c17a80a501260dc443a425d8a5a09721ecc05d10e50d862258483088d0d76050809313d10a864ed83c082c7058c15082f513b60d841e0835c87930f24458815b10550f260af815510490d76184805d126d0a860b1830506120d8417a82a1022a0d721b1c11d118d0d764ed805d003a003c1e582d312410a860b1836106c60a842e383830612017402c88a5126e21cc0a0802b0196234c2c1855c8543058c18483610b8e017409d893682c7276c0b18269875a18520b1c36100ae0174405826906ba0d8c17a89db1012058c08a813b02821ec43e582a1055f0e0c1e042a180ae017402c87bf02ee032c02d87df0146028409f8225043e1fe415087f084d3015c02e807300de20143e383d913c9058e02e836100ae202402d87df00b21efc1ae836305ea276c050809307920e0c20287cb035e06d415887f902fe09a411282af0f8e05940b187a50f6201b4065810a87fb06e42b1436185fe0bf41ae82f513b60294050805713ba204c4f58383079604541fe82ff00ae276c17a82fd1026157c3db89e113ba13cc4ef814106c1157e09d83ca89e705dc1e680cb09e604243e484f707b2157c4f3880e93d7015c17f82fd10260bd41e049e9828206d24f3c2bb06492796050801902a11f162ee85e903aa18723ccc52d04b11e5e3cb879902b61f123cbc15f02aa1e5a4f1c0570f6d278602c80570f85277e02b87d281ff040c07f898293bb017402b893905fe205a1b0c5cd06c2173a283c24d0a0d269603a89a4902b017402b8815086220222c3c49b08b6161a4edc2810146024c124805b00ae09f44ecc96703fd275e052809306e1275614a896913a70aa44e6c5510b6d259e007801b03c1215e08e812310ad16364e685c68ac7087c27d436582f605f44b340bf86ca16342b1403d807a02fc03544f382f6033c0aa811709e5159e2b3852a93a31bb434280e90c9d273e02c80570356050a4e6c5d301d2178a4e5c5990aee108a4e4c4190845271e22b841b089d264e20c842500eb264c2bc401180f601d400f801105a60cf203bc07500ee05c24a7c4a9129d271614d829e91bf20fc10988e49073) (ReplayFast.packedGroup 6 0xc417f89d7114d002e0028003001600740188407081a0164026807302f222b2039c05911010136206805911020bec02c804d113e016419b8822809b048c05a802b07fe057c0b4403180b2015c00287c2803b00144f08003000a016417f88a6800b000c00282fb05fe1fc449580b105ea1fe417a80a501260dc400580050232000c17d802b0fe202c406583ff080e233405a810b020d00163f880b10016000c002811705ea015c00e835b00ae20443fc87d2800b00142e3401b89a612e2002c2f50ac600140588141022a002c065800300b6015c0268063019201cc00d89df02ee034419780310fba1fbc3d1821f0176057c1b184e3010500c617a832f02ee032c02b804d056e00e44ed8031011a022404184e301021ea2018c32f02ee016c02b80310f3a1e8410f80bb011500c602d8057009a00c43f240d1822a050403989df01960ffc2038143056e00e40bb8057065e0344044834d02761e9a068c05b00ae013406887db00621e82068c1770196016c02b80bb02761e7406887a6828705dc02d80570fba1fbc400821f01760e2c1a6813e8037000c0588005019201cc0318141022a002c06580a300b6015c026801b02861f343f087ff0fe605dc15b80390176087c04181bd04121fa20b1c177017604fa0a1c00301620014064806300160bd419c89d700e6050408a8057080e050c0bb81810fa1050e0518057003608243e9805b00ae1f9415d834700ae013401884f10f4e0e2c17140d183020e2c05d821f027d01ce068807300ae0cbc40740d180da015c3d4408389ee020c27440c9800a0342045c0cb055e04fa041c2d90211018e051809304fe0922002c0b10282000c17d80630116001419b88cc800b022c058814100b622fc0458003001600ac05880cb0106050408a804d105e02bc00281f91179020e045806301620504001800b010602bc05b882881070bd40a081150196029404988c312de135427a80c901060704416408392de135c271802b0106032c4b784d509ea169400d8211118a081c460408b80c6000c17d800b022a02c404580b50056160c17a80cb0aba276c157408b82ee02d4015811501960ffc203810b0276022c0648848820f05dc065810709f2142c0cf815f1085042e05a83370b06041e064892e811702d42c140638006002c01580b102820454083808b016a042c0a1806305fe0bec02d88f30196029405084d509ea154c064855d11f20e0c16a82d906660fec47b83cd0649050e0a180b505fe0bec01580cb009a24ac47680630372135426b84f50666157449d82d500e613020a1c04d02860bfc0fc8912828705dc05a80cb12de087c26a84d909ea26142ae82db05b216a2085c2ff108e02d401582f500c6057c150400580da0012045c2ff11a900160dc808b000a0b54294408b837201b4057800509aa13d44c2835302120b5c04581ec820f0ffc0a082ff0126003c46a810702a6057c0428846820f05dc05a802b07b102c600182fd0162000c17d8301125a000c083800b0162042c180833711ae0ffc08c802b028605dc05a80a1003216540a6414380ae039402c814302d616fc0af8155104d042e08380030162002c08c840b135a042c2e5838b02c5042e00580e5020e273c20589ad032a0ffc00180b106020464065816303020d341c580c9021616f42fd84fd0a8e12cc1f985a30aa20aac1568295052e02dc0c1416380060c044a0410b8716042a083c2f50f6102c600182fd001610cc08d8003070a02c4083816f081606944d685d504d20f9430c410b8506186a083c05d00b2172c1cd840b020d02c608d838501ca017402c80570286172c1cd810707ea0be419b89e50161041e2e689db075a1742058c0e500ae1e5c0b585be806300c403680cb02ee020405884e509c213e4261851b03ca041a064c18107160422001c10b00ba112c48880030786042c00587c7019201740b140c98792032c08c80b70142017402d804d0906211419588f51262087c4b784d509ae13d427185a5122e0ac4064893903020d22001c2f500161f1c08587f90005091610a81b9043e09141ae82a709ca144c28c81d903d6095c133828486bb085403f40038282112c1e481190b72000c158835d0812046402e805b009a23d449a89111272087c05c896f03021552001c3c900ba016c47a89351222245c10f80b900050f0e08587c700ba0bd43df87f902fd0f0612082ac82ff2494182893482c7120c19b87be8217042c02e88d28217042c0b187c70a12002c05a802b080a0f220b1c3ff02c5042e28483c10f8e002c02c805d114205dc0658123016a00ac17a817f00c60f6426a83ff09ea15741c1810b07850a860bb80cb024602d426a84db09ea14342ae819f07060ffc15045098016054c284801901420532284c15500ba22da202c17707b1100e0bb80b507b10f061e081770793016402e88a487830bd4052809307820dc207fc05b01fd0f063e3800b024602d401583c10b0a142a1e0c3ff0f8e002c09180b50142017400c819f02a60ce40a683c882c7100c0b1408182be02020dec071037a13021b1c031010302c40404269874a017402c860507360fd40b7c9db04d2182209dc15f0a11042e14183c08017002c3e587f10216034602e8057101a007640182f71021002e08587f106c6017402b800b101a015c4018057003a10343e9401d85ee))) (q (ReplayFast.packedGroup 6 0x1f863f08213041e20823f0c81d04222212273c4e70d85199e318866701d21a5231dc2930c751dce4cc82aa818f031c3b943bf85fe0efa012c015004a0b4a3ebc94912ba25123d0c2130422218a3cfc4870916110a3cdc79f0fae1e6c10787a08faf084410987d6811b121c04647d5820a21323cfc79f0faa08543f3414d87c205341ed47338e660f9c33d47dd8526141e28386188f831f0430c47db8932263416a47d988fa09623e9c1a9081d1ef610f81ec86870d0c05c429f85260a7a0d3c499034d0b4603382d106410a36127820305190f8e20d845707c5013602683da871b12741c684bc8f470a6c12882888d8f116422840338a2e138c019458981ae036c1ee4327864e0b2a282c4a907f615ec01340af815e0192119c23304110d461a882f088ef1e8c23b44f989f204a408e889089f313e43de41478a0a051a27cc11f0fe9053e1e6814e85170944145418d932e1a620a6c18d029906460c88110873318dc1cc86c6898701c410e820f0b11004e088810f012a004c035426f80a2014c137437589f2130c1ba80ca826b04d43e8c0d5021d063e0c7811083c3012c0f0457b883a0bac22441cd839a12f2273c63107621ae21b1c56f0d85070e22c81c3056a08ec1b14347893e15ea170c49f12b225a2027c04f09cd0aee1a382bb05c11f063e0854a8f9f02dc03247cb8f9612ac1e247cd820e273430c47cb93b618523e3c5a30aa21862142c4ab050917ee2fd82950be51f0629f87b28f7f0f9c2e947b3849e0a2a00dc43100351ec617d892a8f5305144ba47a788ea1e8e4d884ae8f3b045c15547998232045c3e94797849e13123cac02d017110f6016835308790d061a080b88ac30164454436584a21582019c0b300650916057824482eb05d41b24773807e01aa0d3c1a7095d1dc6127876b81d225c23b3c0a7015211b23b2c29306d905460c28150842f080c10b475387ea268a2b3c56708a11c8e10782a8834b12a40d2410b821623f2381c10b11fa20d410a88da8db30d842b182c48b53052c2d446838456082a0e1c28f053d062e0e1820c81bb062c06e810c82131a0c42e87b3023a2152065c0cb02111a0e34187c1024621fa341c11702321f3a297c52f04b1192e29f84dd07aa0a2a324c49f12fd186614982aa8af70b542bd897e829305241ee41c9840607222dec2930b7917fe15f85c48bc3242c471820f1201173607780268b8b094c12a80268b7f191c1d88752850f242448e8287117516f614d870c875f195c1d787728b730a4c27945858b0a1cf22d9c29b0e0116b629c85b081b3036406d848e8a13124c28441c9932a0a4c0e445a987020f722d2c2950a7516561d586548b0b1cbc1d586408b071ac41d986308afb1d5c1d986528ae30ecc324456f8d6a0eac31845698ec20eac3294563895211122afc7650cae0ea43ad4399820a1a8a11bc39f046e0e622aec097012a0a8a2abc33b02e1155615f82ee8aa710642274319876a0c622a3c295055114a622c89b312d5001616680048a33127c288c29508b209041b64509893a127c3914507939a12ea27ec295055e086227bc4a309e30eec25a44ef877626fa1dec36b0779107e254848f0063107401843fb883e0fea1c6c569071901d603a89b689d307740ef802689cb093424f850286330ba418c44e183be099217ec49905f9136e25689510b210b8e14a845905c50fce047851107e5136612089d289a711640b5446783aa119a265c14502d91306083896305a912e624e849f0db105ae0b5848388321142234c24d089707544c943698482251c22582a8852f0da414b4467849a26921d7c3af0eb5112e266854e81bf037c0874447808a05c2219c4590431102e1208474880f116424f84b8880b1164120836287f707bc2244041808207fa1f1c9b5095d0f6622c829e8793000c2e243c38836115c22843a38892110c0f8846c8137024404d81b513790e2e24c84970e050dc62af85dc818305b40b880c103690db64e984ba86c726cc2cd435d8ee20f8c3b5434983aa124c1a443558482075428343498b36254c2cc847d0f31070608683a2818703a40cc81c0810b010c0618084866f0f9437443338e260f8c38a432f8d6e0f8c35c432986520f8c1f2868286531d9c1f38680864b132c2574313852a141a180c9b913910bf6126844685f30f9c3b942e393a6086216cc0a703590b5e0ea82d5849a0962056c3550159070614a81c0859312a422142b188be250a157c57d0b6d06f60de84b0855b000c30042a7852a26ba150c023002e03e214bc36d015909a60ca82aa84bb0dec013422f933a12c210cc49f052a12ea103c2c9065107962548398839325842c941c7932e25b42cd41c18a5e257a0dec25d0b3106961be848e830716b44b0899482ff116429d416f89de25220b5c56d0b6612ea0b4c45b1285057e00185e08287000c2ff413b86260d8205fc459138902e605c80be8267127c4bc410b907220c2044c35b011100ce019898e820f0a544b440d180de01c42d640c983aa086205ac36b12b502c6009802305a5023624584488117192c1f2862881130bfc0bf4083810620440e38812810715c42414081807e04ca026c18d01f500c620f80268037124c00d401d839208ba005c467015611a2002c495082e272c257400380b2000c002800b13c20c04454400b80160164002800305ea) (q (ReplayFast.packedGroup 6 0xbc079800300b217442eb861b0bd203a402782730bea1f143ea404f83f200d2023c00300b2015c1598108806b00bc02b805b13b100be13c800280530fac3e940098fca1eac3d8400588ae102a001c0630b8e050c0028009076a18140018105005217b413885e28053000c014811d022e018c02b8019001e095c01a4029820200141d285710bed006e4c284d50f9d002600185f700c6028404980190c1206d40ce8009008e04040528005074a17dc02d80570c1a1254094400980ae1e6442f400380b601644458003014a1832001c05900ae1f0c00285f700e606740cb819b0202018c02e80590032048c0048003005a006c4298047110d006e1d2801a8007001408083a50006019426b84df098e1594014801b00c6017402c8019001e214c02380f9110e095c0ec4029828600143048101074a17dc24a84b10b3e1334001805d00b20dac00d88a1068a102c1b3401b869a006a004c00502020e942fb84950962168c2a884ab016e054c031800300b20024014802f00de208c0368245009e0894154406f80b22222017c0030052019426b84e3016e054c03185f700b20064023881b03f201b403f884f047a013a014c06300b2006401680291036011c40e4009800a04041d28495096216642bb806f085e0024016802f084e182a004c00500de10c408083a50bee000c03284d5130a028c02780090b4a07aa051c00502020e942fb84950962168c2a88225043e0aa2037c0b700c6000c051809300ba016400c8853008e059c443887b005a01bc027821f0492223a039c101000a0e9424a84b10b42133c03180030142024c02e8059025604bc015807310fa06d44c8840907fe057a039c101000a0e9424a84b10b42133c095812f0056018c00180a10126016403981b513220ffc1a088a682bf22841a188a28203050c00283b9028600141ff82a300c61f2c00240b78286001405b83b50f7e182205bc5d300c6171c0a180050142024c03181ad070a18241dd85f700b2066430a8605110217dc4a585a1099e029430684950b76018c00c800f01ea028404981ad000a0e94001805d00b6015c08281010bda09c42f1858d037a02dc3d6885910b60b7421e40a580ba016c052836108aa0dc4156827704fa057c00185eb0bee018c1e4824d093e0a5410c85af0b6213f42968539133209b21b8c0a5000a0dc41dcc609077618521b8c371070b001403183ff0f950dc6052800505470ee430a41298c8e07fa052c5f70526016c02e836108aa00141d2853a800b0014051805d00b60d84052846c824304842f985ca8243018c1d585c6800b18340028277078204a400280a30856029423780630142024c02e805b00b2200422381b513560dc4090888b086222ba090c0a301420a8c02b8121070a17ec3fe437180ba016402b880d02422292094c005014610ac052846f00b2015c13b83c106e2158409487c28783028c05082a30856029423780630bee173c2e1845b052a247a1b8c11f023a1e9a002c00500c6028c049805900ae17441e0824906e213e21e0c61d082e015c051809300b60f0412481fe878318742ee805700ba000c300831d059a17dc0e884290af215441e086228f63016402b87e50f76046c3d64005800a182a391c2910e462512002c05d00ae001418e81428f4f016c02b88150fc5018e13a806281ff125422b87a680c7018c0e885ed04f60a0c30a87db0bc5018e03180fe8be70eac302444780ba016c47d43bf8092111a117c497093217ca044c08910221ec449a413187f2247a044c089077e203205bc19b045e02dc0984805923e2464226890282af230c41d81571165200646c88d3086222fa3ffc4af0b3215fc3d3820f08a10f8e24a83e28ae70cec0b943c392ee15cc1e147f986f20e723fbc63d0e220eac38f4381870203d23d0c7a110350abe1578168888b121c24584448fe31fc415547f584ee19e23f9c7af024221423d5c11f0f5516d615585b50b351cc61f287308c330f943b745a791e21474481428b85220a2a2bdc85f0f3222022afc24f132505560aa861887270e4c2d389a2887f0a4c3d941cb8916121c24681cb003a08cc22240ad895202b21d7c43f075d02be01480ae874f12a42bd4139874e157a063c139018d1f861488792864314e413542f386420bcc18f47c7828a0f823c9c25109411e461ac846c89970394265478f89261f1c2574751894612d2323c23b045d15c63e3896a87f30fe43c8845f0f250fe622c845b0f1d05261fc8148874f191c1d385708c8f191c1d58750873f0124169407d80fa1f8440f40d5873e035411b47f192ca09aa3ecc1d50aee14b43ec84248fdf05dc0cf45ff872606422a1c05d0bfd0a8602482a105a501f603e87e1110608544464021802a008407a42d9812e0b62241c0f101de00c2221c0490585097622c848281b7036c12e423588a2150c144404d809a2702111c2d512c60862056c41d05d6110a03dc07b00b608d40564213842620ec419820f106d01c611180708ed709343b5464d88ae11ca31dc29b04a204141d589c28bfb080c3d142f985f21a1a2dfc29b0c75084e2df88ff042623822dfc21504222372247c2bf05d911ae00b806a875f08d41ab846a80e301c42fe43ad875e16fc1d983ad0c990e56149829b0e090e3e1ca838f091d1fa6149829b0d351f9e24984ba8fcb048409381291095) (ReplayFast.packedGroup 6 0x2534142806f0efa1e943bd4111800a1ce207fc9990c91003610183c2800b0014037800d1292166429f823d0fbe1af2006c49902e1001624c8005095a1664296853f0076076424c84ad0b2e14d42cc857f0a7e14b42bb83831392164400687df0d2900ee39a86a705ae1b82006c03b0b02106424c824d12be074c17e826f05720334006837707a60a2a002c0050e360014142806f0e72057c25685970a6a194c3f08760817b1b5c38b83490d3d013e16c804e800b02f4142806f02be12b42cf84cd01fe1c6438e80050d3d03fe07f80bd1292167c266828500de1d8c3af80050d6903fe05e89490b3e1334142806f01fe194432a80050c6103fe05e89490b2e14d43f040bd8e021cbc32080bd09560f1c08288a9022204d4009818710ee204c09188d6817b1c040ac82f5071612b42cf84cd0ad616642bf811307fe063c39f87430836115c4e380ff0c9a10d419f82bb017a0e820c7c38b0e6e190439d8735095a167c2b5841b08ae10dc02984cd0c9a03fc05e83e30342165c29a84db09860a643c941138e5e12ac1e287370e7619041f18105040222a4089818f050d06f639186ce8343106c23082df0869059e0698374809b0de4026415980de0a120a5c2cb090a11220a4c9170ffa0bec48a414384660d82094c04702d9030614e891d014b0a4c2d9407188861384161406f84e201bc24984af0b3214fc117871c80df09c413d806f095602a4215812904f225ac2d1855100e2026c05286a080e325ac2cc80710a7e0302094c3b30b0604cc2be863d0406126414d84d2821319fc1f2875c81e71c4c1f2867681470bac0c9406f84e209e413d84ab00de028c3fb80f30fd205fc35040f3892612ac3fb84ad0b46154407980a5814a1c22079c49309561fdc25685990afe02fc0798704817f090429440a381461fa42b7817f0d8a18ec31a40a3892602fc2b484ad0b46154405186430c761d02038c0710e7102fe24980bf019d03061228166817f12ac288858480df01bc38d809b8d3e1014380406f80de026c14e80bf0d7e1ce43078295048206840fc890c813712a417483fb041a0a7404d833302120a6c481409b813612a417483fb025206f41fb83a304ae122c03180c104ca052c02b4109865e080c1ae406f84f201ba067c29b02fd02e614d879280df033c13d83ff05ea10ac1b58109092612bc2cc85a30a7e15440ec806f0e021a7c052c241133501be24984af0b4615442cb894d053a02940a48739059a12bc2cf84cd0b3215fc2bb829d0b2210640e8803b016e0c8c19e897d00de08340a1833f01721fac3fe844d0ffe1fa20a4c2950432151c238891a814b12bc2d185510b2e14d42cc853f06021ce405280a30add04261b582e906320b3408487170e36124c1804109893212bc2cb894d0292042418087388293126425785a30aa2165c29a85990aee12a40a48423082a11240f1836482930e5412982a8828711cc49d844d120d029624c8143014a1f5a084c3950211033e215814906521ccc24c83cd0522094425781a70b32165c29f8535128a0a2c06783648287050c1458291054e056433487930c4d06861da82e909520fec0d042978b5a268212ec1f103831d9c3c881c084af107417282cf06fe0c9a129c2410d75091622c85a4845f08bc3be423d88be169211bc1050c9108be2fe86c0844b1f7c36041ab83560ef210fc5950ec505ee38a83b10c79051e24284890745033e2d5826d02f6056406781470a2d07ae174805c83b31c5c3ba86bb0fbe1cd20afc49502bd06f609483790b5207020d0c27b03260994078800301a9064e2468255046d05ce172800882e312c40b5c5990a7e059e35385fd0e7101be129806e82bf125c24c872082af1bc42fe869882a314ac29a895682931c541f386768287080c3eb41338766193a034c06905e504be04c824881b3036407a412986f20522060c0090181012e4c082aa8083012c02041218a4e091a08ec995134e266a02cc059063504264d0874881b70fac2c4406586f6019206bc0d701e900a60d484930052104c147835b01b608ec23b410187ea1fe207cc20302d503ce101825c81b706a415a40b788b2154a054c75b09261c3c3ac829b015215142db89a10ead02a63d1875704061ac2038c29b04a2124c2d28949054e16642cb85a3026605e429f85350aa20d3c3d1826b133602ec03840a58a8e0d94120851c805300a427940a38482151a016c02d0805028619183e0812709040ab407f830e0442039c099015206b2007c00f02e101be010826480db0dcc19187c68007000c06d4031800600c2032c003083d018e001848280bb000c282405b8006171202cc003052d015e00184e8809f000c18840478006068201ac0030325009e0018026803324bc49383d71169003e0a881728013000c07885cc8007276c0018019001e018c004827901f1002601a80470ae6002201ac003056600d2023c1430006002401a806300ba015c00c800f04f20acc07c802f86360ce40b94009800609e400480630b8d002601a8003001e006403180f3005e016402b858d009e011c1598008809f1efc30483b5028500be0278063005e000c139822f00b6170c09085c1049a16344b8405b809e000c139822f006a0acc007801900c600bc07985ed00b2015c02d85d50bce1dac074800880b7174c1d5876b0bc5013e007801900c6)))) (q (q (ReplayFast.packedGroup 6 0xe0422c80a10aa5010e3e8801d000a16f414e83af088210ec0d280d90f02069c02185b702d6154415482ab04820664338402184f209f402e801500ca0994001827904fa005413d802100ce07f44be831506c211543b384ed0b1600142de829d01ea01c40b581130b120fac03b8781013a063a03bc50901f101c6002803f876a0be2010c27904fa00142de829d05ea09ec0ff821106c204ec17483c507fe00fa001c27904fa00142de805d053a005413d8003039600ac03281f50041019613c8445011a26a4172820100b6019c0ff402180420d8c2c280330482047c47e40218bc21b0a001c27904fa00142de805d053a005413d8265004207bc0fa81f7003a000c3e8806500f1000e25482e901aa0c74024800280cb0d8c03b85848043099413c827d002a09ec03881fd12fa00142de829d00420204106806502d601e41b180778066090403b40798bc20e64449407184ca09e413e80050b7a0a7400a842b05ea09ec0ff823b014e0214341858b00ca01c403bc0050b7a0be43fb85850552044c2a4836b129a0b444b480db01e901c647787fb107a240405785150b5501ae002818900fa1e3436887250e9a136410c406585d2253c1cd81af05920d640a3402b890e0ba40c9401b91de21b448587fb120200ac00d85aa805b1ff446288e5005a225201fc91f11ca246c3fe83450f2900ce10f8780802b09f413c809f04f609f413c842b002a00f40fe81fb03ee0194002803f04ca0a742de8445011a0d5c236821b11e224344728033107d00fe01e803f018e01ac04889a900c60d8436c89550679019613c827d04f600540fe81fb03ee001403285bd053a00f41328255088a1d9c4d480e1035a0434049886f112a045c462406584f209f413d80c1002a07f40fb803d007e01ac04b8095013215744d48361000a10ac2de80fb04160194162817080cb00142de85630ea6081c0324015811201e413d827d01520cd400a8265010601c200ac0c1002a01e4044827904fa00142de829d00ee09ec246848704aa028c1e3810100b6150c05683a68203011400783310b39028e10e8255090e028c16983bf008a0374080800e810712a40ef83c70105022603c801504f609f413c80f101de0e7c012801f078e04e4002829d0b7a247203cc27d04f20014085808904f2001413d827d053a02a42de812f02ea195c03c8205072e0442044c01504f2001413d827d04c20224085c35b0b7a06f2044c0a900ba018c044407d8e9a0a543924065900a1dfa026c07d02321e6a00ac225018209ec13e8279029200543ad865700ca0cac052829d123a07b41e340158292013413c829d04fa09ec11280a5002a0f1c085886f0ffa044c08c83931129042e31e817f093e03e200ac27904fa1d6c052829d010600540ef80450d8608340854149809a09e414e827d04f608943ad80a50182052403c865700ca24741cb822f081a04c2117c14904fa09ec03c891d072e195c0888204837b1b0c3c083690e7904460af81190ff90196032871f0e7a1dfc24f8199037a1f72026c27904fa09ec14e80a500f2013413e822504f209ec060826304c21d6c14e80a5022201e40a48089087607fc05380fb0ea6044a049c62b0cc219140498636844b09e4002408982ea02241c783c6831306243c641ed8b3a044a0dcc729020a1e12026c005065a0134089418f8ce21a8c35781990f9905fe32f84590cc100ce0dc803303d905c6402818e826305fc0b887b6818309f413c827b075a0f2c060410b91be240a04fc00b000a0a74098409d8482042a02ec005013a027c02e418f831e169a10ec139123904c62de813082d71c3432286af02d61d1207cc65f0cb603e431b42119352080203cc139078e247202ec46d00f1007e00f82eb00b901e603c829d0c42177c31285bd1209047e08f877e840b21ac3d7830510d104be48b812f1235052e20e814a840308b412441d9893e12ec19085b0837b11643c041a78f0214244d0877e834b197c33089050c6d068600282f8831f240c4868211107d04be17b89148147121c05140ab815604ba053c0a7012a09220c4c4590f150176001805d095202b612e80ac80b30b3c02c408382ea020c169418787ae203a0bfc8570af5057e0af87c280cb18a41d98686804f0694032802682eb05d40bf8307060620420bfc803061224aa0bac92d127a0c1440941718f321f0a0b5c10500f9057e4538305113d05660c482a481070afc0414155837200cc3de411f84061b0a089c6190d0d0446024839f004603d205fc3370ce902f6398867a8137124c22c87fe80df10fc0aa8996801b003438b403b8ce60d243314005800a09ec05e800d8076001408a806f001a1bc43ed8499095e168c2a885990a7e06f424c84af0b3214fc2cb8535049a15d43ed803704de0d240e985db05220a2c4a28365064a09b40ba821d040a147428f841702ce1e5a037c00d093212bc2cb894d0866126425785990a7e0892006c03b09320034257403b84f60012006c5990a5a00ea002c00d0e3600340028652801b026c002800d093212bc2cc853f0fbe18c2002c005001b12640b584ae800b001424c84af0b2e14d4128829104da047c0d34005801a001438d400d800a0a14037896b0b2e25340068111017e1fa40bf409b81361c72006c69b0e16003438341118e4e0a4c15840058222001424c84ad0b2e) (q (ReplayFast.packedGroup 6 0x2ec0bc809480e3027413b87350d4e1cf41a48070813f09dc04ec7010e6a000c370824d0e72112c35340758e460b52035c07500d5026e03a83f2804301d4010409780ea260a04ac07507f9024e03a8162812301d41a9408f80ea04fa046c075011d022603a851a810b01d4275408380ea13ea040c0750a4501f636683490f1101ee1c880de80f304dc06e407788fe0e3201cc03900eb01d403b80030bc901de2cc853f01a101d62cd8617005e01d400185e5050626ac2fc85c90c0e03442a085390fc209dc2f740758502185a038c0030dc101be1da802e80db01fc0c8840e80bf18f402f8676809f013c0b2807280d7116414a8433049a127c2d785b70a5a15fc26e855112be113c15e80cd055605840764067820a2152027c185009d019616082d28073075420c824f040626540c180750a6214ac01c85210ada14f4064821708a2114c2c980b302b608a41a5817d1311013e0b2804e80c708b4236405f81d21b5a02ec2730009016e14a836c80b300f419e404b849a05444af402f80be00bc025829100b1012e01782510096016c026c29b00ad00be017804d00ba1c72017c04d005e1c02026c04d00bf000c379804b005e1cec3be81c903aa1dda026c04b000600bc02e804d04ee1cf41a4873480bb0a4c02cc04b0482000c1548549129a01743788203134211ec02c405d8552152c29f804b023a164c0ea82030ee9016e0178738809b1b84017c273009a005438b802f0eea11643bb405784060162017c04b053601343f385af005e1dd2026c0570502013202bc05705021de202cc459051208d42a284790b6e268202bc04b03aa0a042af877e8097015c02586c300b2005435d405984e6012a02bc2810095013600186f48097012c36186a70526015c02685b480af012c36185b90d4d013620086b8809709dc00186950d821a9c34f86bb0d7e116419782190b5e16c435f853f0afe10642a9828b00da1392017c53f0bf900a612083128027099c082811505ea004c017855505de0d44011810f02bd004e08a88a500fe04d400988d310e6048c406400b809a00a40054049820a1284170853907d615340254047893e09ac2d689688087080c2b38996807f127c14b826a80671544299854500dd00be17882ef013211aa014c81b0f420854432401b8a5a14fc01d4005800a00560018029002a00b40d18033003600fc01780cf0d3d006e25584e702f611a400d4029806600fc014828f07b100a600a804304fe00a2021c03f006612cc22c859f099a11d411d82b4807f1bcc1a486c0805312ac2738349003718e41d886ea802b00b400a83a500360d2401486c080370e9401486f2802b00b40d4801509661664296853f0fb200fc00d829b007500fe3ec86c0802b00b40d480148077265c26587b280671bc41a486be805b000c016859b0b2e25342cc853f0a5a124c01786bf0d3e0a6c4ba89a102ba0632017c59b0b3214fc2bb83490de210642c8809b02ae1b72016c0030b36165c4a6849300760a6c016866d134219ba016c59b0b3214fc1a486f10bfa19ca015c5990b4614b429f855100dd009e376895f0e2d00860288166803f000c0e24015802a1bc200dc1c30d4100560e186f2801f257c079400b8f422182001c271000609e4002827d07f20a742de800b123d002600e8142800709e4002801504fa09ec0358003053a01742de800f0012019c13c827d04f60bd4215826303f607e40f9818b003614240e88005078a0dac00f8455097616bc2d885b70aee14fc29c85510042009c18d82cd085226dc23e872909421e12013c25f05ca10e402b826901c50086002874f0e1a17f4357401f83e607e40fd826304f60d8411c82e70252011c06e81308037007c00d4009801e09e413e80050b7a000c0fd805d04be07cc0ef81dd04c60744035801504f60ba40f5802706c20df420a84550ece26a400483b5036a15cc017400f84f209f402e800304be07cc0fd81df03ba07440358015001e00142de81a70b5e14fc3bf86c30e3e1f7c39e401f86c61614019824100e2219a007c279000a09f42de82e903d6009c1b0837d082a115401f800985d2079418e83eb059a12fc2928428800709e413e8005002a09ec14e805d0b7a000c015802103de07dc0f8801f00120f141328255021e12341b5802d0f3e0c6c3b389a900f61e441ed800f008a016402d402d87fe054c17380470059002602e8009078a0b941b5858e803f09ec25482e9003e0994246825503821e7a00fc27b01e203bc00f8008804309e413e802b074a000c00285bd00ba01ac00a827b00ca099401080e501e203bc03181ff03d6017c18b831500ce14241b0845509da12ec0e7804300120c8c0a540438b5e16c42bf85010aa606e4096402b800609e413e80050b7a017414e801504f6010c0f781f503ee0074024826504aa00ac087806700f20d8c2c280330fe60904038c1270fd9012600482e5063a0cd418f404384f209ec13e8003000a16f402e829d002a019413280f101de07ac010891d06c6161401982411219008613280630d0608440e7817306c1000e13c827d002a09ec001802103ea07dc00285bd03c601ac0d083b50f02069c28485af0b6215fc29c811300860994246824b04aa05341358323016e1ca2021c0050b7a010c024406782fe01da024c781034e16bc2bf811306d60c6c024877f01ae) (ReplayFast.packedGroup 6 0x103405b800500b10026017805d0052002c05f840d018202dc0028141058a035401c8009007a07f40fd801f014a246c0218916803f00a410980c9122900760b2833c80170cec05b802f000a02fc0a080030542155c05b802f000a009405f81b700160074104822b003d002e05b802f000a02fc20681b7028201740608077032a002c0fa808b00c6035a005c003004a0784150801f03c6051402e80030082002c064803f0556152c2a4853f129a1ecc378868f08661a6200cc141009e00f400c8038807f02ac04c80a1012e093401f4041805218e406787030f82027a010c4170082074c0eb80bb0042075414a824d093e011c029826f03b214dc22d84dd048e132420083cf07d1011e05d804102f20934040808d0f4a143420085af0b62067c296853901fd00860bc824d093e0d3c1f682190b5e16c429684dd0a72257c32481170042142c3f74041882e0a54126849f0982041c02382e1039a1f340e981d503ae16bc02981e902ee02ec296895f133200842858527010a067c123835f0b0d00e6020803880330b140d9800f8032003a06bc1b306c1017e14d805e817f02dc05f40d5816e0fea01cc039125501960328986809f0194027407380ca01ca068c06505b1033e03285be819301943f440a580ca0292002c4f10009031e2778004818b13dc00240c387760012060c3b7000902fe25a8004817b129400240b78946001205ac0650e5d01c60328070816701943a540ad80ca06c2055c0650d3502a603286d281430194348409f80ca18ba04cc0650d59025e03286aa802b00144d580148117019405540798506001203bc5ff00fe1042035c9ab000901a60328071052a1b5a033c00504ee0a0c03c85ff00cd00a6032829c804700141dd84f701320dbc0344017891e0b141768017058e0314011802880bb09dc0024023858a0bb400c802300ed010604588030086203201cc9350082204200cc05d003200e4035408b807200ec492407d8c5a075431f407b849a127c3f84077830a053a035c8b9127e0f5c49d406780f60032032c2810009018603b82e080bb205c0c387c880b70c2c0354057861a01aa026c30f00d5010e17b806a80830bec035403b85fe01aa01cc30500d500ae030806a80370ea4035400f87be003a009c0a1052611ec02b40058072006c01d80050082106422c802b002501060018040800b00143bc4041800a1bd201dc0050d8500e6002878080570014309401b800a1dfa006c3dd001d00162cd8005000600ac002859b0b3214b400687350a7e00ec01c400584e600bc006849300721c5c14d800512e625ac2cc853f12ea057434281a900350016002802f074a010405a8039001a000c4e881c6808306ac002403980060034376402b801a01c4376802b0d0900a61ed800e801b017403880030b36165c4a6800d0de60a4c24989a10de100362cd85990a7e14b401d859b001a00a40ea8039005601c201cc6650cda019c337400d8006166c2cc8577001a2724378400d8052000c2cd85990afe108400686f08053000c2cd85990a5a15dc2c8842508fa096437840278376025a00fc04103fe019400f401589ee1d7a009c03900850036379869504061b1a002c005001a01ac13c801304fe0054099896b0b3214b4013871702de039401780150e2e25ac2cc853f03521ea40b6402793a2009a009c279002a1bb2007c0290026027c00740298502003a009c0030052013400986da809b00a400186fd0d2e1bc4128804c80531da400786b703aa1db4014805a8067093414a852e805b02ec04d401384ee003e3b7800f002600b401986a90d96019e22c829e80671dbc00783490e8e10143c3402d80261dbc00780030dc61bc42028696802702dc03e876e801f00b4364802f001e00b400186f90ede06a40098786805b01743b740138b36166429f81c709960a32007c01302260a0c007808a8027003c04582750059003e00180bf0d02003c2cd85a3006602b2007c0a900e2003c38982770edd003e03380130332003c035802f0ede13dc00180c3052a02ca033c067016f000c37e406780261dbc061805b84ee1c4a009c76f0cd61a34007806b005e13dc345849b015219f422d824100b619e425384f0801f000c05f800f02261a0424983b30ee1003e01789ab00ce1a24007868b05b6004c3fa400f801e1d42033c115000603dc05b80e9001e00bc0548071033226ac3ae83a910ba09dc03f80670e25003e00780ad03321a02056c0a90179003e01783b7021202dc05683a504ee003c27f812b020a03ca007c0ad0a5a003a05bc0030dd102ce15786fa815f02ec04040a984e602a2056c0e90d0102a60168281022500b60168768814702ec0bc808081270e2404940a184821d92035c7590006028403586f100d61b54051806b0dbe0b8c120869280d71d54051806b0152028437f40a9814601ac3ac872d08b21064352824d093e0b5c298852b0ada2534262844f080e0dcc1e8832307d60f6c395406b8eb202a42ec86b308321164050869d049a01aa054c1d5014f090408e40a184ee0282035c433052a088c05385af0b6e075c0e9852d0aa21dcc03540a7886616b43244049852a0122051c2810143000c372875b0eaa0d24358403b8f1e0654149803a812b1e9404a409d8f721ebc25b87b4812b0864083834f052a09342a8853309a20aa415582d512ae))) (q (q (ReplayFast.packedGroup 5 0x1fc00486ef000200a444b4011802e099c014800f005e030c08a8019002e099c003807f032a224c08280110dee0abc00a4019805e031c007c01700360414017806b00320454133806107de003c0148894803700bc03586e68033006c373401780ba1b5a006c00d00ba000c36b802f00d6000c02e800d0de201a425c86f30dce26842d8853901710046001805d0152041405a400f80ce01b2006c007001a017438e8711093a02944cb852b129a268438d400d80e2257c2958535005e01ac11b802f07fe257c296854b0a5614d44a687630c061924025849f020e086414a824302d2003408183f1079e089c0df8082801b257c296854b0a5614d44a686490096041c10c829502060d3c11382a9005a0aaa000c00100ba116c38e40018002000c22d86f2800301c400c8053001a000420b824d08c6116c232849b052a003c324801d0022152c26e8389000e005a00cc001049a1194038829512ae012c03d85370a7214b42a682d505520584010400d88ce000622d80010165001e035802e80030004126800d000e255a006c295049a118c232849b085a00342a0853f046214e42a586490556266400c400d89361194231800100a610b400f87a3001a083c4ea400d87d60a5412689750e4605142a584dd0c960dcc006401f849a0964019834709820c4c2958179047e14f426280d30712023c0ce809b07aa25d200cc295049a15042a2853f0462140c2db854b12be033408382ab01260aa2003c5370a7214b429f854d00e9000622d80b3049a116c232849b052a00640288001000e021c13783470a72076c2a6851302420aa200cc45b08be00643c180bd052a093423184650936003c4ab8649085a079c21880fd003a0fac0c080110a96153429684dd0ab2096c16a8373019a00dc0ed839d0a1e0e9403784f501120244065802b0572016a008c2ab00220aa200cc24d08be118c22d84650936006200ec7cd0022275200cc079052a197430f800f0941005e22d8762802305dc057400f89a214e42db854d097a0aac05182a8801709342d785b10b6e14b429c855104b61e74324400980ba02fc0a0800901a202b40ac8065016e00140058011016206dc03980c10812005c06a80190746003c0228030801f000c0f0800e803302dc05f8141001202b4002806500e60304204801701a207d42368360801f0174001846d01ee0824007805f10ea027401d8872801f03dc381866710dd002e05b80bf02820024056800500ca01cc0608409002e01742158019007207dc0fe81fb027a0294478883f11ca05544864009817e02dc0178005081210340058009003e0074007401f801200bc00580bf0282) (ReplayFast.packedGroup 3 0x93400584330432127c3248969068e025422e834f0a72156c2a682a908e2015c026876100aa0e1c15b80270901003e038871b08b2004c34f4009800a01c4052802f00d60aac157854d0a9e152429c84cd129a003c004801507d610441ad8011128e005a008c071134210cc008401780e21d8411b869e802b12f44b48011893a1c42007c0710e3208dc3af4001805e0294002800d00e201ac06280c300460004126800b0f4a01243af400180e204542f8871900020abc0368195022e04942078893006a22aa002c00500ba01a2002c00d002e003c00c8195000e00bc0028491002201c400a84550a0d005608d811504ce)) (q (ReplayFast.packedGroup 2 0x17403e80a70c59001e14a863106aa18cc28c8658800b1954000c00300ba001403880a500021c740048237000e1d8a004c00500e2002c10c8969069e093430885370a7214b429f854d04b20aac154819703360884391808080030294002800d00e2039c0758001005e01ac00481170246065c092819b001e) (ReplayFast.packedGroup 0 0x3c80710002000c31c8005000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok14436 : (runProg 6 (evenMask 217) (s14436,get4 s14436 0) p14436).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h42 h46 h52 h63 h64 h84 h92 h93 h102 h106 h116 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u54 := (R u118 Z2772 118)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u125 := (R u126 (R u118 Z3197 118) 126)
  have u128 := (R u126 (R u118 Z3201 118) 126)
  have u122 := (R u126 (R u118 Z3204 118) 126)
  have u94 := (R u126 (R u118 Z3208 118) 126)
  have u117 := (R u126 (R u118 (R u102 Z2806 102) 118) 126)
  have u120 := (R u126 (R u118 (R u102 Z2812 102) 118) 126)
  have u114 := (R u126 (R u118 (R u102 Z2815 102) 118) 126)
  have u86 := (R u126 (R u118 (R u102 Z2818 102) 118) 126)
  have good : Claims4 f s14436 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z6860,(R u1 Z3 1),(R u1 Z3 1)⟩,Z1023,(R u46 Z2458 46),Z4506⟩,⟨⟨(R Z269 u38 38),(R (R Z7200 u52 52) u116 116),(R Z269 u38 38),(R Z269 u38 38)⟩,(R u92 (R u84 Z1438 84) 92),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5013 u42 42) u106 106)⟩,⟨⟨Z497,Z7656,Z497,Z497⟩,Z1827,Z3434,(R (R Z5433 u42 42) u106 106)⟩,⟨(R u7 Z723 7),(R u121 Z2128 121),Z3805,(R (R (R Z5786 u42 42) u106 106) u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6906,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1139 7),Z2570,(R Z4716 u117 117)⟩,⟨⟨(R u71 Z327 71),Z7273,(R u71 Z327 71),(R u71 Z327 71)⟩,(R (R Z1603 u93 93) u127 127),(R u57 Z3034 57),(R (R Z5218 u86 86) u117 117)⟩,⟨⟨Z555,Z7799,Z555,Z555⟩,(R Z1870 u116 116),Z3531,Z5476⟩,⟨Z788,Z2240,Z3863,Z6720⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7011,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1197,Z2659,(R (R Z4828 u42 42) u106 106)⟩,⟨⟨(R u71 Z362 71),(R (R Z7432 u52 52) u116 116),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u65 Z1694 65),Z3317,(R (R (R (R Z5274 u42 42) u86 86) u106 106) u120 120)⟩,⟨⟨(R u92 Z591 92),(R (R Z7849 u52 52) u116 116),(R u92 Z591 92),(R u92 Z591 92)⟩,(R u7 Z1984 7),Z3593,(R Z5621 u117 117)⟩,⟨(R u1 Z827 1),(R Z2289 u106 106),Z3986,Z6760⟩⟩,⟨⟨⟨Z159,Z7083,Z159,Z159⟩,(R u92 Z1317 92),Z2837,(R Z4901 u120 120)⟩,⟨⟨(R u65 Z430 65),(R (R Z7520 u52 52) u116 116),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1787,Z3372,(R (R Z5342 u42 42) u106 106)⟩,⟨(R u46 Z665 46),Z2047,Z3689,(R (R (R Z5757 u42 42) u106 106) u117 117)⟩,⟨(R (R Z915 u86 86) u114 114),(R (R Z2346 u110 110) u125 125),Z4266,Z6812⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z6865,(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R Z1072 u86 86) u117 117),Z2487,(R (R Z4562 u42 42) u106 106)⟩,⟨⟨(R u7 Z306 7),(R (R Z7213 u52 52) u116 116),(R u7 Z306 7),(R u7 Z306 7)⟩,(R (R (R u29 Z1469 29) u30 30) u61 61),(R u121 Z2961 121),Z5021⟩,⟨⟨Z515,(R (R Z7683 u52 52) u116 116),Z515,Z515⟩,Z1836,Z3470,(R Z5439 u117 117)⟩,⟨(R u71 Z739 71),Z2202,Z3829,(R (R Z5825 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6935,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1149 7),(R (R Z2585 u54 54) u58 58),(R (R Z4741 u42 42) u106 106)⟩,⟨⟨(R u71 Z331 71),(R (R Z7288 u52 52) u116 116),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z3058 121),(R Z5239 u86 86)⟩,⟨⟨Z564,Z7809,Z564,Z564⟩,(R Z1923 u117 117),Z3550,(R Z5504 u117 117)⟩,⟨Z800,Z2251,Z3875,(R (R Z6729 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z7034 u52 52) u116 116),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R Z1232 u86 86) u120 120),(R Z2663 u116 116),(R (R Z4859 u42 42) u106 106)⟩,⟨⟨(R u71 Z369 71),Z7463,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u65 Z1704 65),Z3326,(R (R Z5286 u86 86) u114 114)⟩,⟨Z629,(R u7 Z1992 7),Z3614,(R (R Z5639 u114 114) u117 117)⟩,⟨(R u65 Z849 65),Z2293,(R (R Z4011 u42 42) u106 106),(R (R Z6777 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z7137,(R u84 Z186 84),(R u84 Z186 84)⟩,Z1358,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4928 u86 86)⟩,⟨⟨Z452,Z7541,Z452,Z452⟩,Z1799,Z3384,(R (R Z5374 u42 42) u106 106)⟩,⟨Z689,(R u102 Z2057 102),Z3722,(R (R (R Z5762 u42 42) u106 106) u114 114)⟩,⟨Z935,(R u46 (R (R Z2370 u38 38) u42 42) 46),Z4306,Z6823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6876 u52 52) u116 116),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1079,(R (R Z2504 u110 110) u128 128),(R (R (R Z4577 u42 42) u106 106) u120 120)⟩,⟨⟨(R u71 Z318 71),Z7244,(R u71 Z318 71),(R u71 Z318 71)⟩,(R u29 Z1554 29),Z3018,(R Z5195 u86 86)⟩,⟨⟨Z544,(R (R Z7716 u52 52) u116 116),Z544,Z544⟩,Z1846,Z3489,(R (R Z5464 u42 42) u106 106)⟩,⟨(R u71 Z749 71),Z2219,Z3837,(R Z5866 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6950,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u71 Z1169 71),Z2632,(R (R (R Z4774 u42 42) u86 86) u106 106)⟩,⟨⟨(R u7 Z336 7),Z7300,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u92 Z1638 92),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z5248 u42 42) u86 86) u106 106)⟩,⟨⟨(R Z572 u28 28),(R (R Z7821 u52 52) u116 116),(R Z572 u28 28),(R Z572 u28 28)⟩,(R u118 (R u102 Z1956 102) 118),Z3568,(R (R Z5609 u42 42) u106 106)⟩,⟨Z807,Z2261,Z3883,Z6741⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7044,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u57 (R u29 Z1248 29) 57),(R (R Z2741 u54 54) u61 61),(R (R Z4863 u42 42) u106 106)⟩,⟨⟨(R u1 Z401 1),Z7471,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u102 Z1751 102),Z3339,(R (R Z5301 u86 86) u114 114)⟩,⟨(R Z651 u93 93),(R u71 Z2010 71),Z3619,(R (R Z5663 u42 42) u106 106)⟩,⟨Z864,(R u46 Z2300 46),Z4042,Z6790⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z7150 u52 52) u116 116),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u92 (R u84 Z1422 84) 92),Z2888,(R Z4935 u86 86)⟩,⟨⟨Z483,(R (R Z7603 u52 52) u116 116),Z483,Z483⟩,Z1816,Z3390,(R (R (R Z5378 u42 42) u106 106) u117 117)⟩,⟨(R (R Z703 u94 94) u110 110),(R Z2081 u120 120),Z3757,(R (R (R Z5770 u42 42) u106 106) u117 117)⟩,⟨(R u84 Z950 84),(R u63 Z2415 63),(R (R Z4332 u42 42) u106 106),Z6832⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6883 u52 52) u116 116),(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R Z1101 u30 30) u54 54),(R u57 Z2512 57),Z4590⟩,⟨⟨(R u71 Z322 71),Z7265,(R u71 Z322 71),(R u71 Z322 71)⟩,(R u29 Z1565 29),(R u57 Z3022 57),(R (R Z5205 u86 86) u120 120)⟩,⟨⟨Z548,(R (R Z7785 u52 52) u116 116),Z548,Z548⟩,(R Z1865 u116 116),Z3501,(R (R Z5468 u42 42) u106 106)⟩,⟨Z770,Z2236,Z3859,Z6716⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6983,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1177,Z2651,(R (R Z4789 u42 42) u106 106)⟩,⟨⟨(R u7 Z341 7),(R (R Z7390 u52 52) u116 116),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u1 Z1668 1),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z5270 u42 42) u86 86) u106 106)⟩,⟨⟨(R u92 Z586 92),(R (R Z7830 u52 52) u116 116),(R u92 Z586 92),(R u92 Z586 92)⟩,(R u118 (R u102 Z1966 102) 118),Z3575,(R (R (R Z5613 u42 42) u106 106) u117 117)⟩,⟨(R u1 Z814 1),Z2276,Z3895,Z6747⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z7069,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R (R (R Z1310 u28 28) u30 30) u58 58),(R u63 Z2827 63),(R (R Z4890 u114 114) u117 117)⟩,⟨⟨(R u65 Z421 65),(R (R Z7488 u52 52) u116 116),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1770,Z3353,Z5318⟩,⟨(R u46 Z656 46),(R u71 Z2023 71),Z3654,(R (R (R Z5669 u42 42) u106 106) u120 120)⟩,⟨(R Z885 u20 20),Z2336,(R Z4205 u86 86),(R (R Z6804 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z7170 u52 52) u116 116),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u92 (R u84 Z1431 84) 92),(R u57 Z2939 57),Z4958⟩,⟨⟨(R Z490 u106 106),Z7624,(R Z490 u106 106),(R Z490 u106 106)⟩,Z1820,Z3425,(R Z5391 u114 114)⟩,⟨(R u7 Z714 7),(R u121 Z2121 121),Z3783,(R (R (R Z5777 u42 42) u106 106) u114 114)⟩,⟨(R u92 (R u84 Z1007 84) 92),Z2440,(R (R Z4431 u42 42) u106 106),Z6849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z6861 u52 52) u116 116),(R u1 Z5 1),(R u1 Z5 1)⟩,(R u29 Z1032 29),Z2463,(R (R Z4553 u42 42) u106 106)⟩,⟨⟨(R Z270 u38 38),Z7203,(R Z270 u38 38),(R Z270 u38 38)⟩,(R u92 (R u84 Z1440 84) 92),(R u121 Z2955 121),(R (R Z5014 u42 42) u106 106)⟩,⟨⟨Z499,(R (R Z7658 u52 52) u116 116),Z499,Z499⟩,Z1829,Z3437,Z5434⟩,⟨(R u7 Z725 7),Z2189,Z3806,(R (R Z5811 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z6915 u52 52) u116 116),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1141 7),(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z4722 u120 120)⟩,⟨⟨(R u71 Z328 71),Z7275,(R u71 Z328 71),(R u71 Z328 71)⟩,(R Z1604 u127 127),(R u121 Z3046 121),(R Z5220 u86 86)⟩,⟨⟨Z557,Z7800,Z557,Z557⟩,Z1871,Z3545,Z5479⟩,⟨Z796,Z2241,Z3864,Z6723⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z7014 u52 52) u116 116),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1202,(R Z2660 u116 116),(R Z4834 u117 117)⟩,⟨⟨(R u71 Z363 71),(R (R Z7442 u52 52) u116 116),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1695 65),Z3319,(R (R (R Z5275 u42 42) u86 86) u106 106)⟩,⟨⟨Z594,(R (R Z7851 u52 52) u116 116),Z594,Z594⟩,(R u7 Z1986 7),Z3594,(R Z5622 u120 120)⟩,⟨(R u65 Z843 65),(R Z2290 u106 106),Z3990,(R (R Z6762 u52 52) u116 116)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z7084,(R Z162 u20 20),(R Z162 u20 20)⟩,(R u92 Z1328 92),(R u63 Z2842 63),(R Z4922 u86 86)⟩,⟨⟨(R u65 Z431 65),Z7535,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1791,Z3373,Z5344⟩,⟨Z679,Z2048,Z3691,(R (R (R Z5758 u42 42) u106 106) u120 120)⟩,⟨Z917,(R u62 (R u46 Z2351 46) 62),(R (R Z4274 u42 42) u106 106),Z6814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z6866,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R Z1073 u86 86) u93 93) u117 117),Z2489,(R (R (R Z4566 u42 42) u106 106) u114 114)⟩,⟨⟨(R u7 Z314 7),(R (R Z7225 u52 52) u116 116),(R u7 Z314 7),(R u7 Z314 7)⟩,(R (R (R u29 Z1470 29) u30 30) u61 61),(R u121 Z2962 121),Z5031⟩,⟨⟨Z519,Z7701,Z519,Z519⟩,(R Z1842 u52 52),Z3471,(R Z5440 u120 120)⟩,⟨(R u71 Z742 71),Z2207,Z3830,(R (R Z5858 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6939,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u71 Z1158 71),Z2613,Z4749⟩,⟨⟨(R u71 Z332 71),Z7289,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),Z3071,(R (R Z5243 u86 86) u117 117)⟩,⟨⟨(R Z569 u28 28),(R (R Z7810 u52 52) u116 116),(R Z569 u28 28),(R Z569 u28 28)⟩,(R u102 Z1951 102),Z3563,Z5590⟩,⟨Z803,Z2252,Z3880,Z6731⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7038,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1235,(R Z2664 u116 116),(R (R Z4860 u42 42) u106 106)⟩,⟨⟨(R u1 Z389 1),Z7465,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1706,Z3333,(R (R Z5288 u86 86) u117 117)⟩,⟨Z632,(R u7 Z1993 7),Z3615,(R (R Z5640 u114 114) u120 120)⟩,⟨(R u65 Z854 65),(R Z2294 u106 106),Z4014,Z6786⟩⟩,⟨⟨⟨Z189,Z7140,Z189,Z189⟩,(R Z1363 u28 28),(R (R Z2874 u117 117) u120 120),(R Z4929 u86 86)⟩,⟨⟨Z454,Z7547,Z454,Z454⟩,Z1805,Z3385,(R (R Z5375 u42 42) u106 106)⟩,⟨(R Z700 u110 110),(R u102 Z2067 102),Z3747,(R (R (R Z5764 u42 42) u106 106) u117 117)⟩,⟨(R Z938 u20 20),Z2401,Z4322,(R (R Z6827 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z6879 u52 52) u116 116),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1082,(R (R Z2506 u110 110) u128 128),(R (R Z4581 u42 42) u106 106)⟩,⟨⟨(R u71 Z319 71),Z7261,(R u71 Z319 71),(R u71 Z319 71)⟩,(R u63 (R u29 Z1557 29) 63),(R u63 (R u57 Z3019 57) 63),(R Z5196 u86 86)⟩,⟨⟨Z545,(R (R Z7725 u52 52) u116 116),Z545,Z545⟩,Z1849,Z3491,(R (R Z5465 u42 42) u106 106)⟩,⟨(R u71 Z751 71),Z2222,Z3841,(R (R Z5869 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z6957 u52 52) u116 116),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1171 71),Z2633,(R (R Z4778 u86 86) u114 114)⟩,⟨⟨(R u7 Z337 7),(R (R Z7351 u52 52) u116 116),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u92 Z1649 92),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5254 u86 86) u117 117)⟩,⟨⟨Z574,Z7824,Z574,Z574⟩,(R u102 Z1957 102),Z3570,(R (R Z5610 u42 42) u106 106)⟩,⟨Z808,Z2262,Z3884,Z6744⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7046,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u121 Z1270 121),(R (R Z2744 u54 54) u61 61),(R (R (R Z4864 u42 42) u106 106) u117 117)⟩,⟨⟨(R u1 Z402 1),(R (R Z7472 u52 52) u116 116),(R u1 Z402 1),(R u1 Z402 1)⟩,(R (R Z1762 u106 106) u114 114),Z3341,Z5314⟩,⟨Z652,(R u71 Z2016 71),Z3620,(R (R Z5665 u42 42) u106 106)⟩,⟨Z873,(R u46 Z2302 46),(R (R Z4082 u42 42) u106 106),(R (R Z6791 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z7156 u52 52) u116 116),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u92 (R u84 Z1425 84) 92),(R (R (R Z2899 u52 52) u54 54) u64 64),Z4937⟩,⟨⟨Z487,Z7607,Z487,Z487⟩,Z1817,Z3417,(R (R (R Z5379 u42 42) u106 106) u120 120)⟩,⟨(R (R Z704 u94 94) u110 110),Z2083,Z3763,(R (R Z5772 u42 42) u106 106)⟩,⟨(R u92 (R u84 Z998 84) 92),Z2423,Z4334,Z6833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z6899 u52 52) u116 116),(R u65 Z26 65),(R u65 Z26 65)⟩,Z1129,(R u57 Z2518 57),Z4614⟩,⟨⟨(R u71 Z324 71),Z7267,(R u71 Z324 71),(R u71 Z324 71)⟩,(R u63 (R u29 Z1566 29) 63),(R u63 (R u57 Z3029 57) 63),(R Z5209 u86 86)⟩,⟨⟨Z550,(R (R Z7789 u52 52) u116 116),Z550,Z550⟩,(R Z1867 u116 116),Z3505,(R (R (R Z5469 u42 42) u106 106) u117 117)⟩,⟨Z775,Z2237,Z3860,Z6717⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6990 u52 52) u116 116),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1182,Z2655,Z4800⟩,⟨⟨(R u7 Z342 7),(R (R Z7393 u52 52) u116 116),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u1 Z1672 1),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R (R Z5271 u42 42) u86 86) u106 106) u114 114)⟩,⟨⟨(R u92 Z588 92),(R (R Z7835 u52 52) u116 116),(R u92 Z588 92),(R u92 Z588 92)⟩,(R u118 (R u102 Z1969 102) 118),Z3579,(R (R (R Z5614 u42 42) u106 106) u120 120)⟩,⟨(R u1 Z821 1),Z2285,(R (R Z3935 u42 42) u106 106),Z6749⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7075,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R (R (R Z1311 u28 28) u30 30) u58 58),(R u63 Z2830 63),(R Z4892 u114 114)⟩,⟨⟨(R u65 Z422 65),Z7503,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1773,Z3355,Z5319⟩,⟨Z657,Z2030,Z3660,(R (R Z5670 u42 42) u106 106)⟩,⟨(R Z887 u20 20),(R (R Z2342 u110 110) u125 125),(R (R Z4239 u86 86) u117 117),Z6807⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z7181,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u92 (R u84 Z1434 84) 92),(R u57 Z2941 57),(R (R Z4981 u42 42) u106 106)⟩,⟨⟨(R Z492 u106 106),(R (R Z7628 u52 52) u116 116),(R Z492 u106 106),(R Z492 u106 106)⟩,Z1822,Z3428,Z5392⟩,⟨(R u7 Z716 7),(R u121 Z2123 121),Z3789,(R (R (R Z5779 u42 42) u106 106) u117 117)⟩,⟨(R u92 (R u84 Z1010 84) 92),Z2449,Z4434,Z6852⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6863,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1046,(R u46 Z2469 46),(R (R Z4554 u42 42) u106 106)⟩,⟨⟨(R Z294 u86 86),Z7204,(R Z294 u86 86),(R Z294 u86 86)⟩,(R u92 Z1443 92),(R u121 Z2956 121),(R (R (R Z5015 u42 42) u106 106) u114 114)⟩,⟨⟨Z503,Z7659,Z503,Z503⟩,Z1831,Z3443,(R Z5437 u114 114)⟩,⟨(R u71 Z733 71),Z2198,Z3823,(R Z5812 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6925,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1146 7),(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4724 u120 120)⟩,⟨⟨(R u71 Z329 71),(R (R Z7276 u52 52) u116 116),(R u71 Z329 71),(R u71 Z329 71)⟩,(R (R Z1605 u93 93) u127 127),(R u121 Z3047 121),(R Z5235 u86 86)⟩,⟨⟨Z559,(R (R Z7801 u52 52) u116 116),Z559,Z559⟩,(R Z1893 u38 38),Z3546,(R Z5497 u114 114)⟩,⟨Z797,Z2242,Z3866,Z6724⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z7020 u52 52) u116 116),(R u65 Z68 65),(R u65 Z68 65)⟩,(R Z1203 u20 20),(R Z2661 u116 116),Z4836⟩,⟨⟨(R u71 Z365 71),(R (R Z7459 u52 52) u116 116),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u65 Z1698 65),Z3321,(R (R Z5281 u86 86) u117 117)⟩,⟨Z599,(R u7 Z1987 7),Z3596,Z5623⟩,⟨(R u65 Z845 65),(R Z2291 u106 106),Z4002,Z6764⟩⟩,⟨⟨⟨(R Z164 u20 20),Z7107,(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R Z1339 u94 94) u122 122),(R u63 Z2843 63),(R Z4924 u86 86)⟩,⟨⟨Z440,(R (R Z7537 u52 52) u116 116),Z440,Z440⟩,Z1794,Z3375,(R (R Z5353 u42 42) u106 106)⟩,⟨Z680,(R Z2052 u38 38),Z3696,(R (R Z5759 u42 42) u106 106)⟩,⟨Z928,(R u62 (R u46 Z2358 46) 62),(R (R Z4275 u42 42) u106 106),(R (R Z6816 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z6867 u52 52) u116 116),(R u1 Z18 1),(R u1 Z18 1)⟩,(R (R (R Z1074 u86 86) u93 93) u117 117),Z2498,(R (R Z4570 u42 42) u106 106)⟩,⟨⟨(R u7 Z316 7),Z7227,(R u7 Z316 7),(R u7 Z316 7)⟩,(R (R (R u29 Z1472 29) u30 30) u61 61),(R u121 Z2963 121),(R Z5033 u120 120)⟩,⟨⟨Z540,(R (R Z7703 u52 52) u116 116),Z540,Z540⟩,(R Z1843 u52 52),Z3472,Z5441⟩,⟨(R u71 Z746 71),Z2212,Z3833,(R (R Z5860 u114 114) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6943,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u71 Z1165 71),Z2626,(R Z4769 u86 86)⟩,⟨⟨(R u71 Z333 71),(R (R Z7290 u52 52) u116 116),(R u71 Z333 71),(R u71 Z333 71)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5244 u86 86) u120 120)⟩,⟨⟨(R Z570 u28 28),(R (R Z7813 u52 52) u116 116),(R Z570 u28 28),(R Z570 u28 28)⟩,(R u118 (R u102 Z1953 102) 118),Z3564,(R Z5594 u117 117)⟩,⟨Z805,Z2259,Z3881,Z6733⟩⟩,⟨⟨⟨Z88,Z7039,Z88,Z88⟩,(R u57 Z1239 57),Z2735,(R (R Z4861 u42 42) u106 106)⟩,⟨⟨(R u1 Z396 1),(R (R Z7466 u52 52) u116 116),(R u1 Z396 1),(R u1 Z396 1)⟩,Z1712,Z3335,(R (R Z5289 u86 86) u120 120)⟩,⟨(R Z646 u93 93),(R u7 Z1995 7),Z3616,(R Z5641 u114 114)⟩,⟨(R u65 Z856 65),Z2295,Z4022,Z6787⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7141,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R Z1364 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z4933 u86 86) u117 117)⟩,⟨⟨(R Z462 u42 42),(R (R Z7559 u52 52) u116 116),(R Z462 u42 42),(R Z462 u42 42)⟩,Z1813,Z3386,(R (R (R Z5376 u42 42) u106 106) u114 114)⟩,⟨(R (R Z701 u94 94) u110 110),(R u102 Z2069 102),Z3754,(R (R (R Z5765 u42 42) u106 106) u120 120)⟩,⟨(R Z940 u20 20),(R u63 Z2409 63),(R (R Z4330 u42 42) u106 106),Z6830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6880,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1088,Z2507,(R (R Z4582 u42 42) u106 106)⟩,⟨⟨(R u71 Z320 71),(R (R Z7263 u52 52) u116 116),(R u71 Z320 71),(R u71 Z320 71)⟩,(R u63 Z1560 63),(R u57 Z3020 57),(R (R (R Z5198 u42 42) u86 86) u106 106)⟩,⟨⟨Z546,(R (R Z7774 u52 52) u116 116),Z546,Z546⟩,Z1853,Z3498,(R (R Z5466 u42 42) u106 106)⟩,⟨Z758,Z2223,Z3854,Z6713⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6973,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1174 71),(R Z2634 u52 52),(R (R Z4780 u86 86) u117 117)⟩,⟨⟨(R u7 Z339 7),(R (R Z7375 u52 52) u116 116),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1656 u94 94) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z5268 u42 42) u86 86) u106 106)⟩,⟨⟨(R u92 Z575 92),(R (R Z7825 u52 52) u116 116),(R u92 Z575 92),(R u92 Z575 92)⟩,(R u118 (R u102 Z1962 102) 118),Z3572,(R (R (R Z5611 u42 42) u106 106) u114 114)⟩,⟨Z809,Z2273,Z3885,Z6745⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z7049,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u121 Z1271 121),Z2825,(R (R (R Z4865 u42 42) u106 106) u120 120)⟩,⟨⟨(R u65 Z415 65),(R (R Z7481 u52 52) u116 116),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1767,Z3351,Z5315⟩,⟨Z653,(R u71 Z2019 71),Z3642,(R (R (R Z5666 u42 42) u106 106) u114 114)⟩,⟨Z882,Z2308,Z4086,Z6794⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z7165 u52 52) u116 116),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u92 (R u84 Z1428 84) 92),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4942 u42 42) u106 106)⟩,⟨⟨(R Z488 u106 106),(R (R Z7616 u52 52) u116 116),(R Z488 u106 106),(R Z488 u106 106)⟩,Z1818,Z3422,(R (R Z5380 u42 42) u106 106)⟩,⟨(R u7 Z707 7),(R u57 Z2097 57),Z3775,(R (R (R (R Z5775 u42 42) u106 106) u114 114) u117 117)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z2428,Z4362,Z6835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6903,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u7 Z1132 7),(R u121 Z2547 121),(R Z4686 u114 114)⟩,⟨⟨(R u71 Z325 71),Z7269,(R u71 Z325 71),(R u71 Z325 71)⟩,(R (R Z1601 u93 93) u127 127),(R u63 (R u57 Z3030 57) 63),(R Z5210 u86 86)⟩,⟨⟨Z551,(R (R Z7792 u52 52) u116 116),Z551,Z551⟩,(R Z1868 u116 116),Z3519,(R (R (R Z5470 u42 42) u106 106) u120 120)⟩,⟨Z777,Z2238,Z3861,Z6718⟩⟩,⟨⟨⟨(R u65 Z62 65),Z7005,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1184,Z2656,(R (R Z4803 u42 42) u106 106)⟩,⟨⟨(R u7 Z344 7),(R (R Z7409 u52 52) u116 116),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u1 Z1677 1),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R Z5272 u42 42) u86 86) u106 106)⟩,⟨⟨(R u92 Z589 92),(R (R Z7844 u52 52) u116 116),(R u92 Z589 92),(R u92 Z589 92)⟩,(R (R u102 Z1972 102) u110 110),Z3589,(R (R Z5615 u42 42) u106 106)⟩,⟨(R u1 Z823 1),Z2286,Z3939,Z6753⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7078,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R (R (R Z1314 u28 28) u30 30) u58 58),(R u63 Z2834 63),(R (R Z4898 u117 117) u120 120)⟩,⟨⟨(R u65 Z424 65),(R (R Z7510 u52 52) u116 116),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1779,Z3357,(R Z5324 u120 120)⟩,⟨(R u46 Z659 46),Z2035,Z3661,(R (R Z5753 u42 42) u106 106)⟩,⟨(R u84 Z892 84),(R (R Z2344 u110 110) u125 125),(R Z4246 u86 86),Z6810⟩⟩,⟨⟨⟨Z247,Z7195,Z247,Z247⟩,(R u92 (R u84 Z1435 84) 92),(R u57 Z2946 57),Z4983⟩,⟨⟨Z493,Z7634,Z493,Z493⟩,Z1823,Z3430,(R Z5394 u120 120)⟩,⟨(R u7 Z719 7),(R u121 Z2125 121),Z3801,(R (R (R (R Z5783 u42 42) u106 106) u117 117) u120 120)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R Z2451 u127 127),Z4462,(R (R Z6854 u52 52) u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z6864,(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1070 u86 86) u93 93),Z2485,(R (R Z4555 u42 42) u106 106)⟩,⟨⟨(R u7 Z303 7),Z7208,(R u7 Z303 7),(R u7 Z303 7)⟩,(R u29 Z1461 29),(R u121 Z2957 121),(R (R Z5019 u42 42) u106 106)⟩,⟨⟨Z514,(R (R Z7680 u52 52) u116 116),Z514,Z514⟩,Z1833,Z3445,Z5438⟩,⟨(R u71 Z736 71),Z2200,Z3826,(R (R Z5824 u114 114) u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6928,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u7 Z1148 7),(R (R Z2584 u52 52) u58 58),(R Z4734 u86 86)⟩,⟨⟨(R u71 Z330 71),(R (R Z7285 u52 52) u116 116),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1606,(R u121 Z3048 121),(R (R (R Z5237 u42 42) u86 86) u106 106)⟩,⟨⟨Z561,(R (R Z7806 u52 52) u116 116),Z561,Z561⟩,(R u102 Z1902 102),Z3547,(R Z5500 u120 120)⟩,⟨Z799,Z2250,Z3868,Z6728⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z7029 u52 52) u116 116),(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1205 u20 20),(R Z2662 u116 116),(R (R Z4839 u42 42) u106 106)⟩,⟨⟨(R u71 Z367 71),Z7461,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u65 Z1700 65),Z3323,(R Z5283 u86 86)⟩,⟨Z621,(R u7 Z1990 7),Z3613,(R Z5626 u114 114)⟩,⟨(R u65 Z847 65),(R Z2292 u106 106),(R (R Z4010 u42 42) u106 106),Z6772⟩⟩,⟨⟨⟨(R u84 Z183 84),Z7119,(R u84 Z183 84),(R u84 Z183 84)⟩,Z1341,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z4927 u42 42) u86 86) u106 106)⟩,⟨⟨Z443,Z7539,Z443,Z443⟩,Z1797,Z3382,(R (R Z5373 u42 42) u106 106)⟩,⟨Z683,(R Z2056 u38 38),Z3703,(R (R Z5761 u42 42) u106 106)⟩,⟨Z932,(R u62 (R u46 Z2364 46) 62),Z4278,Z6818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z6872 u52 52) u116 116),(R u65 Z19 65),(R u65 Z19 65)⟩,Z1077,(R (R Z2503 u110 110) u128 128),(R (R (R Z4576 u42 42) u106 106) u117 117)⟩,⟨⟨(R u7 Z317 7),Z7241,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1553,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5193 u86 86)⟩,⟨⟨Z543,Z7707,Z543,Z543⟩,(R Z1844 u52 52),Z3488,(R (R Z5444 u42 42) u106 106)⟩,⟨(R u71 Z748 71),Z2217,Z3835,(R Z5864 u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6944 u52 52) u116 116),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u71 Z1167 71),Z2629,(R Z4771 u86 86)⟩,⟨⟨(R u7 Z335 7),(R (R Z7292 u52 52) u116 116),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u92 Z1637 92),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5245 u86 86)⟩,⟨⟨(R Z571 u28 28),(R (R Z7815 u52 52) u116 116),(R Z571 u28 28),(R Z571 u28 28)⟩,(R u102 Z1954 102),Z3566,(R (R Z5608 u42 42) u106 106)⟩,⟨Z806,Z2260,Z3882,Z6739⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z7042,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u57 (R u29 Z1242 29) 57),(R (R Z2740 u54 54) u61 61),(R (R (R Z4862 u42 42) u106 106) u114 114)⟩,⟨⟨(R u1 Z398 1),Z7469,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u102 Z1739 102),Z3337,(R (R (R Z5299 u86 86) u114 114) u117 117)⟩,⟨Z647,(R u7 Z1997 7),Z3617,(R Z5648 u117 117)⟩,⟨Z859,(R u46 Z2296 46),(R Z4038 u120 120),Z6789⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z7143 u52 52) u116 116),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R Z1365 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z4934 u86 86) u120 120)⟩,⟨⟨Z472,Z7601,Z472,Z472⟩,Z1815,Z3388,(R (R Z5377 u42 42) u106 106)⟩,⟨(R (R Z702 u94 94) u110 110),Z2074,Z3756,(R (R Z5766 u42 42) u106 106)⟩,⟨(R u84 Z947 84),(R u63 Z2413 63),(R (R Z4331 u42 42) u106 106),Z6831⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6881 u52 52) u116 116),(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1098 u30 30) u54 54),(R u57 Z2509 57),(R (R Z4583 u42 42) u106 106)⟩,⟨⟨(R u71 Z321 71),Z7264,(R u71 Z321 71),(R u71 Z321 71)⟩,(R u63 Z1562 63),(R u57 Z3021 57),(R Z5200 u86 86)⟩,⟨⟨Z547,(R (R Z7780 u52 52) u116 116),Z547,Z547⟩,Z1859,Z3500,(R (R (R Z5467 u42 42) u106 106) u114 114)⟩,⟨Z764,Z2224,Z3858,Z6715⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z6980 u52 52) u116 116),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1175 71),(R Z2635 u52 52),(R Z4782 u86 86)⟩,⟨⟨(R u7 Z340 7),(R (R Z7381 u52 52) u116 116),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u1 Z1663 1),(R u63 Z3231 63),(R (R (R Z5269 u42 42) u86 86) u106 106)⟩,⟨⟨(R u92 Z582 92),(R (R Z7828 u52 52) u116 116),(R u92 Z582 92),(R u92 Z582 92)⟩,(R u102 Z1963 102),Z3574,(R (R Z5612 u42 42) u106 106)⟩,⟨Z810,Z2274,Z3886,(R (R Z6746 u52 52) u116 116)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z7051 u52 52) u116 116),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1288,Z2826,(R (R Z4866 u42 42) u106 106)⟩,⟨⟨(R u65 Z418 65),(R (R Z7484 u52 52) u116 116),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1768,Z3352,(R (R Z5317 u42 42) u106 106)⟩,⟨Z654,(R u71 Z2022 71),Z3651,(R (R (R Z5668 u42 42) u106 106) u117 117)⟩,⟨Z884,Z2310,Z4114,Z6795⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z7168 u52 52) u116 116),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u92 (R u84 Z1429 84) 92),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4956 u42 42) u106 106)⟩,⟨⟨(R Z489 u106 106),Z7618,(R Z489 u106 106),(R Z489 u106 106)⟩,Z1819,Z3424,(R Z5387 u120 120)⟩,⟨(R u7 Z710 7),(R Z2105 u42 42),Z3776,(R (R (R (R Z5776 u42 42) u106 106) u114 114) u120 120)⟩,⟨(R u92 (R u84 Z1004 84) 92),Z2438,(R (R Z4430 u42 42) u106 106),(R (R Z6837 u52 52) u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6905,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u7 Z1135 7),(R u121 Z2548 121),(R (R Z4709 u117 117) u120 120)⟩,⟨⟨(R u71 Z326 71),(R (R Z7270 u52 52) u116 116),(R u71 Z326 71),(R u71 Z326 71)⟩,(R (R Z1602 u93 93) u127 127),(R u63 (R u57 Z3031 57) 63),(R (R (R Z5212 u42 42) u86 86) u106 106)⟩,⟨⟨Z553,(R (R Z7796 u52 52) u116 116),Z553,Z553⟩,(R Z1869 u116 116),Z3521,(R (R Z5471 u42 42) u106 106)⟩,⟨Z780,Z2239,Z3862,Z6719⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z7007 u52 52) u116 116),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1196,Z2658,(R Z4807 u114 114)⟩,⟨⟨(R u71 Z361 71),(R (R Z7421 u52 52) u116 116),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u65 Z1689 65),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R (R (R Z5273 u42 42) u86 86) u106 106) u117 117)⟩,⟨⟨Z590,(R (R Z7846 u52 52) u116 116),Z590,Z590⟩,(R u7 Z1981 7),Z3591,Z5620⟩,⟨(R u1 Z825 1),Z2287,Z3974,Z6757⟩⟩,⟨⟨⟨Z141,(R (R Z7080 u52 52) u116 116),Z141,Z141⟩,(R u92 Z1316 92),(R u63 Z2836 63),(R Z4899 u117 117)⟩,⟨⟨(R u65 Z428 65),Z7513,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1782,Z3359,Z5340⟩,⟨Z663,Z2038,Z3663,(R (R Z5756 u42 42) u106 106)⟩,⟨(R u84 Z904 84),(R (R Z2345 u110 110) u125 125),(R Z4248 u86 86),Z6811⟩⟩,⟨⟨⟨Z268,Z7198,Z268,Z268⟩,(R u92 (R u84 Z1437 84) 92),(R u57 Z2947 57),(R (R Z5012 u42 42) u106 106)⟩,⟨⟨Z496,(R (R Z7641 u52 52) u116 116),Z496,Z496⟩,Z1825,Z3433,Z5431⟩,⟨(R u7 Z722 7),(R u121 Z2126 121),Z3803,(R (R (R Z5784 u42 42) u106 106) u117 117)⟩,⟨(R (R u84 Z1019 84) u116 116),Z2454,(R (R Z4474 u42 42) u106 106),Z6857⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p14436 ok14436)
