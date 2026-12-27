import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1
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
private def s34784 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391859) (lf 882806691430170636) (lf 90117)) (node (lf 8338730055520019054755) (lf 8265060162915189489688) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5704884293) (lf 1116992771199778870) (lf 5704884293) (lf 5704884293)) (node (lf 16040911075) (lf 1130480481410842632) (lf 16040911075) (lf 16040911075))) (node (node (lf 106507) (lf 1026915279751708683) (lf 891813891624452122) (lf 106507)) (node (lf 783720904639398026) (lf 819749697295401004) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121509793800333) (lf 1026943867054456890) (lf 121509793800333) (lf 121509793800333)) (node (lf 811059) (lf 1130507970141470742) (lf 811059) (lf 811059))) (node (node (lf 14161207443) (lf 136348770959418) (lf 909831590682116158) (lf 14161207443)) (node (lf 16174686381) (lf 1116987273641803820) (lf 16174686381) (lf 16174686381)) (node (lf 9002984002601856041108) (lf 1035933475868033088) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3252619) (lf 138001461477438) (lf 3252619) (lf 3252619))) (node (node (lf 7969822186296669536392) (lf 131949851967499) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 136902151184537) (lf 8486484157588052852788) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832804045) (lf 116556689129556) (lf 14832804045) (lf 14832804045)) (node (lf 3424567) (lf 828752500516749320) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204359) (lf 3441023) (lf 7305658332095684329492) (lf 1204359)) (node (lf 125905692565667) (lf 981868287690981400) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 1116992771199942710) (lf 1630279) (lf 1630279)) (node (lf 1974503) (lf 1130507969201946632) (lf 1974503) (lf 1974503))) (node (node (lf 13758472325) (lf 98961818288135) (lf 1071957877390688292) (lf 13758472325)) (node (lf 95119232770189) (lf 864785692227010604) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 136347495776314) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 1130525562596212762) (lf 1859763) (lf 1859763))) (node (node (lf 117110136283283) (lf 1080976069815566412) (lf 1071975470918910040) (lf 117110136283283)) (node (lf 819754100241744018) (lf 864790088797077556) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 48934106603545) (lf 1026932871938097228) (lf 48934106603545) (lf 48934106603545)) (node (lf 3195149) (lf 1130512371275055172) (lf 3195149) (lf 3195149))) (node (node (lf 1810573) (lf 774702707247513624) (lf 1810573) (lf 1810573)) (node (lf 434221) (lf 1035926878798266420) (lf 434221) (lf 434221)) (node (lf 105784551419033653416149022) (lf 126450951569494) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391821) (lf 7305703361494888349704) (lf 3391821) (lf 3391821)))) (node (node (node (lf 2483134469) (lf 819738704125280280) (lf 828747003898052630) (lf 2483134469)) (node (lf 10847144912192639614982) (lf 9150593950447406153752) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5973270537) (lf 954875276826345530) (lf 5973270537) (lf 5973270537)) (node (lf 15906676941) (lf 1130488178260787212) (lf 15906676941) (lf 15906676941))) (node (node (lf 1433735) (lf 100064886734902) (lf 1071957877524906022) (lf 1433735)) (node (lf 7449468971) (lf 8412670155297269645356) (lf 7449468971) (lf 7449468971)) (node (lf 925793) (lf 8265096213702441074752) (lf 925793) (lf 925793)) (node (lf 7986798647) (lf 1130534359360454692) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517438318590189256710) (lf 119855223881735) (lf 7969903275824812474438) (lf 84023517438318590189256710)) (node (lf 11437512780695877238806) (lf 8265006135112823734324) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8120901657) (lf 1035940071595622476) (lf 8120901657) (lf 8120901657)) (node (lf 3227927) (lf 6124949611188743929864) (lf 3227927) (lf 3227927))) (node (node (lf 12819095703) (lf 8264961083723387158552) (lf 12819095703) (lf 12819095703)) (node (lf 106115691372719) (lf 1116992771199549494) (lf 106115691372719) (lf 106115691372719)) (node (lf 1859683) (lf 1080983764853407834) (lf 1859683) (lf 1859683)) (node (lf 3473755) (lf 7453367386077380771848) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1105927) (lf 83572212875288) (lf 855785094336987158) (lf 1105927)) (node (lf 1450149) (lf 7822230229749414133804) (lf 1450149) (lf 1450149)) (node (lf 120410282221763) (lf 1117009263874179130) (lf 120410282221763) (lf 120410282221763)) (node (lf 131957436235950) (lf 1130496974890811412) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1187977) (lf 116553870163979) (lf 7969849217236121141290) (lf 1187977)) (node (lf 35737416622125) (lf 8855419034664868462636) (lf 35737416622125) (lf 35737416622125)) (node (lf 1744981) (lf 8412697187890150195264) (lf 1744981) (lf 1744981)) (node (lf 2056429) (lf 138001058709546) (lf 2056429) (lf 2056429))) (node (node (lf 10330573011789929414664) (lf 125352782102539) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12416639157) (lf 8265096207105371308084) (lf 12416639157) (lf 12416639157)) (node (lf 1558297154224209946) (lf 8265123246295321624660) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227943) (lf 7453151213295266594824) (lf 3227943) (lf 3227943))) (node (node (lf 1335331) (lf 1080947480969297944) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 8486421108292781178934) (lf 1597507) (lf 1597507)) (node (lf 1603336999258325028) (lf 1035953267077333092) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3408231) (lf 7010429357724455305228) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 286727) (lf 3408249) (lf 7969849200743446724620) (lf 286727)) (node (lf 55528894341157) (lf 8855355973274968883224) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 981884781439172662) (lf 117111747289283) (lf 117111747289283)) (node (lf 16040911015) (lf 1130485978969063432) (lf 16040911015) (lf 16040911015))) (node (node (lf 1155211) (lf 1080958476085461003) (lf 8191210137324945391642) (lf 1155211)) (node (lf 95668988559498) (lf 954857684640153644) (lf 95668988559498) (lf 95668988559498)) (node (lf 1062962225558880396) (lf 1117015860944044090) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056437) (lf 1130522263792844822) (lf 2056437) (lf 2056437))) (node (node (lf 29138736029715) (lf 105562176667712) (lf 891820490707484740) (lf 29138736029715)) (node (lf 16174817457) (lf 1116987274044571692) (lf 16174817457) (lf 16174817457)) (node (lf 48934106488855) (lf 9150666030031676768320) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 138001998348358) (lf 3350935) (lf 3350935))) (node (node (lf 10404368998033136959498) (lf 774702702684110872) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 4228341803) (lf 981883683269722164) (lf 4228341803) (lf 4228341803)) (node (lf 53332690034775) (lf 1035947767908483158) (lf 53332690034775) (lf 53332690034775)) (node (lf 3277119) (lf 6272640657369000624136) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335435) (lf 100064618266635) (lf 855785094202769428) (lf 1335435)) (node (lf 15369347237) (lf 83569997955096) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821735768159698950) (lf 1116992771602710582) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2040037) (lf 1130512367248523272) (lf 2040037) (lf 2040037))) (node (node (lf 253963) (lf 1008905279020367879) (lf 7305793448880598712356) (lf 253963)) (node (lf 792728653582860428) (lf 864785693569187884) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 136347898544186) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 1130496975964553252) (lf 2007269) (lf 2007269))) (node (node (lf 117110136316053) (lf 116554004594699) (lf 8781532989073698357310) (lf 117110136316053)) (node (lf 1387137825643986964) (lf 981883680853540916) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8120901719) (lf 8265123241897275113548) (lf 8120901719) (lf 8120901719)) (node (lf 3326221) (lf 1130514570432561222) (lf 3326221) (lf 3326221))) (node (node (lf 4228112411) (lf 7822230218754297856024) (lf 4228112411) (lf 4228112411)) (node (lf 69823350956091) (lf 9150666023434607001652) (lf 69823350956091) (lf 69823350956091)) (node (lf 123160269373646) (lf 8456585302) (lf 123160269373646) (lf 123160269373646)) (node (lf 3342673) (lf 855785093397463048) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630814725) (lf 864774700399067160) (lf 6272631657866327261206) (lf 4630814725)) (node (lf 12282355879) (lf 8855464059666025971736) (lf 12282355879) (lf 12282355879)) (node (lf 729097) (lf 1026932871938015290) (lf 729097) (lf 729097)) (node (lf 1957999) (lf 1130494775330652172) (lf 1957999) (lf 1957999))) (node (node (lf 1695919) (lf 981884783653765174) (lf 7305793449980110340134) (lf 1695919)) (node (lf 11879702699) (lf 9150539918246993887276) (lf 11879702699) (lf 11879702699)) (node (lf 12396716473472877428752) (lf 8855392024062220468288) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 16577781943) (lf 138001058676774) (lf 16577781943) (lf 16577781943))) (node (node (lf 100615582834835) (lf 1035951068658057312) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015642841255) (lf 8855301945472603127860) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930329) (lf 1117004865827848268) (lf 136904298930329) (lf 136904298930329)) (node (lf 3522841) (lf 7231754255613330292744) (lf 3522841) (lf 3522841))) (node (node (lf 1581215) (lf 8855256894083166552088) (lf 1581215) (lf 1581215)) (node (lf 105565935550622) (lf 864791189785149494) (lf 105565935550622) (lf 105565935550622)) (node (lf 7181492323) (lf 1117012562812010586) (lf 7181492323) (lf 7181492323)) (node (lf 3342687) (lf 7453376393276635529224) (lf 3342687) (lf 3342687)))) (node (node (node (lf 581639) (lf 819749699509993516) (lf 972878684648833046) (lf 581639)) (node (lf 12416589961) (lf 8412526040109193527340) (lf 12416589961) (lf 12416589961)) (node (lf 981896882577490058) (lf 125351037157434) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131407076245678) (lf 1103490770289606676) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1543675923) (lf 119856096297018) (lf 891813893100847152) (lf 1543675923)) (node (lf 62126769446929) (lf 1008900881645305900) (lf 62126769446929) (lf 62126769446929)) (node (lf 12544182333624451366932) (lf 8412724209487914467392) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1941725) (lf 1130514568553513002) (lf 1941725) (lf 1941725))) (node (node (lf 12416393367) (lf 1080990361923141643) (lf 12416393367) (lf 12416393367)) (node (lf 106115288719513) (lf 9150539922645040398388) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956933029675210) (lf 1008922873220038740) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162411) (lf 6051207670890045292552) (lf 3162411) (lf 3162411))) (node (node (lf 2886000675) (lf 7822284261949826400280) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 954863182332723254) (lf 13356277955) (lf 13356277955)) (node (lf 15906676901) (lf 1080989263351119972) (lf 15906676901) (lf 15906676901)) (node (lf 3391851) (lf 7969660049559096819724) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548883) (lf 3506553) (lf 8191327223218675843084) (lf 548883)) (node (lf 10773348927599370608674) (lf 8043735262827291246616) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 117111747289221) (lf 9150593966940080570422) (lf 117111747289221) (lf 117111747289221)) (node (lf 127008828350631) (lf 1103473177297993736) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155085) (lf 819754091852234759) (lf 828755800930730020) (lf 1155085)) (node (lf 26941055131661) (lf 1026915279751823404) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 1080989262411497530) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 1130494776270176282) (lf 2056439) (lf 2056439))) (node (node (lf 46732801155093) (lf 105562445267008) (lf 1071964475802632260) (lf 46732801155093)) (node (lf 3959857203) (lf 7822239241346715402292) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 8265096220299510841420) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3514795) (lf 138003608961118) (lf 3514795) (lf 3514795))) (node (node (lf 14698111123) (lf 774702704563159064) (lf 14698111123) (lf 14698111123)) (node (lf 34638576050203) (lf 8855446060660679245876) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701903) (lf 1026943867054456918) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227975) (lf 7305658325498614562824) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597603) (lf 125353386082315) (lf 999900282278887444) (lf 1597603)) (node (lf 99517413499013) (lf 8265123213309972791320) (lf 99517413499013) (lf 99517413499013)) (node (lf 126457193447558) (lf 981890277923356730) (lf 126457193447558) (lf 126457193447558)) (node (lf 58830516477995) (lf 1130522262853320712) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187975) (lf 1026919680415924276) (lf 828759099599880230) (lf 1187975)) (node (lf 1062946280693858444) (lf 7822338316140471222316) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 8265060184905422045248) (lf 16040845519) (lf 16040845519)) (node (lf 8523817079) (lf 1103489671851704356) (lf 8523817079) (lf 8523817079))) (node (node (lf 117110136283269) (lf 123154362794070) (lf 7969903271426765963326) (lf 117110136283269)) (node (lf 1098979476296319140) (lf 98963160514612) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526963769429) (lf 1008918473831350348) (lf 66526963769429) (lf 66526963769429)) (node (lf 3260687) (lf 1130525565817438282) (lf 3260687) (lf 3260687))) (node (node (lf 6375858207) (lf 8486313005409049673752) (lf 6375858207) (lf 6375858207)) (node (lf 69823216705591) (lf 954863182198292534) (lf 69823216705591) (lf 69823216705591)) (node (lf 123160269275294) (lf 8486511200076538052698) (lf 123160269275294) (lf 123160269275294)) (node (lf 3473749) (lf 972878683709308936) (lf 3473749) (lf 3473749)))) (node (node (node (lf 13221568645) (lf 83571944112152) (lf 828753600967917590) (lf 13221568645)) (node (lf 11208532105) (lf 8855473066865280729112) (lf 11208532105) (lf 11208532105)) (node (lf 58829979639883) (lf 1117004865827602490) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826572574799) (lf 1130507969470382092) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 3288473613) (lf 100062672109579) (lf 8191246172719034187814) (lf 3288473613)) (node (lf 11745452199) (lf 1026915279752052780) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 1008911876090413120) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161176) (lf 1103490771497566246) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 819742003801809030) (lf 1117015860944044043) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 135802505322647) (lf 918833285802065972) (lf 135802505322647) (lf 135802505322647)) (node (lf 136354006204568) (lf 981901273039814740) (lf 136354006204568) (lf 136354006204568)) (node (lf 3293467) (lf 8190984947447971807240) (lf 3293467) (lf 3293467))) (node (node (lf 15101075615) (lf 918817891968040984) (lf 15101075615) (lf 15101075615)) (node (lf 1581121) (lf 8486367065097252634678) (lf 1581121) (lf 1581121)) (node (lf 15369789603) (lf 8855473106447699329120) (lf 15369789603) (lf 15369789603)) (node (lf 3490145) (lf 7969903241739952013320) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1630343) (lf 864785690750451719) (lf 8191210135125922136086) (lf 1630343)) (node (lf 828759099600830600) (lf 9150395803058917769260) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5167996941) (lf 8456421434) (lf 5167996941) (lf 5167996941)) (node (lf 16175194349) (lf 1130534358286712852) (lf 16175194349) (lf 16175194349))) (node (node (lf 3422773267) (lf 126450682773515) (lf 7305766433879904206896) (lf 3422773267)) (node (lf 91882494649641645491191824) (lf 1026915280154820652) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311307530389) (lf 9150593972437638709312) (lf 119311307530389) (lf 119311307530389)) (node (lf 1720444884563640382) (lf 138001058758704) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10268876937) (lf 131950455947370) (lf 10268876937) (lf 10268876937)) (node (lf 136901614297241) (lf 1026919677798563892) (lf 136901614297241) (lf 136901614297241)) (node (lf 9224371956382669815962) (lf 9150611997831264501844) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309867) (lf 7231799291609604079624) (lf 3309867) (lf 3309867))) (node (node (lf 11476967587) (lf 8486367048604578218008) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 8855392018564662329398) (lf 13624729795) (lf 13624729795)) (node (lf 1892455) (lf 9150666050922397696102) (lf 1892455) (lf 1892455)) (node (lf 3244399) (lf 7969732107153134878732) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 828752501322055700) (lf 1138821)) (node (lf 11611185315) (lf 954846691000483864) (lf 11611185315) (lf 11611185315)) (node (lf 954875284410613892) (lf 8855464076158700388406) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9076870067985174806694) (lf 1130500272620437512) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 9887797121270329483274) (lf 98965375107124) (lf 855785095276511268) (lf 9887797121270329483274)) (node (lf 26941055082509) (lf 1116987273641410604) (lf 26941055082509) (lf 26941055082509)) (node (lf 909391) (lf 1080990361923141690) (lf 909391) (lf 909391)) (node (lf 2056419) (lf 1130507970409906202) (lf 2056419) (lf 2056419))) (node (node (lf 10268876947) (lf 1026932871938015243) (lf 1071965575314260038) (lf 10268876947)) (node (lf 12148170915) (lf 8486322028001467220020) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 8855392030659290234956) (lf 1777753) (lf 1777753)) (node (lf 3211529) (lf 1130514569895690302) (lf 3211529) (lf 3211529))) (node (node (lf 10403094669) (lf 8486276976612030644248) (lf 10403094669) (lf 10403094669)) (node (lf 483381) (lf 9150611980239078457396) (lf 483381) (lf 483381)) (node (lf 52232909938719) (lf 1035953265466703958) (lf 52232909938719) (lf 52232909938719)) (node (lf 3195211) (lf 7231889363602151653384) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409359877) (lf 810731499300257799) (lf 7969876226739257507860) (lf 1409359877)) (node (lf 1368103) (lf 981868290106933272) (lf 1368103) (lf 1368103)) (node (lf 5973270597) (lf 105560230330426) (lf 5973270597) (lf 5973270597)) (node (lf 1630361895557480490) (lf 1130534357481406472) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1302667) (lf 1080962874132037643) (lf 891813892429758502) (lf 1302667)) (node (lf 4228259887) (lf 8486421102795223040044) (lf 4228259887) (lf 4228259887)) (node (lf 925775) (lf 8855355995265201438784) (lf 925775) (lf 925775)) (node (lf 8523800679) (lf 1103500666968145956) (lf 8523800679) (lf 8523800679))) (node (node (lf 30238650343447) (lf 8456421387) (lf 7969885260326791331908) (lf 30238650343447)) (node (lf 1499191) (lf 7527136372163099492404) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 1026932872340865100) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195157) (lf 1130534363252768862) (lf 3195157) (lf 3195157))) (node (node (lf 1826975) (lf 819738698957897752) (lf 1826975) (lf 1826975)) (node (lf 96111964126363120197550110) (lf 1026920777309962294) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 193520556818520) (lf 1026940568922259546) (lf 193520556818520) (lf 193520556818520)) (node (lf 3424599) (lf 7305766411889671651336) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074183301) (lf 1035911484024225803) (lf 7453250300183650320406) (lf 11074183301)) (node (lf 1450151) (lf 6715425585324827770924) (lf 1450151) (lf 1450151)) (node (lf 99740291233317385855918090) (lf 1026937269984591930) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 69826438324303) (lf 1130534357749841932) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 401425) (lf 100064014286859) (lf 972878685991010346) (lf 401425)) (node (lf 16040452263) (lf 94566456410156) (lf 16040452263) (lf 16040452263)) (node (lf 14295916739) (lf 1080969471202082880) (lf 14295916739) (lf 14295916739)) (node (lf 136905775325369) (lf 1130525563401519142) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 48929945346069) (lf 1035953265466703883) (lf 48929945346069) (lf 48929945346069)) (node (lf 9076626847213796245654) (lf 8486421107193269551156) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 116555346788436) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227941) (lf 6493920521460625080328) (lf 3227941) (lf 3227941))) (node (node (lf 1843345) (lf 1008889885857628184) (lf 1843345) (lf 1843345)) (node (lf 12953575609) (lf 864791192469504054) (lf 12953575609) (lf 12953575609)) (node (lf 1876069) (lf 1080987064327864416) (lf 1876069) (lf 1876069)) (node (lf 3424613) (lf 6124985642184786214924) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9739988966106397196292) (lf 94567060389932) (lf 7969885235038023893014) (lf 9739988966106397196292)) (node (lf 90067113590792198824411146) (lf 7822239236948668891180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849541) (lf 119853881704506) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507124990128) (lf 1130494776001740822) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12013707411) (lf 9329000506) (lf 7969885249331675054128) (lf 12013707411)) (node (lf 132503030849709) (lf 8855473077860397006892) (lf 132503030849709) (lf 132503030849709)) (node (lf 119311307415701) (lf 8855464081656258527296) (lf 119311307415701) (lf 119311307415701)) (node (lf 3187075) (lf 1130512369932877872) (lf 3187075) (lf 3187075))) (node (node (lf 119309428007061) (lf 8456585227) (lf 119309428007061) (lf 119309428007061)) (node (lf 16711622837) (lf 1116991671688151092) (lf 16711622837) (lf 16711622837)) (node (lf 1810651) (lf 9150621005030519259220) (lf 1810651) (lf 1810651)) (node (lf 3309873) (lf 7231817306008113594376) (lf 3309873) (lf 3309873))) (node (node (lf 12013854883) (lf 864774699795087384) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 1026920777310191670) (lf 15235375299) (lf 15235375299)) (node (lf 61029808136231) (lf 131949851967594) (lf 61029808136231) (lf 61029808136231)) (node (lf 3408241) (lf 7969759128750899150860) (lf 3408241) (lf 3408241)))))) (node (node (node (node (node (lf 155653) (lf 3506547) (lf 891813890684928012) (lf 155653)) (node (lf 1351717) (lf 8412634115505134338072) (lf 1351717) (lf 1351717)) (node (lf 6778626117) (lf 100064014549046) (lf 6778626117) (lf 6778626117)) (node (lf 15504007367) (lf 1103463281693196296) (lf 15504007367) (lf 15504007367))) (node (node (lf 221195) (lf 1035922479140667403) (lf 909828290133966874) (lf 221195)) (node (lf 783720904639398026) (lf 819749698637578284) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 130305886822541) (lf 1035951066443415610) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 1130511268676403222) (lf 679987) (lf 679987))) (node (node (lf 12013756563) (lf 8456192011) (lf 972881985465417790) (lf 12013756563)) (node (lf 132504104607917) (lf 94566456573996) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002017000365523092) (lf 1080969471202246720) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3285391) (lf 134703329247300) (lf 3285391) (lf 3285391))) (node (node (lf 1269787) (lf 136348771008632) (lf 1269787) (lf 1269787)) (node (lf 16711622809) (lf 981883681927544884) (lf 16711622809) (lf 16711622809)) (node (lf 1810645) (lf 1080980467258097748) (lf 1810645) (lf 1810645)) (node (lf 3522871) (lf 7231862342004387381256) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335431) (lf 3473791) (lf 828759098391920660) (lf 1335431)) (node (lf 125906229436579) (lf 1008889885857857560) (lf 125906229436579) (lf 125906229436579)) (node (lf 5839052867) (lf 100064014712886) (lf 5839052867) (lf 5839052867)) (node (lf 2040039) (lf 1103489669972656136) (lf 2040039) (lf 2040039))) (node (node (lf 13758734477) (lf 98961818288139) (lf 7231979450987862016036) (lf 13758734477)) (node (lf 130303739125901) (lf 8265006130714777223212) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449731143) (lf 8456585274) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 1130534358689366042) (lf 1728691) (lf 1728691))) (node (node (lf 12147957909) (lf 1080976068271767563) (lf 1071978769453793374) (lf 12147957909)) (node (lf 1482805) (lf 918833285130829876) (lf 1482805) (lf 1482805)) (node (lf 6510288983) (lf 1035940071327055948) (lf 6510288983) (lf 6510288983)) (node (lf 3244301) (lf 1103500669115629636) (lf 3244301) (lf 3244301))) (node (node (lf 120956615032972) (lf 810731499703140376) (lf 120956615032972) (lf 120956615032972)) (node (lf 1564735) (lf 1080962874132480052) (lf 1564735) (lf 1564735)) (node (lf 105785658228184424664121374) (lf 1080990361923141718) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3440973) (lf 7453277314084833198088) (lf 3440973) (lf 3440973)))) (node (node (node (lf 4630618117) (lf 83566776221703) (lf 7010456384819777716246) (lf 4630618117)) (node (lf 10847144912193109417990) (lf 1008889887871205400) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 729157) (lf 112155958018106) (lf 729157) (lf 729157)) (node (lf 15906676909) (lf 1103472078054785036) (lf 15906676909) (lf 15906676909))) (node (node (lf 1695879) (lf 918834388870463542) (lf 7231979452087373643814) (lf 1695879)) (node (lf 4228243495) (lf 8486457131592242069548) (lf 4228243495) (lf 4228243495)) (node (lf 794641) (lf 8412670166292385923136) (lf 794641) (lf 794641)) (node (lf 7986667575) (lf 1130496976098770982) (lf 7986667575) (lf 7986667575))) (node (node (lf 84023517546404981246148614) (lf 119855828156506) (lf 8191327255104513048646) (lf 84023517546404981246148614)) (node (lf 105015777091751) (lf 8412580087702768582708) (lf 105015777091751) (lf 105015777091751)) (node (lf 136904298930389) (lf 8855473095452583051340) (lf 136904298930389) (lf 136904298930389)) (node (lf 3277079) (lf 6272523563778688778248) (lf 3277079) (lf 3277079))) (node (node (lf 14966579351) (lf 8412535036313332006936) (lf 14966579351) (lf 14966579351)) (node (lf 106115691372703) (lf 100064014319670) (lf 106115691372703) (lf 106115691372703)) (node (lf 6913040483) (lf 1117012562409242714) (lf 6913040483) (lf 6913040483)) (node (lf 3490139) (lf 7969876220142187741192) (lf 3490139) (lf 3490139)))) (node (node (node (lf 73735) (lf 810742494416699403) (lf 882806692101259286) (lf 73735)) (node (lf 12416491657) (lf 810742496698466348) (lf 12416491657) (lf 12416491657)) (node (lf 8043708269824413548682) (lf 116556688949306) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1080995317645164718) (lf 1130500273425743892) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 11879456905) (lf 5771837451) (lf 8781505956480817807402) (lf 11879456905)) (node (lf 35737416605713) (lf 9150566939844758159404) (lf 35737416605713) (lf 35737416605713)) (node (lf 48933972254741) (lf 8486484164185122619456) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056413) (lf 1130507971483648042) (lf 2056413) (lf 2056413))) (node (node (lf 1261056275853262856) (lf 126450951569415) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 101717107974297) (lf 8412670159695316156468) (lf 101717107974297) (lf 101717107974297)) (node (lf 1558295504352788506) (lf 981901275455766612) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260711) (lf 7969660047360073564168) (lf 3260711) (lf 3260711))) (node (node (lf 2617548835) (lf 1116976278525132824) (lf 2617548835) (lf 2617548835)) (node (lf 5033730115) (lf 918834386655871030) (lf 5033730115) (lf 5033730115)) (node (lf 195719848296484) (lf 1080989262411546724) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424615) (lf 7231790286609372577804) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 286731) (lf 3424633) (lf 7305793435686459179020) (lf 286731)) (node (lf 55528357404677) (lf 9150503878454858579992) (lf 55528357404677) (lf 55528357404677)) (node (lf 125907840311491) (lf 981884782781349942) (lf 125907840311491) (lf 125907840311491)) (node (lf 16577781959) (lf 1130488177992351752) (lf 16577781959) (lf 16577781959))) (node (node (lf 1269899) (lf 1116987274648551468) (lf 6272640672762163413028) (lf 1269899)) (node (lf 1417261) (lf 94563771826220) (lf 1417261) (lf 1417261)) (node (lf 1062970472097464460) (lf 123153758814266) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007267) (lf 1130525562327777302) (lf 2007267) (lf 2007267))) (node (node (lf 46730922074131) (lf 1035933474257109003) (lf 909834889216999492) (lf 46730922074131)) (node (lf 8855301943827497320592) (lf 819754092120686644) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232641470487) (lf 1080969472141819968) (lf 52232641470487) (lf 52232641470487)) (node (lf 3416479) (lf 138002266783818) (lf 3416479) (lf 3416479))) (node (node (lf 10404369013426501148682) (lf 7084324427007554584600) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4228341787) (lf 8412724202890844700724) (lf 4228341787) (lf 4228341787)) (node (lf 53332690034767) (lf 119853881704534) (lf 53332690034767) (lf 53332690034767)) (node (lf 3350935) (lf 6494001586253917896712) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597579) (lf 112159246352395) (lf 882806691967041556) (lf 1597579)) (node (lf 12148056197) (lf 1080947480969527320) (lf 12148056197) (lf 12148056197)) (node (lf 127007486173379) (lf 918839882200645690) (lf 127007486173379) (lf 127007486173379)) (node (lf 2040049) (lf 1103492968507588616) (lf 2040049) (lf 2040049))) (node (node (lf 385055) (lf 1008905279020367883) (lf 7969885242734605287460) (lf 385055)) (node (lf 1062946280693907620) (lf 8855301941074556616748) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714443) (lf 7822338327135587500096) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 1130500274499485732) (lf 2007253) (lf 2007253))) (node (node (lf 12147925125) (lf 1008922873824018516) (lf 7969885257028256448574) (lf 12147925125)) (node (lf 101716973740181) (lf 1008905279020417076) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973401625) (lf 8486484170782192386124) (lf 5973401625) (lf 5973401625)) (node (lf 3162383) (lf 1103500669249847366) (lf 3162383) (lf 3162383))) (node (node (lf 6375596059) (lf 810731501582188568) (lf 6375596059) (lf 6375596059)) (node (lf 35738356211743) (lf 1080962875072053300) (lf 35738356211743) (lf 35738356211743)) (node (lf 1008928926708908190) (lf 131949851967574) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3375445) (lf 882806691161735176) (lf 3375445) (lf 3375445)))) (node (node (node (lf 9463472261) (lf 918817891967762439) (lf 828752501456273430) (lf 9463472261)) (node (lf 15503646887) (lf 9150611964845915668504) (lf 15503646887) (lf 15503646887)) (node (lf 1663051) (lf 1035940071326974010) (lf 1663051) (lf 1663051)) (node (lf 62129856929895) (lf 1130496974353940492) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7600842271574581133446) (lf 1008906381149601846) (lf 7969876236634862157862) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 954857687458938924) (lf 11879702695) (lf 11879702695)) (node (lf 1728595) (lf 9150539929242110165056) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 1130507971215212582) (lf 2039929) (lf 2039929))) (node (node (lf 6715326495144419672198) (lf 1035951066443415563) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642841239) (lf 9150449850652492824628) (lf 105015642841239) (lf 105015642841239)) (node (lf 136354476007636) (lf 112158642618444) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162395) (lf 7305541231908302716936) (lf 3162395) (lf 3162395))) (node (node (lf 1843359) (lf 9150404799263056248856) (lf 1843359) (lf 1843359)) (node (lf 105565935485086) (lf 8043645207327418089526) (lf 105565935485086) (lf 105565935485086)) (node (lf 6913024067) (lf 8486529217773582450784) (lf 6913024067) (lf 6913024067)) (node (lf 3375457) (lf 7969885227341442498568) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122439) (lf 94561892663303) (lf 999900282413105174) (lf 1122439)) (node (lf 1515697) (lf 8486313016404165951532) (lf 1515697) (lf 1515697)) (node (lf 981897982089117834) (lf 126450683002938) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1974385) (lf 1130512368053829652) (lf 1974385) (lf 1974385))) (node (node (lf 1812111379) (lf 123154631229498) (lf 972878686393663536) (lf 1812111379)) (node (lf 11215908654132681342992) (lf 9150593961442522431532) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1531270608053633044) (lf 8486511185782886891584) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 137455329968348) (lf 1130522265135022122) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 14563877015) (lf 1117019159478976523) (lf 14563877015) (lf 14563877015)) (node (lf 136902151184567) (lf 954862085505450036) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224371956933029675162) (lf 8486529211176512684116) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195179) (lf 6124994647185017716744) (lf 3195179) (lf 3195179))) (node (node (lf 3422871587) (lf 864774697110732824) (lf 3422871587) (lf 3422871587)) (node (lf 13624713411) (lf 8412670160794827784246) (lf 13624713411) (lf 13624713411)) (node (lf 15369543845) (lf 1080990361923174502) (lf 15369543845) (lf 15369543845)) (node (lf 3441003) (lf 8191020978444014092300) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548899) (lf 3539321) (lf 828744804740546580) (lf 548899)) (node (lf 10773348923200854310916) (lf 8265096191712208519192) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 125907840311429) (lf 1008906380545622070) (lf 125907840311429) (lf 125907840311429)) (node (lf 135805726941383) (lf 1130494775062216712) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9887652990688889487364) (lf 819754091852234763) (lf 7969759141945038684196) (lf 9887652990688889487364)) (node (lf 3020251173) (lf 1035922479140782124) (lf 3020251173) (lf 3020251173)) (node (lf 647243) (lf 1117018059967332410) (lf 647243) (lf 647243)) (node (lf 2023651) (lf 1130496975293464602) (lf 2023651) (lf 2023651))) (node (node (lf 10182836929063844724740) (lf 112159246434380) (lf 909835988728627270) (lf 10182836929063844724740)) (node (lf 3959873587) (lf 819754093999734836) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151126) (lf 8412670172889455689804) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3547567) (lf 138004682702958) (lf 3547567) (lf 3547567))) (node (node (lf 981871590588432522) (lf 8043555118842196099096) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 32439015923739) (lf 9150593965840568942644) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825498701855) (lf 1035951066443415638) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293511) (lf 7969741112153366380552) (lf 3293511) (lf 3293511)))) (node (node (node (lf 7158066364012550996100) (lf 9060565003) (lf 1071957876316946452) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 8412697165899917639704) (lf 125906229502117) (lf 125906229502117)) (node (lf 126457663250566) (lf 1008911876090232890) (lf 126457663250566) (lf 126457663250566)) (node (lf 1630363545429098570) (lf 1103503963624030216) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1302673) (lf 1035926877187244043) (lf 7305703377987562766374) (lf 1302673)) (node (lf 1433647) (lf 918828887755554860) (lf 1433647) (lf 1433647)) (node (lf 1071978770998051014) (lf 8412634137495366893632) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147495) (lf 1103490771363348516) (lf 8121147495) (lf 8121147495))) (node (node (lf 7822230218758660702340) (lf 126450683002891) (lf 8191327250706466537534) (lf 7822230218758660702340)) (node (lf 1098979476296319124) (lf 1080962874132086836) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332287332377) (lf 9150593979034708475980) (lf 53332287332377) (lf 53332287332377)) (node (lf 3293455) (lf 1130534361910591562) (lf 3293455) (lf 3293455))) (node (node (lf 1302683) (lf 8855247886883911794712) (lf 1302683) (lf 1302683)) (node (lf 69823216705583) (lf 100061329965110) (lf 69823216705583) (lf 69823216705583)) (node (lf 122610177917086) (lf 1008926170412744794) (lf 122610177917086) (lf 122610177917086)) (node (lf 3490133) (lf 999900281473581064) (lf 3490133) (lf 3490133)))) (node (node (node (lf 10000375941) (lf 83568655269899) (lf 7305658333195195957270) (lf 10000375941)) (node (lf 1368229) (lf 9150620972045170425880) (lf 1368229) (lf 1368229)) (node (lf 58829979607107) (lf 112158642372666) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324327) (lf 1130512367516958732) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 139277) (lf 100064887128118) (lf 828759099868315690) (lf 139277)) (node (lf 12819226795) (lf 94565114232876) (lf 12819226795) (lf 12819226795)) (node (lf 5839151171) (lf 1026926274868330560) (lf 5839151171) (lf 5839151171)) (node (lf 25233924184) (lf 1130512369261789222) (lf 25233924184) (lf 25233924184))) (node (node (lf 819742003734659206) (lf 1117015862219309152) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 8043699249423435006004) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354476007576) (lf 1008922871206690900) (lf 136354476007576) (lf 136354476007576)) (node (lf 3326235) (lf 5534689829625983565832) (lf 3326235) (lf 3326235))) (node (node (lf 1581209) (lf 954846689523875864) (lf 1581209) (lf 1581209)) (node (lf 4362592305) (lf 864791191127326774) (lf 4362592305) (lf 4362592305)) (node (lf 15504007363) (lf 1035951068054077536) (lf 15504007363) (lf 15504007363)) (node (lf 3514795) (lf 8191327221019652587528) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1122313) (lf 864785690750451723) (lf 7305793441184017317910) (lf 1122313)) (node (lf 1400875) (lf 810742499382820908) (lf 1400875) (lf 1400875)) (node (lf 42336231399437) (lf 1008926169741606970) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192107185) (lf 1130488178931875862) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5570256915) (lf 7114014727) (lf 7969849220534656024624) (lf 5570256915)) (node (lf 11216124835161333678096) (lf 9150611975841031946284) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 117112149942421) (lf 1008911878103760960) (lf 117112149942421) (lf 117112149942421)) (node (lf 1720444884563509310) (lf 1130507971886301232) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 12416393365) (lf 131948912394251) (lf 12416393365) (lf 12416393365)) (node (lf 12953526453) (lf 1035926877187522612) (lf 12953526453) (lf 12953526453)) (node (lf 15101305051) (lf 1026937271729553492) (lf 15101305051) (lf 15101305051)) (node (lf 3178801) (lf 7305586267904576503816) (lf 3178801) (lf 3178801))) (node (node (lf 12013838499) (lf 864774698452910104) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 9150539923744552026166) (lf 14161600707) (lf 14161600707)) (node (lf 61029808365639) (lf 1080990362862747750) (lf 61029808365639) (lf 61029808365639)) (node (lf 3285391) (lf 828753600296828940) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 7305649324896429572116) (lf 1204357)) (node (lf 12148056227) (lf 8855392002071987912728) (lf 12148056227) (lf 12148056227)) (node (lf 1026932878448541828) (lf 1026920779055136822) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16711999717) (lf 134702523547656) (lf 16711999717) (lf 16711999717))) (node (node (lf 9887797121270128132100) (lf 864790088797028363) (lf 882806693040783396) (lf 9887797121270128132100)) (node (lf 97318390292645) (lf 94566456180780) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 1117019159478976570) (lf 5302214727) (lf 5302214727)) (node (lf 2056403) (lf 1130511268944838682) (lf 2056403) (lf 2056403))) (node (node (lf 117108257235091) (lf 1035940073541779532) (lf 972888582535184458) (lf 117108257235091)) (node (lf 12148170899) (lf 819754095341912116) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 9150539935839179931724) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227913) (lf 1130525565012131902) (lf 3227913) (lf 3227913))) (node (node (lf 14832328845) (lf 774702705905336344) (lf 14832328845) (lf 14832328845)) (node (lf 483373) (lf 1026919679543509044) (lf 483373) (lf 483373)) (node (lf 69825364451407) (lf 125351439925334) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244363) (lf 7305676339897124077576) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483101701) (lf 810731504870522904) (lf 7453376399873705295892) (lf 2483101701)) (node (lf 56628540203047) (lf 8412724187497681911832) (lf 56628540203047) (lf 56628540203047)) (node (lf 4765294601) (lf 1080969471201902650) (lf 4765294601) (lf 4765294601)) (node (lf 16175177957) (lf 1103463281961631756) (lf 16175177957) (lf 16175177957))) (node (node (lf 1433739) (lf 1116991671687872523) (lf 909828290939273254) (lf 1433739)) (node (lf 7449485359) (lf 918828890439909420) (lf 7449485359) (lf 7449485359)) (node (lf 794701) (lf 9150503900445091135552) (lf 794701) (lf 794701)) (node (lf 8523800663) (lf 1103503965503078436) (lf 8523800663) (lf 8523800663))) (node (node (lf 47830836387863) (lf 1008926172627337306) (lf 8191246189211708604484) (lf 47830836387863)) (node (lf 30239992635415) (lf 7822284277342989189172) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120967257) (lf 8855464088253328293964) (lf 8120967257) (lf 8120967257)) (node (lf 3227925) (lf 5460866824533992112136) (lf 3227925) (lf 3227925))) (node (node (lf 10671579287) (lf 7084369463003828371480) (lf 10671579287) (lf 10671579287)) (node (lf 96114251527134608856825886) (lf 1035927976698921014) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101321433) (lf 1035947768177016922) (lf 15101321433) (lf 15101321433)) (node (lf 3490135) (lf 7969849198544423469064) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221666949) (lf 83571944275992) (lf 8191120063133374562326) (lf 13221666949)) (node (lf 12416508041) (lf 810742494819418156) (lf 12416508041) (lf 12416508041)) (node (lf 99740291233317385788735498) (lf 1035944469373550650) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 110620845065368920025317422) (lf 1130488178797658132) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731940489) (lf 105557411708939) (lf 999900283755282474) (lf 9731940489)) (node (lf 16040583343) (lf 8412697176895033917484) (lf 16040583343) (lf 16040583343)) (node (lf 14295916691) (lf 1116998268757917760) (lf 14295916691) (lf 14295916691)) (node (lf 16711884985) (lf 1103512761730449446) (lf 16711884985) (lf 16711884985))) (node (node (lf 48929945346057) (lf 125351439925259) (lf 48929945346057) (lf 48929945346057)) (node (lf 9076653869361651826838) (lf 8855355988668131672116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 50033349713947) (lf 1080980466318360660) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309861) (lf 828743704423596040) (lf 3309861) (lf 3309861))) (node (node (lf 1843393) (lf 1026904284635545624) (lf 1843393) (lf 1843393)) (node (lf 12953575601) (lf 918834385313693750) (lf 12953575601) (lf 12953575601)) (node (lf 195719848542276) (lf 1117015861346893920) (lf 195719848542276) (lf 195719848542276)) (node (lf 3457381) (lf 6272559594774731063308) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10268778629) (lf 94563771711499) (lf 828753601236353050) (lf 10268778629)) (node (lf 90068884478223274941366282) (lf 819749695953223724) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130305886871749) (lf 1080983764853276730) (lf 130305886871749) (lf 130305886871749)) (node (lf 974947) (lf 1130496975025029142) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 131948912001035) (lf 8191246178216592326704) (lf 14161191059)) (node (lf 12953460911) (lf 9150620983040286703660) (lf 12953460911) (lf 12953460911)) (node (lf 121510330671253) (lf 1026926276613275712) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195139) (lf 1130514568956166192) (lf 3195139) (lf 3195139))) (node (node (lf 12416393353) (lf 9329164394) (lf 12416393353) (lf 12416393353)) (node (lf 136901614280857) (lf 98964502921268) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101305045) (lf 1035944470984310868) (lf 15101305045) (lf 15101305045)) (node (lf 3391797) (lf 7305604282303086018568) (lf 3391797) (lf 3391797))) (node (node (lf 15235080355) (lf 7822338305145354944536) (lf 15235080355) (lf 15235080355)) (node (lf 8338874188302428700867) (lf 1035927976699150390) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13208400242012121219142) (lf 136347898544234) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457393) (lf 828759097855049740) (lf 3457393) (lf 3457393)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 909828289194442764) (lf 286725)) (node (lf 55528357404707) (lf 8486421091800106762264) (lf 55528357404707) (lf 55528357404707)) (node (lf 6778691653) (lf 8265123229802647207990) (lf 6778691653) (lf 6778691653)) (node (lf 16577847527) (lf 1130484879457419272) (lf 16577847527) (lf 16577847527))) (node (node (lf 352267) (lf 94565113888779) (lf 972878684917268506) (lf 352267)) (node (lf 95669055742090) (lf 864785690750566444) (lf 95669055742090) (lf 95669055742090)) (node (lf 1062970472097464516) (lf 123152416636986) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1666396739890462770) (lf 1130512368188047382) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 7748434236364146507923) (lf 9329164346) (lf 999903583229689918) (lf 7748434236364146507923)) (node (lf 132503030833297) (lf 9150666019036560490540) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834291348) (lf 1116998268758081600) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3293443) (lf 138001864130628) (lf 3293443) (lf 3293443))) (node (node (lf 50031738740763) (lf 6641602569237720039448) (lf 50031738740763) (lf 50031738740763)) (node (lf 9150449853405433594008) (lf 8855419039062914973748) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1810637) (lf 1117009264277127252) (lf 1810637) (lf 1810637)) (node (lf 3391803) (lf 7305649318299359805448) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597575) (lf 3506559) (lf 7305703368091958116372) (lf 1597575)) (node (lf 12148121765) (lf 1026904284635775000) (lf 12148121765) (lf 12148121765)) (node (lf 6912860231) (lf 9150666024534118629430) (lf 6912860231) (lf 6912860231)) (node (lf 16712081637) (lf 1130511267736879112) (lf 16712081637) (lf 16712081637))) (node (node (lf 7527046280383705464964) (lf 981883680853491723) (lf 7305766427282834440228) (lf 7527046280383705464964)) (node (lf 97318390243469) (lf 8412580083304722071596) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 1117024657037197370) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 1103473179177041956) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14295441557) (lf 1117004867103031372) (lf 7305793463174249873470) (lf 14295441557)) (node (lf 3557187621) (lf 954862082686664756) (lf 3557187621) (lf 3557187621)) (node (lf 66526963769431) (lf 112157300277324) (lf 66526963769431) (lf 66526963769431)) (node (lf 3260685) (lf 1130525565414785092) (lf 3260685) (lf 3260685))) (node (node (lf 1302559) (lf 7084360455804573614104) (lf 1302559) (lf 1302559)) (node (lf 35738356244535) (lf 1116991671688314932) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658228184424395685918) (lf 126452293746774) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3490125) (lf 7969786148149640167432) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483200005) (lf 83572212318232) (lf 7305604289999667413014) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 8486529178191163850776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 565257) (lf 981896874993221690) (lf 565257) (lf 565257)) (node (lf 15906480301) (lf 1130493675819008012) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433759) (lf 954863182198259719) (lf 7305766428382346068006) (lf 1433759)) (node (lf 7449468967) (lf 954857686116761644) (lf 7449468967) (lf 7449468967)) (node (lf 925713) (lf 8486457142587358347328) (lf 925713) (lf 925713)) (node (lf 16712130791) (lf 1130500274633703462) (lf 16712130791) (lf 16712130791))) (node (node (lf 84023517546408279848181766) (lf 119856096591962) (lf 8781650087062056714310) (lf 84023517546408279848181766)) (node (lf 105015777091735) (lf 8486367063997741006900) (lf 105015777091735) (lf 105015777091735)) (node (lf 123709622493337) (lf 1035940072937799756) (lf 123709622493337) (lf 123709622493337)) (node (lf 3293463) (lf 6493884492663606050824) (lf 3293463) (lf 3293463))) (node (node (lf 14966841503) (lf 8486322012608304431128) (lf 14966841503) (lf 14966841503)) (node (lf 864796144030826654) (lf 7527136373262611120182) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181475939) (lf 119855224012890) (lf 7181475939) (lf 7181475939)) (node (lf 3277151) (lf 8191237149027105013768) (lf 3277151) (lf 3277151)))) (node (node (node (lf 188423) (lf 810742500255236140) (lf 891813891356016662) (lf 188423)) (node (lf 1515685) (lf 8043591158634331406380) (lf 1515685) (lf 1515685)) (node (lf 927853687049044106) (lf 119852807929914) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 131957436039342) (lf 138001058529300) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1450129) (lf 9328836666) (lf 7305793452179133595690) (lf 1450129)) (node (lf 62126769446957) (lf 981879285223211052) (lf 62126769446957) (lf 62126769446957)) (node (lf 1531272257522516036) (lf 8855419045659984740416) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2007277) (lf 1130511270018580522) (lf 2007277) (lf 2007277))) (node (node (lf 10268893333) (lf 126450951569419) (lf 10268893333) (lf 10268893333)) (node (lf 136901614297269) (lf 8486457135990288580660) (lf 136901614297269) (lf 136901614297269)) (node (lf 122610379350219) (lf 8412724220483030745172) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309863) (lf 8191020976244990836744) (lf 3309863) (lf 3309863))) (node (node (lf 2885984291) (lf 83571339903000) (lf 2885984291) (lf 2885984291)) (node (lf 5033746499) (lf 8855355989767643299894) (lf 5033746499) (lf 5033746499)) (node (lf 15369789637) (lf 1117018059967381604) (lf 15369789637) (lf 15369789637)) (node (lf 3457383) (lf 7305577262904345001996) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 7969876222341210996748) (lf 548875)) (node (lf 55528894275589) (lf 918817895323631640) (lf 55528894275589) (lf 55528894275589)) (node (lf 125908377182403) (lf 8486511180285328752694) (lf 125908377182403) (lf 125908377182403)) (node (lf 15503777959) (lf 1103472077786349576) (lf 15503777959) (lf 15503777959))) (node (node (lf 1400971) (lf 1116987273641295883) (lf 828753601907441700) (lf 1400971)) (node (lf 26941055131685) (lf 981879282807029804) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854107422429315212) (lf 1035953265466703930) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007251) (lf 1130534358420930582) (lf 2007251) (lf 2007251))) (node (node (lf 29138736029701) (lf 105560230330375) (lf 972885284000301124) (lf 29138736029701)) (node (lf 1466419) (lf 7084369478396991160372) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 1116998269160849472) (lf 52232641372183) (lf 52232641372183)) (node (lf 3449251) (lf 134704671424600) (lf 3449251) (lf 3449251))) (node (node (lf 85232590957989897410068490) (lf 7527046284777389129752) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3959775259) (lf 8486511179185817124916) (lf 3959775259) (lf 3959775259)) (node (lf 69825498701915) (lf 1080983764853276758) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522881) (lf 828753600028393480) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 9060401163) (lf 891813891221798932) (lf 1335443)) (node (lf 15369412773) (lf 1116976278525362200) (lf 15369412773) (lf 15369412773)) (node (lf 113263053914246) (lf 954868679756480570) (lf 113263053914246) (lf 113263053914246)) (node (lf 136355549855972) (lf 1130514566271811592) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 81605370723245044590002182) (lf 1026919677798285319) (lf 828755801064947750) (lf 81605370723245044590002182)) (node (lf 1062946280693907596) (lf 9150449846254446313516) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972615) (lf 918839882871832640) (lf 14966972615) (lf 14966972615)) (node (lf 2007221) (lf 138001058660388) (lf 2007221) (lf 2007221))) (node (node (lf 14295408773) (lf 1035944469373550603) (lf 8191246185913173721150) (lf 14295408773)) (node (lf 99517816152213) (lf 1026919677798334516) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882073) (lf 981896877409255500) (lf 66526426882073) (lf 66526426882073)) (node (lf 3211535) (lf 1130525565549002822) (lf 3211535) (lf 3211535))) (node (node (lf 4228112407) (lf 8264952076524132401176) (lf 4228112407) (lf 4228112407)) (node (lf 69823350956087) (lf 864791188308705334) (lf 69823350956087) (lf 69823350956087)) (node (lf 123160269373598) (lf 136347898544214) (lf 123160269373598) (lf 123160269373598)) (node (lf 3391829) (lf 891813890416492552) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000343173) (lf 918817895927611416) (lf 7305649325995941199894) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 1026904286380720152) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50032947060803) (lf 112157300195386) (lf 50032947060803) (lf 50032947060803)) (node (lf 69826572574827) (lf 1130500272888872972) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1187857) (lf 1026920777309929483) (lf 7453376409769309945894) (lf 1187857)) (node (lf 12819243183) (lf 981879282807259180) (lf 12819243183) (lf 12819243183)) (node (lf 5839167571) (lf 954868682575216704) (lf 5839167571) (lf 5839167571)) (node (lf 206716307161176) (lf 1103489671985922086) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 711652314142883974) (lf 1080987064931844192) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015642742935) (lf 864790092957876276) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159866671256) (lf 9150666036628746534988) (lf 123159866671256) (lf 123159866671256)) (node (lf 3195163) (lf 7453115184498247565320) (lf 3195163) (lf 3195163))) (node (node (lf 12953313433) (lf 819738703521300504) (lf 12953313433) (lf 12953313433)) (node (lf 864796144030826654) (lf 8265006136212335362102) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7181459523) (lf 8855464099248444571744) (lf 7181459523) (lf 7181459523)) (node (lf 3408225) (lf 8191246156226359771144) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1237127) (lf 94561892663307) (lf 1071957876451164182) (lf 1237127)) (node (lf 1450121) (lf 810742498040643628) (lf 1450121) (lf 1450121)) (node (lf 1679437) (lf 7114244154) (lf 1679437) (lf 1679437)) (node (lf 7584210993) (lf 1130514567077117972) (lf 7584210993) (lf 7584210993))) (node (node (lf 3422724115) (lf 125351036928011) (lf 1071957878195994672) (lf 3422724115)) (node (lf 11216124835161333678124) (lf 1008900882987483180) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1531272257522401300) (lf 1008911876761583680) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 69826438225983) (lf 1130525563669954602) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 119307280507017) (lf 126452293746699) (lf 119307280507017) (lf 119307280507017)) (node (lf 12416639129) (lf 981883680853770292) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956933029609626) (lf 1026937270387376212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244331) (lf 6493929528659879837704) (lf 3244331) (lf 3244331))) (node (node (lf 6644097059) (lf 8265006119719660945432) (lf 6644097059) (lf 6644097059)) (node (lf 14161584323) (lf 8486457137089800208438) (lf 14161584323) (lf 14161584323)) (node (lf 130307497435301) (lf 1117019159479009382) (lf 130307497435301) (lf 130307497435301)) (node (lf 3457387) (lf 8781316788803793485836) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 7305586274501646270484) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 8412670144302153367576) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125908377182341) (lf 8486529194683838267446) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143297191) (lf 1130496974085505032) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9887797105876965343236) (lf 819754097556504628) (lf 828759099465662500) (lf 9887797105876965343236)) (node (lf 24741897609229) (lf 94565114003500) (lf 24741897609229) (lf 24741897609229)) (node (lf 647239) (lf 125352782102586) (lf 647239) (lf 647239)) (node (lf 2023635) (lf 1130500273828397082) (lf 2023635) (lf 2023635))) (node (node (lf 10182981044251920580612) (lf 981896878281670732) (lf 972886383511928902) (lf 10182981044251920580612)) (node (lf 3959840787) (lf 8264961099116549947444) (lf 3959840787) (lf 3959840787)) (node (lf 103367511405016791359471638) (lf 8486457149184428113996) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3383707) (lf 1130511271360757822) (lf 3383707) (lf 3383707))) (node (node (lf 1269909) (lf 8264916047727113371672) (lf 1269909) (lf 1269909)) (node (lf 11584834533905444192282) (lf 1008905281033994292) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 52232909938767) (lf 1080987063388209238) (lf 52232909938767) (lf 52232909938767)) (node (lf 3342663) (lf 6494019600652427411464) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1089541) (lf 136348502523915) (lf 7305766418486741418004) (lf 1089541)) (node (lf 125906229436549) (lf 8486484142194890063896) (lf 125906229436549) (lf 125906229436549)) (node (lf 1035941177349128326) (lf 1026926274868150330) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1630363545429098538) (lf 1130525561388253192) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1433745) (lf 98963160465419) (lf 855785095410728998) (lf 1433745)) (node (lf 3288719403) (lf 8043699245025388494892) (lf 3288719403) (lf 3288719403)) (node (lf 647245) (lf 8486421113790339317824) (lf 647245) (lf 647245)) (node (lf 8121147479) (lf 1130512369127571492) (lf 8121147479) (lf 8121147479))) (node (node (lf 1237015) (lf 131950455947350) (lf 8781623061066245931070) (lf 1237015)) (node (lf 1098977826827436180) (lf 1116991671687921716) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901717) (lf 1008918475173527628) (lf 8120901717) (lf 8120901717)) (node (lf 3326223) (lf 1130525566756962392) (lf 3326223) (lf 3326223))) (node (node (lf 1302679) (lf 9150395792063801491480) (lf 1302679) (lf 1302679)) (node (lf 69823216705567) (lf 981884780365168694) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843297) (lf 8855446081551400173658) (lf 1843297) (lf 1843297)) (node (lf 3539285) (lf 1071957875511640072) (lf 3539285) (lf 3539285)))) (node (node (node (lf 11074117765) (lf 1008889888475185176) (lf 7969741119849947774998) (lf 11074117765)) (node (lf 12416589991) (lf 1035911485635477528) (lf 12416589991) (lf 12416589991)) (node (lf 99739700883462732043010058) (lf 116554004594746) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076833871) (lf 1130514566540247052) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 3288473609) (lf 1080963975187660854) (lf 7969786166841337839658) (lf 3288473609)) (node (lf 16040452267) (lf 1080958476085805100) (lf 16040452267) (lf 16040452267)) (node (lf 5839151123) (lf 1035933474257289280) (lf 5839151123) (lf 5839151123)) (node (lf 16712130777) (lf 1130514568285077542) (lf 16712130777) (lf 16712130777))) (node (node (lf 1253401) (lf 123154363039840) (lf 1253401) (lf 1253401)) (node (lf 9076653869361651925158) (lf 8265060178308352278580) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1117015867454554264) (lf 1026937269984608340) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3178789) (lf 6051198663690790535176) (lf 3178789) (lf 3178789))) (node (node (lf 1843353) (lf 83568655548440) (lf 1843353) (lf 1843353)) (node (lf 175926223028272) (lf 8855301946572114755638) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504007331) (lf 1117015860944126048) (lf 15504007331) (lf 15504007331)) (node (lf 3375461) (lf 5534689831825006821388) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1677795333) (lf 918828887084204043) (lf 7969876227838769135638) (lf 1677795333)) (node (lf 58827831877675) (lf 819749694074175532) (lf 58827831877675) (lf 58827831877675)) (node (lf 5167947789) (lf 1026940568519524410) (lf 5167947789) (lf 5167947789)) (node (lf 16175194289) (lf 1103472078725873686) (lf 16175194289) (lf 16175194289))) (node (node (lf 10134659219) (lf 9060565050) (lf 7305793455477668479024) (lf 10134659219)) (node (lf 11216124835161333661712) (lf 1026915281496997932) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 121510599237829) (lf 8486529200181396406336) (lf 121510599237829) (lf 121510599237829)) (node (lf 1720444884026638398) (lf 1103489672657010736) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14563877013) (lf 136348770959466) (lf 14563877013) (lf 14563877013)) (node (lf 136902151184565) (lf 98963160743988) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832853205) (lf 1035944469642133588) (lf 14832853205) (lf 14832853205)) (node (lf 3211569) (lf 7969669054559328321544) (lf 3211569) (lf 3211569))) (node (node (lf 15235063971) (lf 8855301930079440338968) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 954863185017077814) (lf 15235342531) (lf 15235342531)) (node (lf 61029808365607) (lf 1117019159881777254) (lf 61029808365607) (lf 61029808365607)) (node (lf 3309935) (lf 7305658327697637818380) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 7969732111551181389844) (lf 1335429)) (node (lf 15369281699) (lf 9150539907251877609496) (lf 15369281699) (lf 15369281699)) (node (lf 1026937276495052932) (lf 1035927978309894198) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892581) (lf 138001058430984) (lf 1892581) (lf 1892581))) (node (node (lf 13758505101) (lf 918833285130780683) (lf 891813892295540772) (lf 13758505101)) (node (lf 97318390292621) (lf 7527136367765052981292) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 126452293746746) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 1130512368456482842) (lf 2056371) (lf 2056371))) (node (node (lf 12147925139) (lf 1035940071326973963) (lf 999910180299456586) (lf 12147925139)) (node (lf 12282388643) (lf 8855256909476329340980) (lf 12282388643) (lf 12282388643)) (node (lf 5973401685) (lf 981896874993303628) (lf 5973401685) (lf 5973401685)) (node (lf 3293449) (lf 1130534361105285182) (lf 3293449) (lf 3293449))) (node (node (lf 1220749) (lf 8855211858086892765208) (lf 1220749) (lf 1220749)) (node (lf 532533) (lf 8855473082258443518004) (lf 532533) (lf 532533)) (node (lf 69825364418639) (lf 1080989262411497558) (lf 69825364418639) (lf 69825364418639)) (node (lf 3342667) (lf 828759097586614280) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630585349) (lf 810731499300257803) (lf 7969885233938512265236) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 8486511163792654336024) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 729159) (lf 1116998268757737530) (lf 729159) (lf 729159)) (node (lf 16175177933) (lf 1130484879725854732) (lf 16175177933) (lf 16175177933))) (node (node (lf 1695883) (lf 1116991672963498036) (lf 972878685722574886) (lf 1695883)) (node (lf 3154468903) (lf 954857684774584364) (lf 3154468903) (lf 3154468903)) (node (lf 925773) (lf 918839885556187200) (lf 925773) (lf 925773)) (node (lf 8523800631) (lf 1130525563267301412) (lf 8523800631) (lf 8523800631))) (node (node (lf 47832447000599) (lf 1035947767908483083) (lf 8781541999571487998020) (lf 47832447000599)) (node (lf 34638307581975) (lf 864790090273521716) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288921) (lf 9150611993433217990732) (lf 6510288921) (lf 6510288921)) (node (lf 3162391) (lf 5534653800828964536328) (lf 3162391) (lf 3162391))) (node (node (lf 12819095707) (lf 7822239225953552613400) (lf 12819095707) (lf 12819095707)) (node (lf 96114251527134608588390430) (lf 100062672142390) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15101305049) (lf 8855473103149164445786) (lf 15101305049) (lf 15101305049)) (node (lf 3391835) (lf 8781505937789120135176) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13221798021) (lf 1080947482513244184) (lf 7305703369191469744150) (lf 13221798021)) (node (lf 1515687) (lf 7084360466799689891884) (lf 1515687) (lf 1515687)) (node (lf 113813212455107) (lf 116555346772026) (lf 113813212455107) (lf 113813212455107)) (node (lf 110621361578709332299202606) (lf 1103472078591655956) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1187981) (lf 112155286781963) (lf 7231979454286396899370) (lf 1187981)) (node (lf 8781505959783715651750) (lf 8486484153190006341676) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698569923) (lf 105561572687936) (lf 14698569923) (lf 14698569923)) (node (lf 1121531563521802424) (lf 1130534359494672422) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 48929945329673) (lf 1080989263955099748) (lf 48929945329673) (lf 48929945329673)) (node (lf 9076653868811560468630) (lf 918833288486420532) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275530) (lf 1117009263874195540) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162407) (lf 7231790284410349322248) (lf 3162407) (lf 3162407))) (node (node (lf 15101075609) (lf 1035911484024504344) (lf 15101075609) (lf 15101075609)) (node (lf 12953526449) (lf 8043699250522946633782) (lf 12953526449) (lf 12953526449)) (node (lf 195719848542244) (lf 1035953265735155812) (lf 195719848542244) (lf 195719848542244)) (node (lf 3506533) (lf 6493920523659648335884) (lf 3506533) (lf 3506533)))) (node (node (node (lf 684626317392527492) (lf 94567328825388) (lf 828755800259641370) (lf 684626317392527492)) (node (lf 90068884532267570048622602) (lf 8043600165833586163756) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 1117012562409111610) (lf 112713566560397) (lf 112713566560397)) (node (lf 974931) (lf 1130500273559961622) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 131950724382778) (lf 882809992917844030) (lf 10403111059)) (node (lf 16174686383) (lf 1035922480751755308) (lf 16174686383) (lf 16174686383)) (node (lf 9003002018649834406084) (lf 1035933474525855808) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3219847) (lf 1130525564072607792) (lf 3219847) (lf 3219847))) (node (node (lf 14563877001) (lf 1117024658043895920) (lf 14563877001) (lf 14563877001)) (node (lf 12953526425) (lf 8265123228703135580212) (lf 12953526425) (lf 12953526425)) (node (lf 15101305037) (lf 1080980466318524500) (lf 15101305037) (lf 15101305037)) (node (lf 3522869) (lf 7969687068957837836296) (lf 3522869) (lf 3522869))) (node (node (lf 12013887651) (lf 918817892639277080) (lf 12013887651) (lf 12013887651)) (node (lf 1613893) (lf 100062672371766) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219110) (lf 1117024657439916144) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3482023) (lf 7969786150348663422988) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 548869) (lf 3375481) (lf 972878683977744396) (lf 548869)) (node (lf 55528894275619) (lf 918817893981454360) (lf 55528894275619) (lf 55528894275619)) (node (lf 55531042086981) (lf 8412697182392592056374) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040911047) (lf 1103464381204840456) (lf 16040911047) (lf 16040911047))) (node (node (lf 614411) (lf 94567328989228) (lf 999900282681540634) (lf 614411)) (node (lf 94569476931722) (lf 918828887084318764) (lf 94569476931722) (lf 94569476931722)) (node (lf 990904631520952460) (lf 1080987063388209210) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023669) (lf 1130514567211335702) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 918839882200645639) (lf 1071961177267748926) (lf 1220629)) (node (lf 12953460881) (lf 1080958477025542188) (lf 12953460881) (lf 12953460881)) (node (lf 52232775720983) (lf 105561572851776) (lf 52232775720983) (lf 52232775720983)) (node (lf 3318163) (lf 134703463465030) (lf 3318163) (lf 3318163))) (node (node (lf 10404224882845061103626) (lf 6715389545532692463640) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 4228341811) (lf 9150566944242804670516) (lf 4228341811) (lf 4228341811)) (node (lf 1826911) (lf 1026940568519524438) (lf 1826911) (lf 1826911)) (node (lf 3244351) (lf 7969732104954111623176) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1204363) (lf 83571943604235) (lf 7969786154746709934100) (lf 1204363)) (node (lf 11611185285) (lf 1035911484024733720) (lf 11611185285) (lf 11611185285)) (node (lf 6912925767) (lf 1080963974583681078) (lf 6912925767) (lf 6912925767)) (node (lf 1974501) (lf 1103490769484300296) (lf 1974501) (lf 1974501))) (node (node (lf 253969) (lf 981883684142137396) (lf 7969849213937586257956) (lf 253969)) (node (lf 130303739076749) (lf 8486367059599694495788) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 131949851967546) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 1130494776941264932) (lf 2040053) (lf 2040053))) (node (node (lf 117108257235077) (lf 116557292945492) (lf 7969876249829001691198) (lf 117108257235077)) (node (lf 3557072917) (lf 98961818337332) (lf 3557072917) (lf 3557072917)) (node (lf 53332287348761) (lf 1080976068271849548) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293453) (lf 1130534361507938372) (lf 3293453) (lf 3293453))) (node (node (lf 2080595991) (lf 7527082313574408159256) (lf 2080595991) (lf 2080595991)) (node (lf 35738356244511) (lf 98964503085108) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025195727) (lf 131948912394326) (lf 123710025195727) (lf 123710025195727)) (node (lf 3178833) (lf 8191147077034557440008) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630683653) (lf 864774695634010119) (lf 8191048005539336503318) (lf 4630683653)) (node (lf 12282290339) (lf 1026904285038542872) (lf 12282290339) (lf 12282290339)) (node (lf 5973254153) (lf 1008918473160097850) (lf 5973254153) (lf 5973254153)) (node (lf 1080994217999302828) (lf 1103473177566429196) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1695903) (lf 954863182198259723) (lf 7969849215037097885734) (lf 1695903)) (node (lf 7449600047) (lf 8855392013067104190508) (lf 7449600047) (lf 7449600047)) (node (lf 7584096273) (lf 954868681233039424) (lf 7584096273) (lf 7584096273)) (node (lf 16712130743) (lf 134702523793446) (lf 16712130743) (lf 16712130743))) (node (node (lf 84023517546408279781031942) (lf 1026943869403299936) (lf 8191327257303536304202) (lf 84023517546408279781031942)) (node (lf 101717107859607) (lf 864790091615698996) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762026649) (lf 1080976068272013388) (lf 136903762026649) (lf 136903762026649)) (node (lf 3490073) (lf 828739306377019400) (lf 3490073) (lf 3490073))) (node (node (lf 1302681) (lf 819738702179123224) (lf 1302681) (lf 1302681)) (node (lf 105565935550638) (lf 7822284278442500816950) (lf 105565935550638) (lf 105565935550638)) (node (lf 6778806339) (lf 1080983765792981082) (lf 6778806339) (lf 6778806339)) (node (lf 3318163) (lf 8781532959386884407304) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 819749699241558060) (lf 909828289865531414) (lf 319495)) (node (lf 1351817) (lf 8264952087519248678956) (lf 1351817) (lf 1351817)) (node (lf 981897982156300426) (lf 123151745466426) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1080995317645164718) (lf 1130507970007253012) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1204243) (lf 119852807700491) (lf 855785096081817648) (lf 1204243)) (node (lf 62125695672337) (lf 8412724198492798189612) (lf 62125695672337) (lf 62125695672337)) (node (lf 1531272257522515988) (lf 981890280339488832) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2007261) (lf 1130512369530224682) (lf 2007261) (lf 2007261))) (node (node (lf 10268893321) (lf 1080990363466727526) (lf 10268893321) (lf 10268893321)) (node (lf 12953526455) (lf 8855392017465150701620) (lf 12953526455) (lf 12953526455)) (node (lf 122610245001371) (lf 9150593983432754987092) (lf 122610245001371) (lf 122610245001371)) (node (lf 3326247) (lf 8781316786604770230280) (lf 3326247) (lf 3326247))) (node (node (lf 3422855203) (lf 7527136356769936703512) (lf 3422855203) (lf 3422855203)) (node (lf 5570650179) (lf 918834387998048310) (lf 5570650179) (lf 5570650179)) (node (lf 15906676933) (lf 125352782151780) (lf 15906676933) (lf 15906676933)) (node (lf 3359083) (lf 7453151215494289850380) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 286739) (lf 3473785) (lf 7969885229540465754124) (lf 286739)) (node (lf 10773132750418740527108) (lf 954846689658306584) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377247941) (lf 1008906379203444790) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407143526599) (lf 1130493675550572552) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1663115) (lf 1116987274916986924) (lf 7305658340891777351716) (lf 1663115)) (node (lf 3288703019) (lf 1008900880973905964) (lf 3288703019) (lf 3288703019)) (node (lf 1062970472097415308) (lf 125351439925306) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007219) (lf 1130493676758532122) (lf 2007219) (lf 2007219))) (node (node (lf 46730922074117) (lf 105560230330379) (lf 999906881764573252) (lf 46730922074117)) (node (lf 3691421747) (lf 7527091336166825705524) (lf 3691421747) (lf 3691421747)) (node (lf 65427317907479) (lf 954875276960628812) (lf 65427317907479) (lf 65427317907479)) (node (lf 3482023) (lf 138003206307928) (lf 3482023) (lf 3482023))) (node (node (lf 14698143899) (lf 7822194189957278826520) (lf 14698143899) (lf 14698143899)) (node (lf 34638576115755) (lf 1008905279691817012) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825498701911) (lf 1117012562409111638) (lf 69825498701911) (lf 69825498701911)) (node (lf 3547567) (lf 7231871349203642138632) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 123154362793995) (lf 972878684514615316) (lf 1597587)) (node (lf 15369281669) (lf 83571340132376) (lf 15369281669) (lf 15369281669)) (node (lf 1035941177349128326) (lf 105558888153146) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076604459) (lf 1103500665089097736) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187979) (lf 1026919677798285323) (lf 7453250308979743342630) (lf 1187979)) (node (lf 1062944631225090188) (lf 864785694911365164) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714439) (lf 8043699256020504772672) (lf 16040714439) (lf 16040714439)) (node (lf 2023543) (lf 1130507971080994852) (lf 2023543) (lf 2023543))) (node (node (lf 14295670933) (lf 119855827861590) (lf 8781541996272953114686) (lf 14295670933)) (node (lf 101716973625493) (lf 1035926877187293236) (lf 101716973625493) (lf 101716973625493)) (node (lf 6510288981) (lf 8412724216084984234060) (lf 6510288981) (lf 6510288981)) (node (lf 3244303) (lf 1130534361642156102) (lf 3244303) (lf 3244303))) (node (node (lf 6375596055) (lf 8412526029114077249560) (lf 6375596055) (lf 6375596055)) (node (lf 34638576148527) (lf 918834384642457654) (lf 34638576148527) (lf 34638576148527)) (node (lf 1008928926708908190) (lf 8412724223781565628506) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3424597) (lf 909828288926007304) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074084997) (lf 954846692946640920) (lf 7969732112650693017622) (lf 11074084997)) (node (lf 12416508069) (lf 1035911484293300248) (lf 12416508069) (lf 12416508069)) (node (lf 58829979623499) (lf 1080976068271767610) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574823) (lf 138001058463756) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1140957193) (lf 1035927976698888203) (lf 7969885243834116915238) (lf 1140957193)) (node (lf 16040468655) (lf 1008900880974135340) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 981890277923536960) (lf 6107603027) (lf 6107603027)) (node (lf 25233924214) (lf 1130511269750145062) (lf 25233924214) (lf 25233924214))) (node (node (lf 819738705199775878) (lf 1117015861950873696) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 135802505322663) (lf 7822338320538517733428) (lf 135802505322663) (lf 135802505322663)) (node (lf 1117015867454554264) (lf 1080976069211586636) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3277083) (lf 7969624018563054534664) (lf 3277083) (lf 3277083))) (node (node (lf 15100797081) (lf 864774695634288664) (lf 15100797081) (lf 15100797081)) (node (lf 105015575691422) (lf 8412580088802280210486) (lf 105015575691422) (lf 105015575691422)) (node (lf 15369789635) (lf 9150612004428334268512) (lf 15369789635) (lf 15369789635)) (node (lf 3440993) (lf 8781541966586139164680) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1368199) (lf 94567328596012) (lf 7305766419586253045782) (lf 1368199)) (node (lf 1515657) (lf 8855247897879028072492) (lf 1515657) (lf 1515657)) (node (lf 5167996997) (lf 131948912230458) (lf 5167996997) (lf 5167996997)) (node (lf 202317723713584) (lf 1130525562193559572) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1812127763) (lf 125353654517818) (lf 7231979457584931782704) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 8486529189186280128556) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 119311307530437) (lf 8855446067257749012544) (lf 119311307530437) (lf 119311307530437)) (node (lf 1720444884563640414) (lf 1130534359763107882) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 119309428007063) (lf 131948912394247) (lf 119309428007063) (lf 119309428007063)) (node (lf 16711622839) (lf 1008905279020646452) (lf 16711622839) (lf 16711622839)) (node (lf 9224362949183415074970) (lf 8855464092651374805076) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260715) (lf 828744803935240200) (lf 3260715) (lf 3260715))) (node (node (lf 3422904355) (lf 8412580072309605793816) (lf 3422904355) (lf 3422904355)) (node (lf 15235326147) (lf 954863183674900534) (lf 15235326147) (lf 15235326147)) (node (lf 9003074083391570215076) (lf 126452293779558) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506539) (lf 7305586270103599759372) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 7305604288900155785236) (lf 1106053)) (node (lf 10773348927599370608644) (lf 8486457120597125791768) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1026937276964839618) (lf 1026920777712959542) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 135805189808295) (lf 1103478674856214536) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017446539126980612) (lf 98959939239947) (lf 7969786163542802956324) (lf 81000834017446539126980612)) (node (lf 3288703013) (lf 1080958476085575724) (lf 3288703013) (lf 3288703013)) (node (lf 778319) (lf 126450951569466) (lf 778319) (lf 778319)) (node (lf 2023603) (lf 138001058578458) (lf 2023603) (lf 2023603))) (node (node (lf 10182981059645083369476) (lf 1008918475777507404) (lf 999907981276201030) (lf 10182981059645083369476)) (node (lf 12282405043) (lf 8412535051706494795828) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215052822) (lf 954875278302806092) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3178761) (lf 1130512370872401982) (lf 3178761) (lf 3178761))) (node (node (lf 1269901) (lf 8412490000317058220056) (lf 1269901) (lf 1269901)) (node (lf 532539) (lf 8855464075059188760628) (lf 532539) (lf 532539)) (node (lf 69825364451415) (lf 1117015860944044118) (lf 69825364451415) (lf 69825364451415)) (node (lf 3162443) (lf 828755799051681800) (lf 3162443) (lf 3162443)))) (node (node (node (lf 872488965) (lf 774702707851493400) (lf 7305793440084505690132) (lf 872488965)) (node (lf 8412526040113556504708) (lf 9150566928849641881624) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 581701) (lf 1035933474257109050) (lf 581701) (lf 581701)) (node (lf 1630363545428901930) (lf 1103512759717183496) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1695889) (lf 98965375500340) (lf 882806693175001126) (lf 1695889)) (node (lf 3288719399) (lf 8412634126500250615852) (lf 3288719399) (lf 3288719399)) (node (lf 794703) (lf 918839884214009920) (lf 794703) (lf 794703)) (node (lf 8121147447) (lf 1130514568150859812) (lf 8121147447) (lf 8121147447))) (node (node (lf 47830433718291) (lf 136348502523990) (lf 7453376426261984362564) (lf 47830433718291)) (node (lf 1098979476296204436) (lf 98964502691892) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5973385241) (lf 8486529206778466173004) (lf 5973385241) (lf 5973385241)) (node (lf 3178773) (lf 1130534362850115672) (lf 3178773) (lf 3178773))) (node (node (lf 1564831) (lf 810731504266543128) (lf 1564831) (lf 1564831)) (node (lf 69823216672815) (lf 1008906378532044854) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510338137) (lf 9150593986731289870426) (lf 6510338137) (lf 6510338137)) (node (lf 3359063) (lf 7231979435594699227144) (lf 3359063) (lf 3359063)))) (node (node (node (lf 13221601413) (lf 1026904286984699928) (lf 7305676347593705472022) (lf 13221601413)) (node (lf 11879637129) (lf 1116976278525526040) (lf 11879637129) (lf 11879637129)) (node (lf 99740291179273090748661770) (lf 1008922871206674490) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833839) (lf 1130525561656688652) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 139273) (lf 1116992772475125814) (lf 891813892698193962) (lf 139273)) (node (lf 12819226791) (lf 1116987273641639980) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 105560230510656) (lf 14698586323) (lf 14698586323)) (node (lf 16712130745) (lf 1130522264866586662) (lf 16712130745) (lf 16712130745))) (node (node (lf 13745439023113) (lf 123154631475296) (lf 13745439023113) (lf 13745439023113)) (node (lf 9076653869361651925142) (lf 8412634130898297126964) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1794139) (lf 1035944469373567060) (lf 1794139) (lf 1794139)) (node (lf 3195173) (lf 6124985639985762959368) (lf 3195173) (lf 3195173))) (node (node (lf 1581201) (lf 981868287690752024) (lf 1581201) (lf 1581201)) (node (lf 106115691389105) (lf 9150449851752004452406) (lf 106115691389105) (lf 106115691389105)) (node (lf 1035953273856082082) (lf 9150666047623862812768) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3391845) (lf 5682263784414951669772) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1677860873) (lf 954857684640038923) (lf 7453376400973216923670) (lf 1677860873)) (node (lf 58827831894059) (lf 7084369473998944649260) (lf 58827831894059) (lf 58827831894059)) (node (lf 1495237412451287052) (lf 1035947767908483130) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177905) (lf 1130493676490096662) (lf 16175177905) (lf 16175177905))) (node (node (lf 10403094675) (lf 7114014731) (lf 7969876242132420296752) (lf 10403094675)) (node (lf 11879702701) (lf 1035922479409578028) (lf 11879702701) (lf 11879702701)) (node (lf 121510599237781) (lf 1026926275271098432) (lf 121510599237781) (lf 121510599237781)) (node (lf 3162371) (lf 1103490772168654896) (lf 3162371) (lf 3162371))) (node (node (lf 119307280490633) (lf 9060728938) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416622745) (lf 1080962874132316212) (lf 12416622745) (lf 12416622745)) (node (lf 14832853197) (lf 8855473099850629562452) (lf 14832853197) (lf 14832853197)) (node (lf 3244337) (lf 828747002958528520) (lf 3244337) (lf 3244337))) (node (node (lf 11476983971) (lf 9150449835259330035736) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 981884780365398070) (lf 14161633475) (lf 14161633475)) (node (lf 65428391780391) (lf 1117024657037197418) (lf 65428391780391) (lf 65428391780391)) (node (lf 3342703) (lf 828755799320117260) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1597573) (lf 3408255) (lf 828753600833699860) (lf 1597573)) (node (lf 99517413499043) (lf 954846692342661144) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026937276964839556) (lf 1080963973644107830) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16712081639) (lf 1103486371437723656) (lf 16712081639) (lf 16712081639))) (node (node (lf 11610988677) (lf 954862082686615563) (lf 972878685588357156) (lf 11610988677)) (node (lf 130304007577771) (lf 7822284272944942678060) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731147) (lf 131948912394298) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 1130514567479771162) (lf 1859795) (lf 1859795))) (node (node (lf 14295408787) (lf 112159515033676) (lf 999917876880851032) (lf 14295408787)) (node (lf 12282388627) (lf 819754096684089396) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882133) (lf 1008918473160179788) (lf 66526426882133) (lf 66526426882133)) (node (lf 3178765) (lf 1103490773510832196) (lf 3178765) (lf 3178765))) (node (node (lf 1810581) (lf 9150359763266782461976) (lf 1810581) (lf 1810581)) (node (lf 532525) (lf 9150620987438333214772) (lf 532525) (lf 532525)) (node (lf 69825364418591) (lf 125352782102614) (lf 69825364418591) (lf 69825364418591)) (node (lf 3375437) (lf 7231916385199915925512) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1409392645) (lf 810731505138958360) (lf 8191246162823429537812) (lf 1409392645)) (node (lf 10847144907794593103878) (lf 8855446045267516456984) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 581641) (lf 105561572507706) (lf 581641) (lf 581641)) (node (lf 16175177901) (lf 1130485979237498892) (lf 16175177901) (lf 16175177901))) (node (node (lf 1302663) (lf 98964502642699) (lf 999900283486847014) (lf 1302663)) (node (lf 4228243499) (lf 8265096202707324796972) (lf 4228243499) (lf 4228243499)) (node (lf 7584096333) (lf 954868679890862144) (lf 7584096333) (lf 7584096333)) (node (lf 7986798679) (lf 1103512761596231716) (lf 7986798679) (lf 7986798679))) (node (node (lf 84022336846697872777953286) (lf 1117012563684425818) (lf 8781623064364780814404) (lf 84022336846697872777953286)) (node (lf 11437512784544503578646) (lf 8043645206227906461748) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769369) (lf 1026932873683042380) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211543) (lf 6051162634893771505672) (lf 3211543) (lf 3211543))) (node (node (lf 14966579355) (lf 819738700836945944) (lf 14966579355) (lf 14966579355)) (node (lf 96114251522628260181950494) (lf 1080963973643714614) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 123709958095064) (lf 1035947769519194202) (lf 123709958095064) (lf 123709958095064)) (node (lf 3440987) (lf 7305793433487435923464) (lf 3440987) (lf 3440987)))) (node (node (node (lf 7231862348606289805445) (lf 1116976279532273688) (lf 7969786155846221561878) (lf 7231862348606289805445)) (node (lf 1368201) (lf 7527082324569524437036) (lf 1368201) (lf 1368201)) (node (lf 120410416455883) (lf 1080980466318344250) (lf 120410416455883) (lf 120410416455883)) (node (lf 131957436235982) (lf 1130494775867523092) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 11879456909) (lf 112159514787898) (lf 7453340383171314171946) (lf 11879456909)) (node (lf 1450033) (lf 981879283881033772) (lf 1450033) (lf 1450033)) (node (lf 14698569875) (lf 8265123235300205346880) (lf 14698569875) (lf 14698569875)) (node (lf 2056411) (lf 1130500274902138922) (lf 2056411) (lf 2056411))) (node (node (lf 1261056275853262868) (lf 1080989262411497483) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 106115288719541) (lf 954862082821095476) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558297154224275482) (lf 116556688965716) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211559) (lf 7305577260705321746440) (lf 3211559) (lf 3211559))) (node (node (lf 1008911880251703440) (lf 83569997725720) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 106115624272048) (lf 8412634131997808754742) (lf 106115624272048) (lf 106115624272048)) (node (lf 1603336999258325028) (lf 8855473108646722584676) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359079) (lf 828743704692031500) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1138699) (lf 1008900880973791243) (lf 855785094605422618) (lf 1138699)) (node (lf 90068884532267569981440010) (lf 8412535047308448284716) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871693) (lf 119855223881786) (lf 130305886871693) (lf 130305886871693)) (node (lf 811091) (lf 138001058545686) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 136347495383051) (lf 891817192172601406) (lf 12013723795)) (node (lf 12953460909) (lf 1080958476085968940) (lf 12953460909) (lf 12953460909)) (node (lf 9003002018649834406036) (lf 8855473088855513284672) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227907) (lf 1130534360165761072) (lf 3227907) (lf 3227907))) (node (node (lf 14564139161) (lf 1117024658312331376) (lf 14564139161) (lf 14564139161)) (node (lf 16711688377) (lf 8412697181293080428596) (lf 16711688377) (lf 16711688377)) (node (lf 1843421) (lf 1117009263874359380) (lf 1843421) (lf 1843421)) (node (lf 3359031) (lf 6272631650169745866760) (lf 3359031) (lf 3359031))) (node (node (lf 15235113123) (lf 8043699234030272217112) (lf 15235113123) (lf 15235113123)) (node (lf 6778560579) (lf 1080963973643943990) (lf 6778560579) (lf 6778560579)) (node (lf 13208400238163494748198) (lf 1103458883646619656) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359091) (lf 855785093665898508) (lf 3359091) (lf 3359091)))))))
set_option maxRecDepth 524288 in
private def p34784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bbc15a870b07960b5c0ce8edd1ce2477c01c875d0df21c5c03c8f1302ae0d1474652158e160f1a909c2631e25484617591930479483e40a875ca41b02a48fe9206a417205c3a652078dc20ab4158808d05a6481a904c2b1240f07c414451e9836e1b7c2d991e90b51481636f919508fa3cbc21b8f26a40712a42d952018e9a47fe40b872ca3fb06dc8fdc2cd23f30f6c1e540a981523c4a3fdc69d0d2201b403783590ff502a605491daa3c71be438b8078a3b706dc8e6c3d90795457e0de91ca815302a48ed4ae381ea052a054d1e11dde02a41668eff051a3b041488e5905ae3b7419c83451d1a065c0ce8ae295cb1d0c3f9876295c73a8c07781a700ce39c41318e3902ae00e406a8acf827e01e4389c73d102a1c5a1e4c8170e7102a638583c70e261b7c1e48ae5036e1c2c1e582d7078e02a48f08eef0d3a1a441d18e8d06b247341b7836d0d762b8c4c986f122b6455a1e4c3c90e170f6478943c9878e1c4c8f08eef159e478c1e582d7078e2c0c54d80a90e160f2434e86911d1a0d648e6836f06c20db42688b0914e6268435a91570622457c40391f3903a1ffa8f1c6df038a07040de8f391d1a3a8c2ac8f33232a3cbc2868ad8a3c302348f04acfa3c60f4456781b7015202148f983d1079e0ce41a68edd00ce07a415e823d0eba1be43b983db1dfe0bac066806d1dfe034406a8e591c7247de02591f582ce01f28f9c2b305ae0b3476e8eff00ce47428f1d1e3159f06dc36f8acf1e7247cc1e591ef819216ca8e6d1ef01ce03bc8e651f39d1a019405483d123e60acc16682d31dfe3bbc04291d0a3e706dc8fa4acf9d1a01940db80a90dbe473c2cb8acf010e1564751808b032647840738eef23de0f448f991f5879e0d9c78951f381520acc1668eff23ae03448f8c1971cb147be03283c707960ce415982d7028e3b748f6c74503d208f48f5c7070ec92b3e2c68597036e1b7c799808f23c23bbc5678a8b071a3a8c0c9802f08d647a606481db0795479e40f87e990321fa28f2c765015a1c1c39951e38e260f1a8ecc6df23b147861698284815302a475181a71d1a3c4c1a291db87b20f1a054c0a9014e06540cb8e711cb200fc04987210dfa1dd40d280ab014e476c1e583d107b60bac77f51df83d208f28edc1a50dbe02ec06491db23bb16cc79c51db8dbe06bc0d58e8d1d46476607e8192a3af0bac8eac0ad0ee6474e40a872aa3a31b7c06c82eb0ee61be439580ad0926125457d51cf8dbe128424e8afb9e5e465479947fb817e03041e74715816602d41e7470b8c521c2a387c4f902651c3638787fa8e171c2c5848b0107461c5471c861d15f6172435c86f110421c343f1843f0bf51c561378f128e171c2c28c83a315ce1c5435991d08e2b1c2c28c86cd100e1c541d18ae7239e474630e8afca39f1f7c58185c90bf6109c56c51c181b601f2573c6b123821bc2385c62915ce1c2c3138b048e172b9c38551cda3963a8a385c88b1e6e10f422184c11e5e3c9c575861d0e15472e36f91b78116064a573c3a315cd457625685b295cf2b6c79b852915b12b6e358915c8e170fa4371842f095a16fa1e4c3a315ea0f2457986b10de2206c38a88070e151c4e1a28f128e172bd4344c6b10d9d0f2638986891e7216ec8db83c88d131b7c56d868915e90f263898af5074629fc35e91cb15e60f24400870b103e1bc2389c6df15b62bd4573858d1e72071438980c90b5d1a262cb8ad087930f1c5488a7f06262bd435e86df15b62bc434886890c462bbc2e48685099e0dfc56085430db90f1e1e480c5078d472e53f8af507461af48ae51ad85b619a43c1c0c707951c4e0e291ad079d07ee389878283f307e40fd86a4a3871ecc36887118e2220428e0d1c3103546b61d18ae70b0e47045798af50d62471440d8715100e46b28e4c09d091d471e35986cca38b1ac4379477b90321dea8dec6ad2379470e38a88070da147068db851915a20e8c2c38af50d761bcc410870d0f721f8c57a91c10c462bba8e0c6bb084e46fc33f85fb0ca62bc28dfc6bf084e14428dec317066546ee0e283cb237303242d851b7a36a2a965528397152146d636386a706d61b728d9c6b10da146c63d784e6a35f1af4379477f903a1dfa8d6c53b0da146ae09e833ea3531a9c1bf86dc8f5f20343d747478e221d1a3c0c70d0f020cfa8d3c5110f561ede40e87b6a34b19c437551a3805a00bc2eb51a18d86149c8cfc13d0a250a061698280a33b0b44141519b901620343e751998a3a465e26684e4a32b023c25383f108d5464e3ae9191902a1dca8c7c0710859463603580e102e201f28c5c7f30e85462621786038c06182c35241f5817a030c01941f383e607d4352518780e2129c21651858db605fc2aa51838962032a8c0c57d091545fe24984c8a2fb03848bdc06b22f305f403e51778afa123a8bac6450dd545ce072830aa2e338b42ac8e348b5b01c41f4842e8b5316b406385a8a2df08d41118032a2db1adc29f86d0a2d71914346c69b0d1a45a62c286eaa2cf0b5414251658d9e17748b1c8090faf20643eb51618d361a34322857d0dd5457e2e28684a2bb1b3c378915b900e456640e881aa2af1ad429686d0a2ab1a5434683710a921b728a9c6b70da12b1e664839f158d454626c84db0065453e0fb82d1049945362c484d10ab9452e294853b19a1452625e84c11a65) (ReplayFast.packedGroup 6 0x379c2ee91f38d0a47cc3ea51f7871a31e257bc1c123b248b44b180a90e060aec91186df1d863a4c03385f91dce465477591f71dd23bb424f81ab0ab202b4395872d0e5e1be437e87010ee61d343b09263047a0ce41e383d105e6193c3258dc492c707048ec80a90e060aec91186df15ee4654775896323ea3b0c7768e931dd2129493b51f780da033406a80d11c2a47dc725527783823bac77685590356021c03391d924ee02b406680d524d6385293bc08700ce1cb439786fd0e021d343b0823f24c7003c0c451f5811a0b4c1429263240e01b402591f4a4eb021403381e923d2497e13d875f102e1daa4b1c0a924461c0c57b81c112c548d6025807c92c719b44b1496fa46a1d824b1ceeb23b20aec92f849f0c5e196c3f887010ec2258c76c806723d1258e36f896f0c42258c93a8dba92df1b7c4b78dc124eb47a42ac8e90a4bf021477586df232a476415d8e9f1daa3cc403391e9094a06ac92ac7610e021cbc929c0d901593bae256924695ef1c0c775828f1dd6488c92c86910d3218640e091d901521c0c15d86e115ee3a448f4875d0df21dcc33c80d924bd2bde3708eeb15ee4954042922324b21a4434c861901521c0c33c927524ee19b404482bb0dbe37ac6de8c991be6028c32c80d908ce03249295277810a1b7c9338ed501b219b40f492131b7a061464c52758c5e0e3464b4af7a4461a4434c861901521b8433c8af6a4ab0704381925500da033406a80d11c02059c03e801b02994956775922303824764381925501512bde57b8afd0c9a2bfa939c0ad012a49c639588150e3d3bae775922324c649be70a843f1dcd498e04682d3050a498c9034eeb80da3bac04682d3050a0a24903801d23eb036c8fa526d81a20a64177526b80da47d4934c6e324a3012c02681a29dd702a477384a303824764916922324b21a4434c861900da1c0c15d86e10dbe19e406c866d1b7a3264929843d086e02d47758ee502da4942933c49f09463ca2384c0ad0e121cd2932c72f0159498e04481c105a60a141e782a1068a09c2930c8050f21494e0e091d907960f3c1e8833905e61dcc37c872b0eba02b41219252a4ab496434886990c321b8433c9254a4bf19b492ecdeb193209d4177525980ce01a47695255810a0aec36f84990cda37ac6de8c9904ea0bbc3b986f90e561d7405691e924a70614748524f847e48a60f08288a3d307a411f4703a3d248a4066870300da47dc06b8e188e0748a405391e90152488c76282c500ce39f40db925f1dbe07a49278e19032e494c74a823d01de1d8c3818743027e055c0ce8e62a49f09bc7785229836e47a404492231d8a02a492e925f1dbe498406080c9249e48a492c524f83d2493c16280670dbe476474a9263047e17c42fc8ef9232a495477d80ad0c5e1cb437e8799248e3bf42ac845b07c210ba931d1d91d2a493c16280670ec21c0439780ad0356491c77e5261a4463b1405491e924be3b7c0f4808924ba493c16280670dbe1a7434c869107960f3c1b383390ff603741ac823d019647643b08e950e021cbc05681ab1dfa12b425486191df23bec2fc862f192e06146dd525f81121a7434882d3050a0a841e583cf05120d9c00e802301ba0d648fa8270a4bb020c0428e951dbe472c169925b805a0a2292cd24f058a019c056872f0e021d849298067047a477c0f08edf05a60a22929c33924a548a60cb9228a4af076c2d752558dbe476474a81ab0b663bf28f4d1e924a70f1c1ec8ef0a4a3014403e51e9a44647a4054524f8dbe127c251924d9df6465477c518d809a46328f4cec5240e478476f81e9058a019c19c823d0ec21c043978e4d0102034c24c80ad034a47a48ec8e950356493477e51d981164762926c0670102126416287610e021cbc06980ad034a1d7c37e8799248e12a42568efb1df218bc23883e508ad491e36f85b2a3d339f40d791e91df9488e05482d72446481c923924f034a0f2c1e7836704963bc472782910dc219e43368aff95f2493457f524f8152491c911920723c20b5c0db91db07960f3c1a68ef11c9e0f4424c924aa49b194c583524b810a0a440688008a49346547965247a446481c8f0921ea48b039c077915f1d25490e74e91951d3d000e03c8003027d1de606c84990ef10bc617880aca483024c175923f8e4248f640b8774a46748cc056523b900a1d0291ccd0b1a06194c67f52378e8248d6402872ea4671cc48c5813ea447094c9114779815a19b4178c73305e21c1e3838778a46348c475081af1ce548c60d381ab1d15002615d86df05d6475c3b9800900ca01a437c8e7b1d0a1da48ca827b0c5e3a1a916c083010a3a4a911c2d70112486403780a9036e0f2c1e783d106860d3406e80cb032e488c7708e7f1de23a5c16081a7245948be3298a6aa45b020c2488065245703648eb5225a44a489c14692299d2a069c73e52279d26069c73d52259cee069c74752239de23ab41468ee08e7b205439e51d380f202b48e98716a44314340a3521f84ba3b8290ec7f30e9d486e0db83cea43307dc14452178be210a290ac33907a24842152d19305d502a605491fd1dfd02a615280a90dc20b7c15582d323b63c4a909c2b700ce02b48eb872f07a21c041e38761067208f2152c1b7054948368ef83d106720f1a385c1a7027d0a9690a8339241a02a41528eff242638e406a80630542)) (q (ReplayFast.packedGroup 6 0x3b624c0c139244617d476a80a90e060bb41ec86fd8dbe465476984a31cf2019406c82bb0d3a1a441ac83c7036e258c1e880c905a6475476180850df302b439586f90cda1dcc179413985da02a438192230dbe1a7434881390ff60d6438a89630176032416986fd232a11ac00f802f07d6457c4c08e851d0610ec21c8e0922f23a224c0d22d0dbe465403382bb1dc23c2474b81e9094617e40d39255047d1bf609c85f51e1504e6132813885d3023c36f82d3051200c423580c7239904e617485f505da02a438186df04de1bf48ca8e871d6e38b40f1803b15be035403382bb0dc219e424c866d05de1dcc3bb86f90e021cac3ae871b047e08f403c8653027226040564adf85160a348f08ee88dfb09bc37e8eb5087e383a37ec5f50dfa38b43f8c43f1e511bf6054870305da195491186910d32186417486e10dfa17e432586790dc2476c16982ab1dce0a3457f46fd8e06036404781e324461a4434c861900ce02a415d86e30dc21b7c11f875d0df21c5c37e8e29007601e40ab8e6b23b603242358467033a0fac24746fd8eba1be43b9843f01521c0c15d86e10cf219b4177925d0516478470a46559c1210fc74242e98bea0bb405487030576488c36f869d0d222bdc1e3835905d2195473c8e87232a09947428e770bf20a3493a4655a4461c0c17685f515ee0ba404286910d3a0f1c1ac833901521b7c03287f1011e1bf48ed80c908d600bc32a915f1d211bf691186910dbe02a438185f515ee0f1c19c869d05da0d6417480650fe246541398085057607a48ef875f0dfa1dac13d828d052209bc1328e451d6a383c0cb84a301aa489493c47f1810a0aec76a81e923be1d7c37e876b04f60a341328eb685d348d456f8065078e0ce405482bb0dbe1a64348808f232a18646e180c905a611ac7618ee7005e128c2fc915f19fa259412192270ec21c0439787f1015a0ba432d4dc38dbe465404783cb018e071423580310512370c76152358dbe3a1c73d808f05a60a241e58031018e11aa6f5c0c7079d370e7738eed0bf214346d04adf95be3ba257bc5f507b23c2c91183d901521c0c76486910d321b7c8ca86190dc219e478485f90cda37aa2facdc307b2495c57b923503d202a43178dc300ce127c043870305760f1c19c836f23be1d7c3b086fd0e021dac3f8827b051a0b8c1738d051a0e340c32d86b10c4e17d48b28cf6a4af02a491a862f24ae370c57b849f010e1c0c15d9279034e4834146829104ca3a3c0cb8e44a47333f491c864f1a0d48360f4806704f61da43b586f90dfa1dcc3af920d05d549e60f4828f242548d6054870305da021c24f8af71b86495c93c923524fa47849228067057606dc8ed80c92502065c725829924fd4a0604386df244e3a4c056872d0dfa1d340c485590b663bb291ad1e1019a03540688e151c9601ac0bd9234a4fb4784940927d244d4a0690981e324ff0994754527da3c206f48e580f71cc2019c15d83d9032e0f1c7258339007e024c38f87210df21bf43ae877504860bbc325864f160549e66e186e124f249ee13282aaa4f30bb49118adea4af370c57b80a905da1c0c911925715be39ea92bc08705761b84139862f03d209bc1328e091cee0aac06a828d24ea09ec581864f24971dac91e82ee9b870bb473f922305da258c06481b70d221a741ac83c71b8606bc36f92571e21370e91182ed12c60b4c348869d06b20f1c1e880a9093e1c0c770924b1c9e065c74b80a924460bb44b182d31dc218bc57b849f010e1c0c15d86e10cf203643368dc2a4ef0a347224af7a4462bdc76451f5807201e28eac6df035e495c76c4af78152488c38182ed15be3b0c31786e107b209941558ea7051a2a541cb8aa895bf0b4c4b1c69d0d2206dc8ed8359079d0bb691191f505d90e4e76a85f91e510bb64b181c123b202a438182bb24461b8436f922d15ee0e4c56f82ed1daa465492c8ed30946036432a864b0ca619e48ea5263902e1c828eac6df1b8e329c13a81851bf3475417746558e060364054866d0152488c36f91951da6128c92c870305761b8432a82ef0ee61be493192768cab0a3475382651d910bb60549223038247644b1839315be2bdc91680a903d2019c38182bb1bf2195413d87690ed61be437e87730ebe477c19c83c707a219b417646558152195432586530e061b8436f86791b8e329c06c8185242537e6054870305761b8433c80d9093219b46e1865304ea329a6e1c1e900ce1b7c6e08c9f1b86061437c80ad0ee61cbc179870107a21d841e38db98672477a56fc6df1d223a7c2fc91951d390e4e57b81c123b2258c381922301521b8436f862f07263a442fc8e9d1dd63a8433686791b8237e42cb8da6872702a457b81c112c61c0c91183a307264764916862f24f23b647758ed30be64964317849f05761b8456f828f071a498c54a8ca30df20aac112864f0ee62cc41ce82ec95bf1b8436f8db904060a341558adea4f31b8436f85591b8a193c93bc6791b81498e395876904f609f40f281851d4e02b413380d51c250e4e0548af70382476491689630e060a3c1c94dc38e561da4056818504fd36e636f8dc50c9e370431586271b8636e42ee91c50bef45643ea43938bea17dc0f480670c5e0aec37086df04f61da43b586f90dfa1dcc3af91df06720f1c1e882ed0c9e2c0c6e28ca3055608a42ad83930406) (ReplayFast.packedGroup 6 0x98c0f48e0b04f603543b4919105d5033617186551d3209f444383df06e6033474a82e105a20b547488ea300ce25dc3bc8399174d1de615c83b1076a23443bc427d819a0b8c74a86551d320ae4170869d0d220ce41248e9106aa019c1b3827d05aa3a8c74a82b912ee0f4c68383b5121e1de24bbcea31d2a1b8433c88f58cda327a1d3ca9516060ea4554427d80ce3a4c91681e924be477a066c6551d320b8c17088f51d22033413e83df06ce0e9a47ace99089a486448888f5152a2c0c1d48aa906ce0f7a47ac6e111e9244674c86e10eda23d6155824f1d2d221e4798c388edb3aac54a427d85c20b8c2268655047203341e883df06ce0df413e444d8dc2023404482ad110d0e9e36f81b5037207447398ea1067a308c604858d181d09f61718e950caa3a6415c82e104fa48343ae88150ee60364175427d874e0b8c32a8e9905c21b841d8833d160625dc13e43a785c6195474c82e10dc22a5447a8bbd067a09f6739814b005a0a2493d40cd9d22019c1718e950caa3a6415c82e10dbe1b840668ca318f22a5447c88f718720eb45de920d1d2e1d943b0836106da1f1c4028b3113be1c143b6827d1d260a2401881e103e20ac40ce80a31cb611a4626810d02123a7c2268014819b19548af8e9105c63a5474c82e1074e033406a926b1c150e9e479833900ce0ae448883a9074e25ec90687650eba1f1c40a87330ee60bbc335922712f202b2913c4910cca1264751520d80ce4832488c06712220bac3bb88050ec248368ef823d24523a4a8afce911d321a743488e7306ba0cf44798bbc8cab495c32a87fb836e0f2a32ac2e305c2457c74a86551d220adc03391ad240e022409c925707a2489c3fd80dd036e0f3c065833909563a7c04380d9241a0bac7498777051220140f08761047919568d692070112495c90c8654a39b093c155515fa4ae1a74348808b23b249f40de915f239a00b41ac82890caa3bc238dc3d71d2d0b8e17091fd05c61a74348871b1d324a0417f88f304d649fa940c71b1d320b8c34e869116060ea41d88aa915020d9c93fc25906a93aae58183b1150123ce47983a50762341a479cc2307522f4a38dc26b23b20b8c34e869106ae1c6c17f8b0311e62a0238dc69d0d220d5c171871b17a6341c479c3b11e011c6e34e869106ae0b8c78083a9074a308a171c69d0d22328c54a82ff187247f418391d904d60d5c94542e185c647f417042e385c20e6c171830784d63a5a17dc3ad17790b8e651869d0d2247641358357177a0b8c9448c3885c723d447c86df18f2328c37186e105f60c2418381b3193e065c06581db190a163478884a9091612fc62642e18736328c34e8691250a49fc8ec928d05c23bcc38d82e318711c6e14592771dbe476473e8ef3251a0d9c5de8eab067a093c76242e1a51a0b8461c837307422cc2170d28d23b2328c34e869105c20b8e1d68bbd04ba0d72170c2e305c20a2c93b91d911ee23cc7408ee325020a341488ecb1d5e39440f48263033209fc7108e670eda49740ab88050e3601e2946d1d919461a7434883df06ae30e4945cbbd25130eb4780527f9d2e3a541cd92851d32328c36f9289018a032493f8e8f051a3a4c16a8ea30dda3a842d7928b193e0b940ed8c38a5171b8433c527f87364a1474a928911f20a2c12782631c16035493f8e9101923a6474a82b911ee23cc6518e9305ba07a413f876d0ed6201440b87610eea477c8f483ad0be20bcc335865ea5130e6c47c828b050a3a4c14682651d1d4a1e3358660a50b495c94291db1d2d4a1692b828b23c206f490d91cd1de14a0e35d858f0de54a0612782551d5e0a347795277811649da93fc1f1050d49f692b9279837a0f3a93bc287050a00b406291caa4df07841434eab84e60f740cb87031c9a0a5475551d98376476292ec037007239440cc8e66a4af0b6c922c2cd0271486e0de91d90d3a1a4416f813905b647341e78359032e094c381481b903a206c8e247398e72205c38c51f59d2618bc74f5171a2e2382a8d6c2df02720b6c90d91e123ea195416f813905b61a74348833906b207041e583d1235a12bc910c6070cd146b68ff80d9235947fe15a82b71d8546b692c82eb0eee20143b091ad23fe477c76451ffa4b23b0c11e81e304ce3aa28d6c2eb0eee20143b09259235a477c93751ad9da610fc709465585be04e416d91ad07a206dc1e7833904960d3433086690cd612bc258825304be036432a82f50eee201437f874124420ad48ff522180ca3bb47739245035e48828ffc06505b619a425884af095602148ff9231035e457c7968e351d7a3cc407381e500760f9400a51ad878e092c8d642ed89421274176525583820d141e7523581ee457a8fad1f5244f0b6c8e69225818e484e33486210cc947fe33086690cd6124417851f585be04e28eac27b015a47fc3b547038e0649dc72551798dbe3ba48ca8ee69d130234169828505120a2c0f092129b8725bc8ef4aff900a1d8257bce7b1cc2385456fc157027d260606a80d11c011c0e14c82911d511c06402871a8dfb1b7c71691951c5117d603391f485db3b548ca8ed285d301940569237028d04e691180a90dbe1c0c15d82ed0bea04e476a8e7901b2023c8ca80651da6128c37e82e91d8602144c083c7067206dc8ed80c908d600bc8af8e91034e03bc056872f0e021d040a3850d0b66))) (q (q (ReplayFast.packedGroup 6 0x3a1c2ac81cf8c5e47da0e6c0c701721b7c8ca846b1d0a0fac21d8e82838f031405c81e103d20a2473d41478d3a1a4409a81cd038e0bec1d1833d06ba0e9c32c81b9067a166c077833d0586031c06280b900c6073c1c88147048608f42f881e10cd20a2477786ed03922f620a3c1a50dbe1d943b087c7100a1d143c38147077a163c2cb8bcb03a230122cdcf111dfa0f742cd8bac8cb307340e382fb067a04d434e869107460d741d382c300c603543ae88d903723ce404182c319ce3bb41c88bc30cb22ef2673c1a5018e031405c86df05120a14018828b08d6475c24f8f3091b3018c161833d01aa1d741d380830366069406280b9039e236437684a5252923668e8928505160a123aec0c7018a19a433285f10cd6162e46c8242874f0b0c0d981a5018e031405c858b241a1d743b08815100a1dcc3c383bd0dda3a8c332866b256a3a5406a82f2839f1b7c0e78bb485f706cc6738e99039a0e9c09a80c503720bec0e38063252e072491c8f1d256a4a3406a92b2a56b031c062927aa4733c040d98e9901060e9c09a81a5094a48e4135928ca4730b1403180d5015a1cac3978815100a1dcc3b082f3047e19ac32585f124714ace15b80c7018a19a433285f10cd608fc46cd19305e5071e09a81b3018a071c0dc88d912c63a6246cc0c5026a071c17d81cd018e02e4673929725660adc15e82c511b24a32959c3a701de018c95a823f0eca1f1c3c992b71e32156495952b7818e02e436f919508d63c5c1f0850d094210a295ac0c7018a02fc2f886691e3a17e42198f16a567020c0d2875103114ac640c880190021a1294bc3a701de020c0d280630dbe4a5c11e87650f8e1ccc3a281470a1a3c5c8ca8f19093a4abe06b80aca52f031c06280b9056e0af41628ef311b33b8c78e88d90509339e09a80c512c52366180866485f7258c78d41c7839a04d40d981a5018a02e4031869d0d221b841d182c3067a0d7417d81c70b16020c0dc88d11dfa035456781571cde19645e183911dda0a24142819d03e20ac232cc1a5018e031446c82430eca1f1c39980ad0cb2484c79c48d9818e03142f886530cd23ce2468c26b1e21166e04182c3018a02e403183911dda0a24142927f03c20a2c72b823d019e00dc04988d10ec916560f48391051609e22c5c1b91d41071e19e92970586071c2c583a90b2e2eca2c5c1b3034a031405c806311b2300c2ca80d7015a1cbc40287612419071e94b81a5010603bc0e783a9038e072c4e68c130b12162c03b82e8839f03bc04181a51786166c2c6859705d22edc0e780771371073609a81b3018e031405c86df0d3a1a44748896303720d747658ed9039a0bc42ac8ed5232a11ac76980310a1a0a24761839117660eb463842f18dbe4a5c1d283ad18fd07360dc8ed905da031409a89631d961a74348835d03663a4404181a5018e02e403186df039a3b74332866b255e3b0c144828500620a2c2358ed50ab22f2c1818ec501aa0ae41784bcb8dbe2f2c67383b118614abe0dc8ed9018a04d44b18ecb03663a4436f8391039230fc6188597185d07360dc8ed9018a04d44b18ecb0d3a1a441ae81b31d221bb49578ec307222f0c61f81cd13ca04f463852af83723b64062813512c63b2c37682c705da06cc7488083034a031c05c80630dbe0a241428031051611ac76a855919ce3b241ee8ec501aa475a956c06325590e9e06280b903c207a41d3442d87d210b2956c03b00f14aae77791cd1d814aa603191d2a54f0afc15a8ef2a3c7018c8f152a58c2a19a2951c037007239240cc8e5e85db1b7c17652a1858e3bba754d2191dc2093c7545217818e031405f80b90dbe3c648ca846b1e2e00c41f0850d242e093294fcec1049e3c4a94ec0c7018a4a6e3048668959f018c00187c70eca08f40078005159d000e031871d0e8a000a94cc4a5239d25be4b78242a52f1b7c60583a917694a5605683bd0e624a4e3f98788a3c7478c3955291a4fe38fa947c6df093a128474391951d094a36779833d1cf94a2e1669278a5131f1c3b85285a50a3a8a8e6c1f123994a161c88eeea50307c415647958f161e5293fc089053a0a1293ec2cf24f719d4332525fa4e202b2914c72d015948061c880ad2402061a913cedf07223bca90cc08d05a14736046829b050d46460ab8e64a2bf1c04391455f89a216242af4eab837a396e16683ca9813021413c4b31873a25ee1cb8b3092f31b8415882af05920a224bbc39912230e7461c478590321e12479c7f30edd23463e38726910f47f474a47098e121ea2168c1f705a20a22405c7c70e091c4638887b28f7b466c2dc47ad90321ef23bcc80d10151db639980ac8cab3a648ec8e8085c739fc170d1d91d2d09f640c87ac819b0b84171865504fa03323b4cf01089b09bc710427d889a09f477986df0366064c0cb802d01ee3944733808101a200fc04987210e3e205c40a87750ed21db414482b305aa0bbc3368f1c8edb39440408ef31dc60ad413d81e903ca3b2c757824f1e010e9e1448ee284fb4764370827d074e1db444383df032e099415843a7889a1a7434886e106ba0d5c1249219049e0d9c15583a684fb113434e86910dc20f441d382fb06ba0d5c12492192399033632a8e9904fa033417dc3d111e60bec65140cd85c2195474c827d0eda0b8c74a82b90dc2221c1ef80cd1d2648b448882ab1d22) (ReplayFast.packedGroup 6 0x20c04c40a981523c723c4c43f239d0efe1dd808f0dbe0efc064846b07d61e2490c91cf08763b923c4c3bb011e1b7c1df80c908d600c43c482870dbe0eec047846b07d6119c37186e1240b028c24749059e5e10ec79347898fe21e2477743bf8fe2035c1df92191dde1bb4370838b04b219e494f8ede877f1fc41d183bd0dbe0eec8ca808f253206ac0418063015a1cac40a871f077e1e241428289006224142344f25806e025a482c46d0516026603180ad0e56205438f8099014610fc72947898dda1fc434886df0776465434c8619239e3b0c2fc838b19390efe04780830dbe3bbc1428289051600c40f884691d8211b4902803b012e39621ddc7f10ab24a640d580830012018c06b83bb056602b439887f30f12241477483bf24ae3c621dfc0c10ab23ccc37083910dda0efc16592ae877f15641df8f32920b3ccc37082d305923c6433c8efb0dda19b41c58ca68777156406b87f11e664a640d580830012018c79292551dd20b04056872d0e5e1cc440b88050fe61dac3b08789077601bc4828f19256747f491149059e661b841c886ed120a032c07292af8cf23bec94fc66d194d0eee16080091daa0eec78c83cf06724a7a1ddced503d20b040d5808307221bb413c839f07754956031808d05a20a2476a80230062078416281d10be210bc1c94f258ab2035c3f88f33253206ac041800900c6030c25984211e4a3ba416080ad0e5e1cc440287f30ec21e2492a91e5079e0ce494f8ed506863c2a94fc06323bd49562ac8f330dc20e4437683bf24aa096433c5255994e19b412c8efa877f0e440d582c10dda0efc19c85591daa0cf49068f0b02d20542792c0c3017a1fc42ac8f33253206ac041800900c60b441448ed5005a07840f882c51d6e02b401d872b0e5e205440287170ec201e411e81550672052c1e7920d067a3c623f8c6df0fe249540479195095611ac79683eb08763c9292ac7f11e62020c03180d709264a7c06482b3059e0b6416d82d51dfa3b6478d8eed03d206a492a52a18cbe19ac1478df8a53f4a7c909519385e6464c8ef529f8fe212bc94bc43f1e594a561eb8f10a51f03540678e4ca4870a3c13c47f18fe20b6416782b3019202ec2ac81ab01061b7c921928f232a11ac1f5843f088a3c82947c0631df63b5406b849703d2495605681d10e5617c440a865f0ee619ac14782eea4871fc416a855925291fc690987f1248615640d580830012124425784ab1e523c6492a83cf241a035c19c80ef0a1a0ba415a91fd1df5490e2ac81ab0106490c332929700123c6477483cb01ae125c04682d1050a3b541818e891df5490e0418009017a12442558f191dd20f2c06b82d1050a3b5474482ff1df51fc692182bf251e15640d5808300c6035c24b80ad0e5e20143b087f10cd217c421f8f29254a47a476a47f18ab212bc3f8529d82aa0532921c5590356020c9219297a4924a5621f9178a4873ba404682d1051210fc0f09242a52310fc8f2528f8956484a946c28d2359495678c82db24a9499e06e80caa4ab49547855249811a0b5414480310dbe12ac235524380c63ca476a84af01ae125c1618669247317c40e8400981ae002290bce8d1e3a03bc1c8818c8e6b1cd4056520d9d16156474351f7900a1bfa754c6591d512bee36f8afaa3cb1b7c78b8f1b232a156478c51cfa2f215647764ea99dc60b0478e414788760fac78a4009828e09640044e83819a47d475147918c5e116a32cc2bf2541128e317845384fe003c0c3438d857e0e440088013031a114c13f40098012051c12e8ef08013051c94e81b3028e486491681a500c6488c46c800903723a6478e8ee31e3606d42518e81015a03bc3968791102e15643a6838d0319002632c81472432488c46c91cf0012128e24f84a2801306e40a392232432236432c91cf036648b40d28063015a1cac40a877300121bb47768f11049e3a0c75e40098366051c90c922d244623640d28063015a1cc43f98789036a19641dd80091cf60e4473940098366051c90c922d244623640d28063015a1cc43f987890cb20eec39588150ee61c5c0da91cf00123b84754824f00760bac03c870302ae067473040098366051c90c922d034a0e4406682750011473e0d98147243248b40d280631dde06e479c91cf015a1cac40a8773253e3a0e14682ea8cb3018c0d981472446486446c83d30cb1128e36f84a5094606e41d34659a43248b40d281b91d323c6c0da86591d0202b4077872d102e1d343c8855903111e460d28659015a1cbc40287910dbe3c6490b919506723c5c28682e899cf499c797849b1e65301639580ac91b34a9c15c8ee2828f06d40a347878dbe127425092428ebb181c77c46598dbe12742508f19232a3c5a2cdc30105090ef61de82c5058e3b2a1decedd05863c721d3d2491e610bee1c58c7e839b17e48f441c78c5e31e20a3c1b9028e06cc0d280c50172018c7398e791d16020c0e3928f039a39ec144803105f63a3416283a703a2035406792911cf90e9e06380bf0be217e42178e8485f7051c0d98e7303723a2c05c80c7018a073473d8e79050a4a3c0e38083034a018c33486650be2035c0e882b7060239f20e8d1e5047d07360a381b91d164a3c73c81c7036639cc04181a5018e031403182bd039a3a3433485f1047e1d943e38733255d07360a381b91d1606cc73986df039a)) (q (ReplayFast.packedGroup 6 0x1e640098f2092871b7c24b8493074d1d76008843f0132002436f927d077a250c038875d1db23b743768c7f128a0e447618f3785921e4607280ca8ebb1b7c8ca80830352018c056872d102e1e6404c8449247249141c88c7f0f2206a404180990e5a205c3a68391031a039c0388009242e1d7479b52458e621fcc3e2872d102e1e640d4809901064a5c922523980e2020c0d4806300270f840099239085d1e463c8929a92871b7c34c86911e5a3cbc30c86ed1b7e31fc6e289430c960e446e38ee70592166e0468285060a032a008c43f0132020c03186df0922166c78d8f17035646542578f19077a02a4056872d102e1d343cc80111e431e4422a8ee308e20bf4728459b892210fc04c808300c61b7c0d48f21077a02b43968731102e1fcc3cc87c50b3646549489295252e0e443c88c7f25371bb479852978dc61b7c37092970dda168c25d84551a5a45e417e848aa52f3cc4776845505fa11c472b5295887e018c04c8f210922020c0d483bd015a166c94a872f100a1d8406183e1002610c42f8823ea52b1b7c76c8edd05f71bb417d52918e5a205c3a681a90132020c922927f8722062a2cdc0c9017a026436f86990d223cb479786190dda31fc6e28dbf0722192c773859b1b8d3c860d48491019202f404184ab095e3ca476982c3015a1cac3968815102e1c7c3a6876b0f32165422a8007071a394e77382fd050a394c14580968b2b0b0c05b80bd010611b423784711e42394c17e80571dce1654052527b9ca20bf47714011802206223aec16b0299162e05692370281051e004806305b60f2c1e786650cd20f4419c866b0be2181c3ae858b1da5026604c86df0012051c2d95255869a0f3a927c6df0f13023c2354147828e026425684b1087e3c5c09c80090192051c04c84ad0f11051e06b8146a3df0cf43178bbc9daf01bc16580ca828f1b7c04c80092406051a06fc08f0dbe11ac1f5802508ce1b8416580cb01be45da0a3c09900121b7c0a384910b65128e16c92a4828f051c15f81a90132020c00480630dbe02b439688170e9a1dac21f924f094645747944ecf859649ea75ac0632471114e0d4808308a53a9e25684b11e5d128e1c882bf0352020c2514e458962339e16c929a8e1f12c493e41478132051c36f80092405051e04c80090fe2339c04c80090dbe051c90c9254839b00249234147a49e0b1c0d4809924fe051c0e680990352020c1638063015a002436f91ef011a002436f828505120a2c0f081f122ba1cac40a87730eaa0b1c77c8eb500760efe107839d05d5073604682c7010606a403180ad0e5e20143b0872b102a1c5c0048421077e3b541c9823f048607840028339067a0a2403c8e87018207321dfc08300c602b400486df07ca0efc8f7808d0e5a205c37d872b102a1d5438b808300c60a14144828b003a00b40f081f11d4e00ec00a8079041e03ac0aa8323088210ec72f8ed70e1e3b3a1dfc08d00c6002436f85f90b66032414481e103a1051e046808300c602b404c80090592473417e828505120a2c0f081471dd61cac40a871f01063ad4729803b0125051e0418063015a1cac40a871f028e00ec1df80931c910efe03183be828f1cac40a871f0106051c722527f80121b7c92ac43f22ba3b9a927c0990fe2493a673ceeb19cd493e00486df087e457479752458e5e20143b0872b102a1c5c777808d05a23b741d183bd0012018c95582c903c64ab4144823d02aa008c0168339067a052c7465221892a124c7944f1d85720b0c7624f1585aa488272cc0631da63b9c04682d5249d1fc636f80090fe1234636f87f1896216ca229c0ef067a0ba21dfc5f903a107360aa8150813302640e686df232a4a5a0e6c099039a03544688efc877717e464b42fd859249fa0e6c0991e62073478d87f1013204e400482cd252a0f2a0e6c7f101323ce424f808300c606a416380ad0e5a205c3a6876b039a4864776862f0722114a0e6c7f101323ce424f80830352018c16380ad0e5a205c3b58ed9039a3bb4317839103d209fa0e6c0990fe23ce424f80830352018c16380ad039a3bf433682c7015a1cac40a877307a60bca0e6c08d0e56205438f809901060b2493f82851cae0a2c0a3c0370125026604c87f10776051c0e682fd24464a4217ec7f101320eec0a381cd0dbe465421f8f1c839b0e4412c81cd0dda1b7c8ca86e10cf2329c336843f1df1073612e8f12828f1fc41dd8099039a051c04786df019211ac1f592451e2a47920a3c6df232a09cc1d1839105ba1a4434c8619028e1bb464e8ca30c960bf465341cd81ae02643f883bf0dbe0eec8ca8e5924aa4a6404181ab01520b0403180ad0e5e20143b081cd02723b2a92ac1391e2d39661df8e5907753c768fe8f169cb31b7c8ca80090f1310fc78b83cb07ae3c221dfc7f1077602640d5808307220efc3768ca30d221b7c8ca86990c3232743258ca70dc21e2433c490587d6037c24747898dbe465421f826b1e110efe06b8edd03d20afc36f9195011e4a6403180ad0e5a205c3b58279028e3bfc482829107d6396423e8468828f09ac78940998fe20efc04c921925663b8a04cc3bf0776023c36f878901320324169846b028e479278ac43b1e2902663c487f1077e02a41dd800901ae02641de82bb058a0f2c76283d71d91026636f808f051200c4234846d050a0a2c8ca92990356) (q (ReplayFast.packedGroup 6 0x1cce167800f00121b7c3998e990116064c0108791095e394a3fac08b032600843c8473381ae49f400784b1074e12bc24880bd0e660afc0428063015a1cac40a8717087e003c00480630dbe3a748ec81931d0a03dc73587f180721f860ab8078885b003c00486df1d323b8c045842c8e6749f416780bd095e10fc32ec00f00121b7c74e842d1dcd18c600780090dbe3a7c774842da4b6064a1d3c1ad03623a2c8ec8ea0801f035c007438d9d9602a436f86990d22186478b85f91b750bee031919285a30bc45e541cf8dbe0e9a0e6c49124923c5491041c780c648420a3c08d015a1cac40a877312de074419c81e105e20a1c14582ea81e70a1c1458df8801f003c24a84990926250c3f88afa81330e4419e8bb480231b7c926400f8022003c09c80110dc2003c33c843f0132002436f80f3038e051c90c82d1039a062c76741cd801e051c90c8ea90106018c04c843f00221b8433c80f305a206a4056872d102e1e643b5874d03061b7c0e64147838e002436f9217001e0ef407980110dc219e421f80990106018c0a380a91d960b443368dbd011a17c46fc81d1051649ba0a3c00f077a020c03180ad0e5620543b980f300221b8433c80990dbe051c3368dc718f60ea41794147801e026421f80110dc219e4079814700e2071c222842d1e4d071e07980110dc2003c33c843f0132073c90c8ea905a206a40e342d18dbe02a478b8ee30cda465494841c78106018c056872d102e1e643b5874d24320044370800f0cf210fc04c81830dbe0b4425681c705f60732168c6df1e5e3b9c336839118f5073e07980110dc2003c33c843f0132051c2568f210dbe026421f800f00221b8433c80f3028e46541de80c9017a020c03181cf01523c643368dc11bf218bc14582851dc5073e04c843f001e00443708679028e12b406480bd039e0a2414281e105160b4476e818b1db10b460418063015a1cbc40287610132475c11e833905e1073e0418063015a1cb440b87990ed61d3400886e1001e19e421f809903061b7c0e3818b039b2bec7779285071a31ec25e845483171b7c33686ed1b8d051e34c86911e5e18646de40f380221b840078679087e026436f8ef31df23bfc9438147039a3bf437680f30352020c03182c7015a1ccc3e387f50e621fcc3e280990dda168c260865c828f004404682d11d8a0b1c0d480990106018c36f80c9095a0a2477e81e10dda0744079cdc50c96371a007c43f0012003c16d83cf01e6339c1a18db281e7004407880f3028e47fc15b8f151da503ce00482db079e0ce40418063096212bc7698f2d056e06ac74480ad1b863b9a078cef9095e3c542518147039e3b7a007c43f0022026404180630c6203c490c8ce711b212c42578f211e2e3b9c05683910e5a205c3a6876b031a003c92140f1887e18c400486df1002485c21f86311002026404180630dbe03c478b8ecb232a3c5415b8f191dc602b40f4872d1d6a205c334865f0e9a1e6405d80b50cd637e41458291051a39447578055014a11b422c8275031503c621f86310c92026404180630dbe0ae4056872d102e1d3472c839118f231fc0c6800f01e603c47728c770b921ae42fd92b10fc13b963038eb51da539660418063087e18c415c80ad0e5e20143b088011cb23b9c0388607088a10bc1f48ee49cb30b5478a86690be23962400c0990106018c05e80c9096212bc7908ed31e2e0b0c056872b0e5e205440287730ec220042f886610cd637e4179828b05e20a1419c91df1dcd2006769806323d23962318c6490022026404180630dbe3bcc77c81a9232a12bc78a8efb09463b7c9138ec51e3a07a463c8c7f1d6a02b43188c770e5a1ae440b85fb0e9a1f840c6881901e603c44004dbd8cda36f26dfc6ed0bf236fa948cf190c5e3702943c6df244e3bfc63c8c7f0c9a31ea6dec6df1b8e37043298dbca423032405e8289050a07841459210839f0af476240df8be24a1a008c0090022073c24886df092a1264249894315f616bc25180df1e51491636f83910dda31fa90bc5b31e41073e8fe92170022002421f81cf19ce491478d8eeb1e2d491690c809900121b7c767c5b3038f1b7c7968eed1e7246541c881c71e61073e008843f2432026436f8ecf248a073a767d2171d9e0042922d21700220b2c90c806f0132060c00486df01ca032c47489450dda4a1248ac4711229485e8fe92169b6712bc7844d8b9b8a36cc2c78d8aa4731b7c63f8c730b1e319290bc43f242e06a479084ad1e2d485e21f80112432485c04c86df2472073e7718f17015246540e78f18a473004490c92171d52020c03180ad087e026436f929105f648e41c88c7918fe18bc3298c770c1a3cb42548f28a4733bb42568ee685f71b7c17d52178022486404c808300c612c42578f21087e3c5c7738391057e02b439688170e9a062a790c1a903563c6a008d1fd002125be4b780ac80270af48ef40118026004400486df0b6612b4729c43f1e2d1d7640b87988027004c24884950932124c93e8afa8027004400486df002616ca2cac08f08cd004e00884ad09620ef4009843f1da5004e04181a900c602b439688170f321dac39588150e3e12a425680c9017a026421f8ea71e52165422c84550c5e001c72940118132020c03186df087e00444a1875d1e363b2c78b81ab00e2465478c927d077a02a4056872d102e) (ReplayFast.packedGroup 6 0x46b2078c003087e03c2171c003001e3a4c15a8886848b000c079800905ae0f2c03780630dbe09140458193246a039c0eb80cb09220b8c0568085010e18c2171c00300120b5c1e783430672018c39788050e820b8c8c8813e85c7000c00482d7079e0d0c00782e285c347f40014245800603cc00482d7079e0d0c0078e9681e7000c34e869101e6073c8ec87331d564a2c1eb8358839f0354001800f110d03ce00180f30566073c8ec8962839f000c00482b30796003c74882b70e363a520c5c00323b20b6c4b140f3800603cc92b91d912c6000a079c011001e3a5474f8e910926003c74f80870006002403180ad1d121cbc57b8e93100a0b6c3b08db9079d0046001800f00121a7434882cd07960f3c1eb82e106b1000e36f8003085a003c00186551d321b7c0458009032603dc7338157048a1ccc92e80cd010e004476592191dc6197431780a901e64aa40d78e451e3503ce248849b09463c5a008c087001e000c32a8e990dbe022c004819301ee399c0ab82450e6649742fa8719102e1c840cb8e5108e20252001c245001e002436f800301e6486432e82f105da1b7c8ca808f0896003c00480630dc210fc57d80111d3a45e406a8193010a00bc2358469092212a423680ad0cf2073c395866d03161bb440a8dab0f4e162426442f18956339a079c6df0006003c00480f305db480c1d340f3848a3c7436f8003232a023c225800f001210fc0088e9d1da603548ec819301ee236201ec6df232a003c00484ab249e00bc1f591cb1d3610ec74e4003801e0334001803d24322bdc8ec8db3000600f490c8af70dbe022c004819301ee091439991d90cb2018c0798e871cda3ba401c8157010a478c0568491253216cc79840f3800600f490c8af70dbe022c004819301ee091439991d90cb2018c04380f3015a124424e849f23b903ce00780cd24320bb4031872b102a1c5c079862f0fe23982079c72b102a1c5c03187f11ce100f621f8003048a003c00486df077a00f48ec80f3035a0e9c8ae8e8481e70914001843f077a00f436f808b0012064c07b873323b236ec00183bd048a10fc01e91d90d3a1a441ae80f3092649dc04386df011600240c980f701ce1ccc8ec8063015a1cac3978815100a1c5c3a08dbd08ce0bc49518e790fc2397a178c08700c602b439788050ec21cac40a87730e3e0a2c00780cd05de475c32582f103a2090c227800503c60cf404b8e77054238fa233c0631cfa398c56f8ec481e71b7c0458009032603dc07391d91b861d0a01ec00f00123a8c57b8e951d3e3a747488087093e00f477583a6807b0354046800f019a018c056872b0e5e205440287170ee61d8401e8e73067a25bc11e864b03c203ca01ec0d5011a00f40168287051610be33682ee807b01c4046800f00c610bc95680791d1e00d401e81f100660fa474d442f801201c494e42ed97963a32001c46719ce119c3fa846700121b7c2d9824508ce10fc3c3808b23b2002439986df032603dc6e282d51e3a018c0018ec3254639e472f8ed9010a055c17691d280070914233843f0f0e022c8ec80090e661b7c0c9802101ee371416a802f1e3a370446c842f120a07a404280630be23ad48f4849d0eca3a2c73787c7067a055c0014dc59e3a19a43038ed30fea236674288d91cd5370673088d91cf51e1e78e800f00121b7c74f8e910b66003c74e8f151d2607a40438e9501aa018c1d38ea10f0e3ad49504dbb9daa24167438e6d11b30cf40ab8ace8feb003c00486df0b660e9a399c197251d119e122800f0012018c36f80bd0192124425884af01ae0e9c23391d9032600b407b82890cba10fc7948e851cd6021c01c815723a5197695388d91dbd119e00782cb895e10fc74e4245801e033436f8733048a02a4165862f085b3c648ca8e528597091421682c91dc5091639980090dc61b7c370865d048a486416587f515ee023c233846b120a3b5a122c65d001e002436f843f048a023c8ca846b1d3a00bc0c94245887e1ccc1de865d00121b7c34e86911b8247643fa835d0b6609123a1c0631d1a3bbc76e81ad067a47b46de424585921b7c0458009032603dc07391d9001e033403183a71b76370c8bc81cf1daa3a1c73681e90dda0cf40ab8bc3027e09d43a18a830fe60be43b18c270c9609126e1c6df011600240c980f701ce476400780cd00c6021c24f862f1d86398473d8157067a04fc3a187f30e6202b406781971c9536ee00783a70dbe022c004819301ee039c8ec80631dde3ce46de808525321d0c3f987311b7602b26e0c00f00123a7457b8071011a3cda6ddc0cf23e11fd636f87f495ef003c741465d84b2003c21f865d074e1ccc1de8af68cbb032405e800f019a00247538eeb095219743178f2895ef035c24880c9017a002403186df1b7647640c9802d01ce03dc1448af7089646548bc8ed31d0a39ac042833d02ae48ca57bc491001e03340318af7010a02b439788050e8236f43178ed51d0e2b7c7364dbd80c63a347388adf1db92bde24880c9017a018c03986311d8639ec043833d015a48dc57b4dbb81ae124406480bd001e033403186df1d3a3a8c8ca91f51d3e473417e8285010e3a3c720828b015a00ec2389271012d36ce0d68e8d1d0e2f2e3178e7a95bf0cf456f49439dde17e476148018dc61b7c370808b0112023c720848b122a3a7a3c8c2c31d85))))) (q (q (q (ReplayFast.packedGroup 6 0xc716804b05960b860bd8f0a8597038413cc06b00f9073e7748efb0dc61b841568e550522034413c876b102e1cb4056848b096a2a1a0c9c731015903ce00886df01e60b2c7618391032612c42d781cf1d8a3b0c37186e1055a122c724847105222a1a0c9c1931db10b2e00880f311a20262122c49324a5073e025818581c201ac0ea807c8133019c78e81a9030a073c1c88193092602620c9c1850096038403581928133020c77e80d9015a1cb440b874d033a026473741cf809603840358eed032715640e3817b00f9061637186e1055a122c0c2839103261b8415686df1c9a395c2ac8a8d0e06098c0e3c69d0d220d541ef82d083271b7c2388a87188a0a442ac8efc830b1b8415686df0d3a1a4476f8e4b1dda15642388ab5188a34b438183b104c60d545ee40f39e3a06a404180031c26385470c806701b2124c1c881e9015a1cb440b874d0ed609e41488e01033a381404cc0eb030d004604c801103721a74348818506ba03cc13680ab80061b7c7098e091c7245c471a833d015506160da801081e74ad400840a98dbe2ef45da844f175d0266001800e80230c1c001800f01060264008808d05920a1414582fd239a06a413680031c5a000c71c849f1c26019c05440f18d221a6430c80030dbe384c71c8e2922e236fc71a409980220234164828905fa000c371869d0d221b8424580f3096212bc04c8ea11d3a3a6474f8e0b1d223904078847106ba39cc19e850d17b5026600880f3095e12c437086e305fa122c04682c9051209cc00186df0132388478c927b1e363c5c07884710ab23a042868d1c81e7023416482890046166c332409981060264008808d05920a14145828905fa473492c870f244203cc07881851daa3a1c7948e551e620b0c19e80ef0a1a034c17441858e1e1a4434e835d24b2020c17e808d05920a240f08285051647340c280ef0326156417f82d083273cb475e8e5707ca010423880d3012e062e00a91f70e45061637086e309161b7c9068e3f08e2311469683b117b903ce00180a91c5903c601680230d3a1a44134835502a502a60018e131c1e3804161804108e2034c053d25f012d004634c86910022026474181a91e423c647658ee301523bac31786191e2e0e342fc8185192d026604c8e990e1e0e9a04cc70f1e410046001801101323a0c05380f3001e1a74348835d0dbe0e440788ed51d0e3ccc19e8bc30dda457479840f18d3a1a4407840f38006003c34880990d3218640538e830d3a00441ae839101e63b547438f3307260cf45dd40f3814e0264741869d0d220044078c35d072209b40018e131c1247bc71c40a781323a0c34e869100220d7436f8ee31d8639ec777833d014e10848ae86df1dda473c055c6ed1815029e34c86911dce18644a1838b1775026634e869100220d7400186e30dc20b3c04c80cd1d323a7c7058e911d2639cc03580e3067a029c25780cb011202ac40040a79d2239cc19e870f1d3a3a8428683891765026600880a701e201c421084af1dd60b3c34e869106ba1b8c36f86e10132038c0658089091603cc78c91e5122a3942079c6df0722230447488f911be4834227833d1da903c634e869106ba1c3c04c80f104d23c02078c70f072203c490680f31daa3ca4798833d0a1a2eca078c6df05a22ed463280f107ba07744eb813d1cfd03ce37186e1241a156476c8f2d067a2ef45d9844f0a122ebc79a848b009645f2078c6df176a48e476c833d1d15026634e869106ba000c36f8e131c1238848b88098814f0b3c34e869106ba000c37186df0dc238547718ee91d8639ec03580e3067a029c25780cb0112234c46480ab8916113c46140a79cf61b7c3878ee71dda14342ac8bf68023029c0088e8304da00f600186df0d321a447098e211c5a38e41c8862f18f245c47758619077638a2008d27d0006004425880e5000602ac01e926b1c6902ae072800324d638b201ec4af24b21244053803d245a02ac40b872d0ebe02b4078816700da1a74348815104d20d52078c559095e4964258806d00061b8c36f8e131c420e442618c730b7e05ac6dc81508157156425784b1092202f407286e30f3203c40b380ab1e2e0f9422a846d08e2394402580a522fa0bfc2df81de81e31d342ac800324fe3882055c74d0ab249fa053c0031c2a09a4770403d807a0afc15e8eca807b1e4477140119c1609a474b400f84da3882004c5591e21000e00191fd007a000c007921900220b840cb920705da003c00182e124460024008808b05ae01bc1e583cf03ae032c258834d01e239f40d78efc8023000c007800905ae0f3c1a6921901e248c47228af6801f000c00486df01e6023c00791d9032600bc23580c912c5003e079808f002203c405380ab0006003c00486df1d223a540c58e9305a60f2c1e7828907a20ce401881c708d5062e008800f1d2a3a440798003027203c405380ab0006002416d84ab07960f3c33283d1067219ac17d40f381e60044001818b027103ce00880f1014e02ac001800f0012018c7488e9501e602348f082d305120a2c1e583cf03c24852079c00f01e2029c055800300122bdc74982db07960f3c1e8833905f619ac165866481e3000c07880f305c20bc491140f381e2004401ec003007a04e2078c00301e2073c8fe873281e3000c0799219048a0b8c1709223032e481c07882eda436) (ReplayFast.packedGroup 6 0x1ee23b2c80d0fb11d8640c87a08df7201437d4759900a1d6239dc8050e751d6e40a8c048def205437b4757902a1e5a3a7c78f0f191d363c7877c8e931e3c3a4474b8fa61f423a1c7d30f851d063e987ba8e671f4c3d947318fa61e92397c7fd0fd91cb63fe87e48e571ff43ed46fd903a1bf2390c81d0fcd1c6e40e87de8e1f1e2c3fb470b8f161f22382c78b0f511c0e3e3875a8df3205c37c46ff902e1d5a342c8030d091bf63ff8684802b1c1400a46fb8dfe005237cc6fb00291bde37b80148027019c00946dd81de0194385465d811a4672140c08d0501118e0478462814b022405243358d5a0cd2232c08f08c911a60478468849b01bc1264289811a0a22141c08d05050a160468284850f023414344ff8d5613fa2b5c6df0ad515b636f856c8adf1b7c2b745698dbe15a20a5c06d0295054e0368152829b01b40a645ef8d5217ba282c6ab0a091406355850089fb1aac27e45038d56140a199c6ad06650cde356833686631ab419846598d4e1b722b8c6df0ae110c60388430886701c421940ab889602aa32ac0030df918c61f891868beb01448be45a380de453a2cdc0031c71128e0018e34893f000c718449d800638b2235c0031c51119e0018e2488a3000c70c444d8006385221ac0031c2510b60018e0e8843000c70443bd800638121ddc0031c010e9e0018e0a8727000c710438d8c821baa1c5c06d02ca2b8a1abc0f5029f01b40a7430781aa17d217ec6eb0c820dcc11b42f1836a0546036815085db191415542e384f61dc43e3872701250b8691e876a85970554152c04b00d6470213fc5eb0835073604181cc84d316f4375425780e210d20e6c18d039a09fa122c6db0aa508fe2dd81cf837216c20e6c8f30e9d071e85d833d20cd04160d68ace815b1e2c3ce40aba3fa0022054c8150e95002608280091e15003e8ef82750549002600481051e0100260048195032e021c0c1869d0d2247640828357019a003c1ef80a905a2114422780ab2432197473f8065035a02b412887031d5a3994727804501a2029a056c00f020a3bc2055c00903061a7434891d9020a0d5c066800f07be065c37186e10156122c0564105801e00248ec8003020a38b478c8efb1d0e096c1318f1d00ca3b5475b833d03c608f43b287c70e4e065c72a808101a20a640208092820b09bc0824149802a202c3b2410580063884054c087032a065c8ec80031c3238244c08e011c0a0ae403281ad007e02a40498721102e1cb412240a980060a2c14892771c29003e001800f04aa095c70e400f80124764001869d0d220d740078197030603348ec80a904da03c2079c02f00361072054c3dd04d202a2056c0ad05a102ae0558e7e81e3000c70e40a985a2000c37186e11c2638b4704833d089e122c05440ad889e02a2055c33d1d9102a60548bc48013000c00480ab1c16096c74b40ab8012000c056800904be03cc1c880f10012486400180ab020a05241278e1c8293000c70c86df0dc2383c15582ca820b000c72291708157000c70c8e2d0dc238e433c80aa81e7002490c921e81e3002412b800304aa3872056ce2104b63c0204cc149020900f604691668013002474b800304de382a004c009007901f6001844c807b000c3b4401185aa19a2004c003001238b417080e100d601f2004c00900221b8401e86790d3a1a4404c81c7015a03c41aa83d30cda30ec68583b117a903c600180f101e6384a078c0830352004478e8009007a1b8433c8099038e127c05680f104de000c34e86910cda073406e81cf06ba382419e8bbf0752309a0e7c00303723bac0b48e2903be16ec21e8e30839b000c37186e11c02122c2388c4f0752353a056c0ad1de102a605483a917cd071e78980031c7203ce070806b02f601f6934807c81333c740d4808307a20f7c04c849f015a03c613780031c26036403386f8815b000c1378e188157000c70a83910c5e23d204cc3d10dbe06e40018e391dfe3b74131849301b23b040e7828d1dde076c0e685ae807b000c07980ab0012004400180f1047e00f404c8e3504de3c4204cc49f1e3a06a434e86910ab21bb40e382d106ba06d40b4826f0106000c04c80dd03be06742da8e050b4603ac3e481890f161d4a04cc6df1282037c4c080b5015a077c39885b50fe61f142d1403d8022002405580f105c600f404c8ed8807b004400480ab01e21a743488559248a0b44761803d036a0d72171c0031c2a45c49228e34847f3bf411f855905c6071a078cf1d0352020c001869d0d2238e476e8f3900d6019c2ac81c705a205ec131833906ba3b040da81e3047a1d943e387510312039c0a640ab80220f7c004826f01e20d9c0558169036a01c40a842e3811a000c70c80e102f6098c171801d009625e414342e3800609e470c403d80120044171809900790b8e00180991c290b2e1468a8c847f000c70c80991d89073e76e806723ad0736033808d01920a1414591d0828f019c11f40df811a1b8490482848013000c06f800901e738b41378f0a81bf03cc16a922480131b8400880f3011a0b54142828903e20ac406e80231e3a06a404181cd019612c42579259039e037c1378009038d037e16a808d050a0a2c0018e1322e203640a380df1bf1073e0018e191dfa156413781c681e703cc06380c5242503ce0088f1d0352020c0798ed51dd2019c0f48391039e)) (q (ReplayFast.packedGroup 6 0x191431f891d097a25a24b2c41f0d36259427e8405125938062bd88591259107e20f8e01125a103c4ac83fd12cb25942e289811c5b176c707c7650fd5380620f8ae511061914467c8590ec225ac35388b3127a1b7c37548b38106021c467896e883f247420f83fd010e020423b879f0e4222cc2068e0112b122ce1fe8081010e24742b184770f3e1c8402d841b0ec225ac4b68087010a259431b8e2c8f470e7409788b2883f24741fe808701021e8c4964417882e007c20f4c7388fa107a2b1c563125a21643b0896b0d4e020c0438c7312de24f436f8e0f0dd5389635085ee9c1f158c496808701022bec48e84010f471e8c23b4c738ac624b4467c76112d6233c20289591c5a1f04397896d010e021470948cf9c4a1efa42cc859129631cc2be87bf123a1ebc2008e0e90b3020c043885912de233a3d1c7a31c4b1ebc707d1991265216642c88cf927a15dc71048598f7e1ebc297876112d6133c2728405098238b44ac45638ac616042bd891d0976252a2b1ce09127a25b404380810a0a13fc265856312661efc3a186bb0b2e1da44128e250a261bcc42c894b0b52451c80884bb08fa247242cc6950ec225ac32c876112d6383c42c813d06de233a716c62512d1383e3b0896b12da45541c08e0f119d38964b686bb0d2a1d844b585230a56252c42c91550cb2233c1c0890b075a1bca704c57509ae13fa3b0c761101238223b0c76112b21fa4700c98112c9302e365862c980b09f43eb85db0cfe13923b0cc051c1220243d68e01129631cc3b0891d18161fa47128c658d521baa605c083010e1b7c632893d081e302a714c4d70a051d8670488090fd21d84712c96d010e021431d8e1312d11d8670488090f5a38044a58c730ec21aa46028087010211dc1fe8c650dd53866119833498cb020c043869b0dbe140c6324e019c1220243d68c051c4a24b47008e190802247270cce0107fa021c70488090f5a020c6028e25125a25bc49e8e190aee2b9490288829c03021c70488090f5a3014712892d0a621fa413e80851c021392712c96d0106021c2b18561127a15d4281840f1c4312ec48e4e198c8218ec48e84bf12d1385611683369c1325b435886d10a5224ca702c40f0bdd30166028e05127a041c0978123125a216429c8e089c0b021c0408e051c3225a455ac63b156a18f431f89590fde247444187311c293816702894b11e215cc36f83991166387635686ea9c3338144a5857312da1ac4043808512ca193431b87eb0e5e1de441186ef0b0e1b3428c85be9c2b11dc1d08407116604bc4964e1392ca18de32686369c1f0eb44854e0ba3361b42702ce05125a04bc60245618b1a15822b1c083010e132c26b85629c13020c043896f099e46c43df4e058a62041c4b686b1010e0214366880904fa1fa42738e018cfe18e44b24dc590121b426e1c6a90719370609685029b7f17442e780329b7b14c427283fd091d36ee441839f1b73076c48545638ac624f26d9c1d90396032a5e5cbcb0dd534b609783349a17049427f4ce7845a0cc2639c083010e15cc2bd8c65927a302e4b7892c980b22cc1cc88f097ef0c0c33c4bcb8c7e2bda5e1c1f105052606043808513012bee3228af791062b961cd88f095c71de43f54adf85fe0f7a567c5790dd52ad604380850c7625644b289818b8a18e24bcc12f09fd0e5618983b1072925be267856292c70b4c93c479380ce1e4c93091eb24ca002c0a349438112499a4a0c5770add24562ca878907d645da482c915034e241248ac915208606bc8444915835a06a40d89046920b06ac0d4907088e703442398043012d23e6322848c8ceb19d418548f5835a0cf409f427b851a079413d48f3836e077a309c1c10299183e30786130d49237e2eb86a48ce719cc18548d98b02234e35586ea91a3160c37543f587ea0fcc35248c9810a0afc90048c38afa1212443c33d01d2004c572813e838f071c880481d83421baa40cc3270225205e18b833087af0f5c1e247d3857a07a4042806724ca2bfc3e948158c7a1baa406c6db0aa9202e1c881a9030d1ffe0e287fe900b00bc8c748038f421072400c4ad04ad1ffe16d91828ffb12b421947f781ea05323fac3e90fe712b48c747f188ea02523f6c58109fd1f9e20e8641230105a60b481508fcb0fa48c747e38062106a3f0c6db0aa11f7e35386ea8fb7050439e87368fb30b6c33347d3847a1f4619c83c485c7035415a8085052200dc17147c98b021baa3e3c1f3046d1f163ce86ea809f013c13c47c383be15fc0d1427b856a492c13d47bb805a03fc19982368f7317ac20e47b38e821a123d4c70100f11e9e2f587a587d210723d0c3ef07da1a923cec055054e120c052479980f21c4c36e4797856e1dbe068804105321e421adcaff00250d4e1a9869706b50ee63b792930771003e033800e8f23020492040a78102029a0e8c06703a11e3e033896e8f1b01c48c4478b809a09e217dc2b705f5114e16184528f0f0204792477d857a49d23b8c00322e101e60318078830f020c0c3423d80ce08f204bc081012d026e040809a84f7021413d4189810606220c6c0830319024e040809288af021c22b442980d210a2120c0670481090e0338242828301940a0414380ca050a0a2c065028904fe032813e88ab021c22a4459810e116204ac0810129116e043845a8ed720343f14769901a) (q (ReplayFast.packedGroup 6 0x1d3617f8089011a0ab4154864304060dcc3a686cf10121f5c1cc88b71cc222c23a6c6b711290df673d886f06fe22f446081db1cca23ac1018e7d020e0cbc44c830f06521d34409916d06fa211273ec089011a022c0d183dd0dd20ab273dc39b06e60e8444c4e7987622b6a73bc08f0112122a739d049067a422a738c4cf09cd399e047808b0aea399a737c6c3235539b6266852109cd22f645e89009cd709d422790df20b20cf485748bd86e622f2733c4d70add3996044808d07ba0aa2300c6010d49398e39585da9cc317142ee4e5f844a0aba72cc6b71cb11e063c0882083f707ec19f4e59867e1b440fdc1fb102522561cc8894917b0e6445e4e57804e02e40a947138e2604fa729c057014907fe33d867f0a2107f60fe81ff0d49394604282b50ed9393e03381e30ded393616181b124c9083e0f1820e9c931ae43784e4581ca06dc0654e418afa11ec3754e3f8372032a71cc445221938d625784329c6306dc1668e2187b60f12709c3dd07b243c2577c39f15dd206e40d88069c0317148b24dbb8bc636e68b186ce990717142f04ac5998e0e7c5624c5b95c618d25e5c66f0e1a203a58dcb1b073a2f4a13dc62f04f52bee01b847101292bde224844520e92b9602c81328c2b18541264187834e03bc0c347a98f521c8a4bcd15f0125259604682d30195256606a80789297040c8db49338df21c622c5c0650b151f062e986c90d490b8615a82eb05c230223d6c66d05e5158e25385628e9306f416983c48e871b1c1b286588db31d0c41287c10e5e1934319867b0ddd17ce13a864d21c50dee0cf86ea825304a436c85f303a60e641cb869706f6252a2f9c6c702521a5c1bd86d9072e0e641cd87490d0e1a440e98b3d161a29741d89283103e09f43d685f30dd618fc3228b49097e2ce22f9c5830b0a15e459d8b390be62cfa3a4c1d316991b660e981290d2e0dec36386870d2225e436c839f073a296c5938b0b075a07545959283103e09f43d689650dd6160c2c28579164a2c8c2f98b288db31a5c094837b12f22c8457b83a1150a30bc36286d90d5e1a1c348858f12661bbc40f827d0f5a1d24375863f0c8a30ec25f8c2a9267194c61c47498b0616142bc8c2d185630c42f9c4cd0a361394237914c86f70dec19941298d5e041c094893312b2074c4bc85f30e920e746178c3b024a193c6168ae515ef07546194ae591e2163c3d58ab5a2b21bba3a4c5f3126625640e989790252041c36386af0d0e1a445938b0b16662c841d6864f073e1bc452d881f024a09f459288f1099a2cac275857f0dd619143218b23080e2cb22f9c93312b2074c4bc81070d8e1a1c34885f3164e2c2c59083ad073e296c31f81250dd62c942bf8749165517ce499895903a625e409481070d8e1abc343869107420e745428bad185e049431f830f185a1bac26685790afe30c4619858911e2146c3d591590f6e1bf437785f30a2125e661f896d873a2cda4b5cb3707422a6a4b4c3a1151d259631f8645166612fc59149599266074c1cc8397020e1b1c5868b4d167a0ec40928b3b0e92252e0ea8b4092671a5c499493d8b861772478c4cd0a36139a467c71b0fa91d2626687488f9b207c2e187d70bb904a63628697025224cc3e648b38b721d2c41247cd87320e5c0e98b448e93146c94184e70f5e2082094c6c50e921b143e6812918b51d26597839d03a630da36cc6d911662cbc1ce88cf11e230da36cc74918b61b64441854713b91d263638bbb18d61f34597839d186e1d24478c1d313b91d2608887488f9b1a5c3e6837906651f364598c6b099a1b1c5dd8c9d0d5e041c27387ab04fa45643db87cd11e2144c8d7813d075a277461b81dd0b72320a478cc6b193a1a542c385970b1e31dc64185730f6b06542b546d98f6a2cbc097869706661b6444147b58d0e1a441d087b51526220c2c185430dd6320c31f8645193212fc62547b5919e1b1c5dd8c6b027a0e7461b815507422a4c3438691020e1d2462d8583023e23c4375814f0db213e4321864520c632342018c4a8e9304f426684e70f6a1d240af48f18d8e047c0a7837f20d1233e2958c6a9167233c64d85190d2e24cc4ee88b311e2316a499c37b125b048c19948cf919e14d462d491d844a0cc2485c12306ee0cca467c5190d2a160c27f8125119d23c634a858312f1233e2a089dc9167148463548838d2a21662c184fe8f4715ec37547618af613f2390c64d0de1107e20f8721127a25b404180870a321d843d1894a8ec31c8449e8db90ec225ac4b68083010e21644a58543126624b435d859712de1d0c41286f3075223c242cc96d0a32020c04387a38b1a15843d687cd0b711c863b0896b0d4e1b7c2bc86eb0e4225a457b8645097a24723cfc4d709f91c8639085790dbe1e8a390c5790dbe1d844b586a70e422f2c4b447218af21b7c3b0896b0d4e1bac390894b097e2bec48e47218e421d844b5808701021e7c4968afb123a2b9423b8883080e190c4ac479f8a863822390c96d010e02143cf87211c251e8e3b0896b0d4e021c0408ab50dd5158e1f88256883f233c4a5841f10b224b42c08e20883f107c2b1876112d622cc49684fd0f461a548d4890a91672b94441876112d61a9c459893d0dbe38c2467cdbb1c02107c3b0896b0d4e25944ac86430dd6233c34d84fd12592596700876112d61a9c4b28e318dd6) (ReplayFast.packedGroup 6 0x1dc28c8eb5129e20bc05f80b100e201bc0368949129a1b4c40487d7088a12e486490730bb609ac2e181ed21ea3aac0ef81ad07b2449281fc0711da9252675a8519129e3bb431089490d66170c36688090fae39f440a8916a02307fc7b28eb500e201ac77e8fac9ecb01c40358f651e5e3f2a7b2ce6900e23cbc7b1c445227139a626181ff00e201ac73484f91d863cbc7e5911504ca24cc13590f91eb302fc058807102e6077c0ce83d10f2e403a734ceb5129e39a47768071004a005c495841d0a6a19042a5911502e63ca2797c4c31d6a253c0ff8541024a2152734c025002e39a2761c07100de3b0c8674933889242aa0ffc4c3004a005c75e893303fe39a648b841b097a3d620ffc9331e5e01c40358f5f205a112481e86db1d7a39a40379021077a02fc05881ff0aaa13d4132826b03be406c81283d10f2e1bac2418fe483ff130c797807100d63d7c8168449207a1b6c499894f105e111406b8ebd00de408403081551ec6103c49881ff128d3d8e038806b1ebe11248c2903c9eb3189c4a649339e5e01c40358f5f089240f42dd903e8bbf202413e84ec83ff1ad43668809100e1f5c3db81ff0a22177c26984d50076078c49992ac9e6301c40358f5f089240f475e8025002e106420d8545109a12f4313885c9e5f10fc0358f651e5e3cc475a8ec10aa63d8a798c06b1e613ce6035806f1eae0adc79bc26b1eb107ae0f681eb0df93cd63668f338dfa201a798c5bb1e593cbe0358f5b02fe3cb621e8f62898716d42614ead9d5a10a2794c021002e04cc77fc6ad22d1257605f80b11dfd1ee601b91d28b57009400b87b889873ad4038806b11a616ac7d684491daa4454261902d0e2313e42a544c38b5601c4469806b1f5a112488a806d20ca130c75a8157007203a4388871907920454270854a8e2301ac0388fad007201b4832815700f116ae26084bb11a63c744ae871102fe11142248eed018602fc0388f2b1d9e44e42d58f291c1215dc76986ea8e23257478e84450892234c75a80c3017e01c403685531d9e41e481e85ab02ae382442f8851109e1b4c388919892bb3c74222844911a612ec2608eed1d6a01c40b9819f0aa63cac89c86eb1e4e2574794c025002e2484313841a9e4f1aa437586410c7624824bec5e70dd525c6375841b12bb18f44b8897d12ba171474386d29e4b1ac43774f1d9d6a3c7429d8523126d3c76469806b00e23f2c0bf807111a601ac7e58f1b9d6a154a773c6452409234e26088d3087a3b9a78cc3d903bd3c5e316826b04ca17c47cf8f831e2b078c7554f0b9d6a152a780c17909f2155277fc17f03bd3bce1d491c491a710dc21f843d1d6a030c05f806b11a63f0c7d58fc51de616ac75a84d70aea140c77ec1790aa53bee3758ef9818600947714ef380d610dc21f843d0a963f0a778c3e508a9234e012801711a6189c20e48d39dd210f477680c3017e1aac4698ecf0b563bbe2ba86ea9ddb030c05f806b0dbe16bc25148d39dd213d4469491b9226109c48d4eeb8dd63ba601280170c7a179c20d4ee79d6a25f43de86d29dcb02fc058815503bd3b8e31e8464905701ac040808710563d1c23e8fae9dc320b42c54edf9daa3eb246ac8d5119525c631e89709dbb170c2ed4ed9899a46fa76bc44520e53af60388ebd087e111481b4ebd80e201ac7af84371eb93ad675e86db018602fc2d88eb500d610fc7d948d58982235276ac43f088a4422769c025002e179c20e4ec5822213b275ecec51d7a3b3e038806b1fa63b2e21f91429d8b3b041c18ebd087a3ad2761c07100de01ac21e84491f213b06760852b0a7a24c2760c8550a46214275ec0c3017e16c275bc37f03bd2ad67d9906b02ae40c23e5cab50f953ad60389116907721241ce883a8f9318f43e44739822a1ce403c4eaf8dd6160c2c284189c4b190c1198e2506613ab615b87929d570adc0e84ea98d3e1a8c1004ea7837605b40a64ea1858a051a74dc58309f93a660fa82569d2f12bc12b4e9585ae4952747c47d07d6118a746c55903193a2e03281af0ed91df61fc86a482cb05940a6470f80b6106a0a9c10102a5196e2fc80870c5e07a40e881470efa1d9c173870f0cb53a2635691749d0f20243eb85da9d0b136420d4e838d8e0dbc32c46818d020ca2740c4051cff17142ed436386c646f273ec4030bb525960db89648db3163436c867f0cfa18cc8f386ee8db3163436c855c9cf714bc732c405180938b632685c51c5a18ca4abc31b02420cd22aec58d0ab9251632585c90c6523f632280a3055923ae1ef82df0cdd239685690bb0c5e430245ec10706510df645e837c91830224046864304660aba45ec089011a0bfc45bc225055121f611283368adb151c32c437d86fa21f448088c10d6e1b3c0ed88eb10221d2c29d88b70ada239245bc1db0b7223aa43ec37d03b618ac47e84c111d515b62c385890ada23a21bec1db06f91f9e0478089005600643f3848690d30a647fb437d86fa0e6c43e437d86fa161c45b856d811e022c2bc856c86fb0df4434486183a615321bec37d1cae02f405d80b9079e16c40e9808d0116421c88283b10722218409e905a916f22dc49d858f128922de2c4859712ad21a61cd8868908b15f442248998d0a225639984e490df1ccc34248658c761baa3a6c58509150df61bf88bd1cf60df43a6837307322192422c63d1ced)))) (q (q (ReplayFast.packedGroup 6 0xa264c5850a050ef638b807885c70a6404b427f906a20c436988090fd226044194003887e000c006894903da01c4037806d221240dc78f9073219206bc06b84970db609fc2de86eb077a143c13582e321ea0adc264823d028e0cf42f891250c5a0f643218f288a1f01c4037850f21910ef60f6800d087e01c48849037092e035c0369073035e01bc86483bd027a09ac87a82b7099208f4287c1e304ca42a2264c07100de432415b806115fe4994040819d20150b8e038806f219203040588017004619dc31e863f0ce23be487a8283014a44f489b90e5201607a431782e2877b003421f807100da41cc0f6850b0a1e2524884903704fe16f40018f1f0dd61b6c24b81af02f201bc86485190182008c42f86cd100e07ac1de863f0ce23be442d8283227a44dc31790e4877b209c03880d700de432442e826b097a43d44268eab0c8217c4316427f8db63bf2006c017004a003420d85e7129201ac20c84f9077a085627a8f18801b177c4a4800d09f2370a006c1ed042a12842ef894900da01ac21f8f530a1a0034207827f0b6a461213fc06b0b4217ac7aa8f3900da3d4c0d7846d00c209fc26480d91e6d132638484c884ff131413f45a18102021c79d847d1ec109fe035806f1eae078c79c806d1ea606bc03087350e1616940e8866b0186030403585f10c9e199c7b3400d842a10fc2ef806b1e72252436d81ed00da3d4c28681af00de3d5c2508025002e107413f866b098a18b42f882650f263d5421481e3001a074213fc4f500d60ef47858eeb126908562ef8f0b07fa252428c81ed00e201ac012801708d6245c36d82150b6a130425d918509ea3c9c4b8421580e201ac7af90250db601b480a81af092e035c037902100c2009400b827f2076499439a87010eb22bfc3828215083611b4264866b0c5a17c4132814703c6406a10ac5d90bd6406c01d81e3255a085411e815506460ce419e838507b240d213fc55700e201ac7af90250db601b480a81af092e035c2358f0b0b0e01840bf901724ca1cd457f870b0b4215442a9857b09de15a4720807100da40540379021004a005c798827f027a406c823c1e30479405e038808101063f940cb9016a04b01bc0389021056e09ac812503b818601c404080871fca3a3c81d491780e201ac23585df1292009400b8916a023193c2fd4f598c9e0eb47244f2d81e21baa2efc94900e201ac2ef84f91d173d6c21f902c8bbf3a2c03580f10bbd3c6678586ea9d1701ac07886e9004a005c4a484f508323c2c8b449499292067c796494983da161c037806d00d625243888f2d1eb2411c25090111f4a3dd47c980d9056e143441682651d163e1c8f581e3047a0cf47dd85bf017e02c40b98f18a023161c2df9010a08f01c4035858700da3f2c7b985b70a0e16fc4984f598e2210fc22480711d86161c87c8265126616fc7ac501182e63b02807c06b1c5e127c3754ff588d61baa7bfc0c30182009492791db00113cb60388f2d087e112481e4f2d80e201ac7968f5e929309ac388c071202213ee21f8449222910962228f1e83db109421f81ec83ff07a40e841ed83fe07b4388842508923b0c038800300da01840128017222a41e4795844501ae44e427d8265215605cc01d86eb0bce09ac20d90f908da39043228483056e45048078493208d1e1e06a807100de423c7fa803b05321ea43c344258e2207b40ff807100d625247bf9011084a3f2c76184431f7e01ac03882651f0a13ec0368f731c4e0184012801702e61bac2f3826b08363e842368e410906191406c82b71f923d2c2498041208f0a64821d043014d1096808806b12923dfc037806d00c2009400b843d1c5e3dd47c984371f8613ec1328f8703c605cc37585e704d6106c7d2846d0906191406c82b71e9e010414c8425208720dc09d88789037206c34444fb804a005c27d903f8afa1062808c07100d63eb421e8fb09fa71bfc3ba4fc78c7e1baa212c0a7012e10943918f8995fe051a7bfc0c3017e491a7b2c06f00d60adc15a8f889e870304035802305160a0c7978f3f051a3d0a797c29105323dfa794c93512120b9443c4f0b804a005c35586a908392526038806b12573f4c21e8fcc8e2324ac0ff806b004a005c4a48f0b09463ecc21b81790e223f12785c5bb03d93bb6946844c8cb70af4035865a9cd312540358061093a3e6404282bd0eb61c7c7348f170cb719c477c86771f8e3f0432d8f9e9cd3030c058806b004a005c32086430bd202942328f831e923f0414a8471012d1276060806b00460a0c321863f05463c5c0408f48815702ac24e4dc38db605e42a84949925601ac03881ed0b763f324a3c26b1f4124ae22281ff03da16ec001843f12551c4627c841d0e221062495c071004a005c89d9117122f13e420e841902f21c463208f288bbf009400b841d1b861062261c64122d107b62618eb503fe1c440f6843f00d6177c417c4371f55177e2618eb51dfa07fa261c1ed087e130c06180bf00d63cbc2d88fd2898707b42618eb5129e01ac4958535105e177c42ac4371f85177e2618eb5129e24ac29a83fd0bbd20be2618eb5129e24ac29a81ed087624ac2efc5df0da507b62618eb5129e01c40358e6903da24ac29a8f0b09ef3d8c7e541eda02207fc7b284f70d5639a426181251dda07b44a38865129a12f448b8641033a123a0f6c855207e) (ReplayFast.packedGroup 6 0x10fc006c071001a01dc76a800300da01c403b9065001a055c01c80d7077a01dc006800300da01c4832815701d209a406b84b50b76445c0d78497084a16f4783806b08d60a8487483db098a1baa150c07100de42e4035806100460b7c15b875b010a020486b900304e20a8414044b580ee0034001806d00e241940ab80e9007209a406b84b509c21ce225ac025002e1074314854a884b01b4038906500de42e4030835321fe0b0c19e8829246509a6006807109f601de006807104d601dc134844921f10c1e931809484d301dc2128003001a00e40388025002e09a40ab80e91d860c1c38c83c90dfe099449981e3014e10742ec829704250eae0128017014e1062134c07100da112483c4077884a000c006826b007201c403686db04ca0eac0ab807720ba41342b2906f096a3fbc134819701d6411225ac06d00e201bc0ab905302fe00e4151c29903c60adc3b784b507a21c8c3ac8aff041e08f41918339070909a6036807100de414c15b8f0b0162018400b819704d241143a8921d010606a438381930972124c1779077051611f4052426980da01c40379053056e01ac23580c3018201840118197208a020c0d4880b0312415c2ab8e8f050641dc14582a30926475c1e882688acb01b4038806f20a601ac2358265209a078c15b8f0b004a005c1ec8565067208f43af9263096a3fbc13485e70b97120c20d44b58532024a1d5c00d000609ac03884250db605fc28c803900da035c03c87170e7a12d41d5905d01d223d470990f112ba15942dd833921f612de0d7813e896b01c4132826b007201bc0369053216603a4036807100de414c06b817f104e018403c87170e7a12dc86282b9035a1d6c25a8493109a1e1c23e90cc896f01b4038806f20a60f642b2895d067216ec09f81af21a10eae06b885f104e00e4038806d056e0c1c38b87190e3a1cf490786ff0e0e099425b83390d6e1b34407872d0aca177c0f18147075641bc0748e4f0b9617ec3d6866d073e0bba1d5d20f056e078c0a3882700e201b4030833d075617ec2e585c31c9e084c0758299208a065c7f743ab8f5a12641d5875a8bbf01c4036904d214a03a447a4565818202fc1ec83c4896f21041b38361107510960068071096e1b6c0bf8553001a01c425b842500d611ac2de86eb03b600340388003096e16f436d817f0aca055c42f80e90a3200e408388490da6201c2ef87b7109e0454281873709961a8c428873d0d6a14440d7813f06720e1413283348bbf1b4c40487d70bbe0e7c41b45df8c86215c740885a8acb01c40368ed689c7101428e9138898b03040588025002e3ba418586450c86106a25bc4491ec509a6134895c814f138408a401389ea1062006c07100d6000c7d6800d0025008604281e90df1004e038806b00263f2c0368f7301d200844ae806b00e201b47b983d91f7206b40378f9107ba3e8415b833d01b2029c174845301023dec0cb8f4a814f01ac0388e2708d6030c05f8497096e124c25c8fcd1f9225342d785651df50086035807100da3dcc07480131f96076c2dd8fcd105a251c035807100da3dcc0d7849700de3e4406080bf056e03641748339067a0f347dc401380261384012801700e201ac2718fbf08323b4c2c2806b00e2029a009c06b00e201b47b98159020e004c0108f4b098a065c7bd44c5820e004c035807100da3dcc0ac80e9034e050439f83c900423d2c08a8047008a3efc7c280b10f3a01ac0388e2708d62072010c06b00e201b47b980e900423dec0d387db0bbd008605f8021236d004e28c8e09124d0036001806b00e201b47b9800d00263f2c28384431f9a13147df45df807e0452262c27f00e201ac713846b020e030c05f86eb09433b4c70485b284ff009400b857b207d004e0358071001a01b47b9806f1f223eb4713846b0186009400b85190bbe04f409d85bd0b763f3424b86db0dd6004c32286430c7e106c2328fbf1f9209fc237826b0c5a24847d085f1098a0adc3c74013892e01bc038806b1f22030405885e900260adc16182c51f42384c3398fce8027196c037807100d63e4406080610046499457f80130941196e060807100d6008c04284a08bd30304058807100d6005c06980d91e963e84052863d07ba0c2a2efc5df00d601c40068fad0fc215ec2a1806b00e2389c23586eb0bd2213425e885d1dd23be47df846f1f9117a642f86b500e201ac06080230c82191442b883710b60a0c2e28f9b052645922efc06b00e205fc7d645a18afa20520bcc69f0a05029e7138ff4801b01ac0388fad001a01b47b980a702fe3f2a053c5070a4614a475a894e801b01ac03880bf01623b047e58eb70aa5000e001800d00e201ac385800d1d7a25240bc80a70489127621b8f4883db10dc7cf40a7800600344a481ed018201c4036806b00c2008c2d08793093a3efc7b98f5f035e067424b8f4b0086034c23a826b1f420adc053828b052212861418f9a893b15fc2ef806d00d6128433b84371eba3dc40d786eb033a1b6c7a4808101a639a424e80411f323e0c32d85e91e2d1e4e001800d0ee301c4035870b905e3eb22d2c2b70b491c26036806b086e3dc233bc587018602fc036806b004a008436f8421249e472c2868771125d177e0358021002e1ab43558e0302f204ca2d2c2bd1f291686001800d00e201bc0358f910a1f10dc7c74003888a)) (q (ReplayFast.packedGroup 6 0x9fe45a80870c9609fc4a242838736225a13fc7e90ff219ba122cae30da10856351835883ef0b5433141ed87320e5c4d2418b8a3e133428a413f8af613fa09dc6bf0d6a1aec6fa40c3927a17742e28d4080df00dc03740c183c60b0c11e40bf89ae15aa058c5d5006502463038e9680ef07dc32e406f819e25e403c406d8952159c2d7406b8afe3f1a030c03912b1011e32f80c90cc1009637f875e80431484293852d1acd005e028827880271acc2e18e870d9d003679986ce800717e47504001801a0004001843f00da01ac21e8f74800701b403580010842004c006806f004a005c010843f1c0e3dac4ae800307a20f747b6918504ca13d47b486eb0f2e179c2e58f3c80431464036806b0002004c0068025002e000c03b86db02fe09ac7b680470bce106c241864504ca3cf47b48299111620dc0108878808f01b4000806b084200340018f0b0779008635a86cd10221d1c0b14003887e1c22000c00d087e000c083800d002600040588021048a1b6c7bf80c300d600942a886ab0af6140c26b85bb086e12547e281af0a1a018402383e50f123f02030c92f086e030c03580251226118c7e084710ab212740cb8f78808f011c03586eb0c7a09ac3208645126a07b431688790be20b9c7564023899e1392010c0b10002004c1228021001a10fc000801304fe16ec01184951e1601bc03586db04ca0184774848308f6179c135862d1e823d4479f8f451e9a17c40d781e301b20adc04381d080c33dfc375402384fe009400b841b00263dfc785897c804300340588001000603a4009803f017e091401280170042106c313861d123612f449a842712cd00862dd80d30122125421f80c1004611b48c0864505060204037806b00c20994135813b1f163e9c7d18f950b4a06bc1f28020827701ac0308f651e5e410a05fc13b004a030c9278001002602c410a80be8277030c012847b08c902fe7858ed3004a030c04880bf249e005c23c8418817f3b4c01280170832460440640b1800205fc00940a7a3d6051a010c0212451025e60492891ca1011e037806b0a1d0006006843f000600040ac800d0a12004c42881d5126214ec1c189368003011c009800d000601ac21b84951f8604ec04b818b014e03a40358061027e48cc39f8081010e00041e48f4f1fa211f41d540a780d6003421b8fc3014e09fc0018107018602fc0d78ecf0942403a04bc0bf0672004c00180e9008e01ac0068495012e03040378f93067a0f347dd40a78026003400180e9008e01ac24a8097018202fc14d8fbb0fa2004c006806b000603a40238495012e062c05f80b1014e077c09d8061246606bc78e836d119504ee037806b1f260adc09d418b80d6062a14dc06b014e01bc7c9806105860cf40d692330317036409dc26b1f49029e04080831e9e065c7be409780de01ac7c9806107ba0f647d28fbb056e036419e81ad2466209c1b48828808f01ac006885500d6000c0aa8e2f00de3e4c24f8013020e02fc0588025002e011c0ef83d91f760cf4757806f00da1ba47698ee909fe235434a86a306b9011e0018107002601ac717806f1f26127c0368025002e008c13f804707ba0f647d28fbb0dd60cf476985e709fe106c34a86a322c2120c1ae82fd1e86219a023c27f001a01ac0018107002612540378f9300c2009400b900f04d63b4c77485e71f4a13fc20d82b701b245ac23684831e523d3c09d8081007e49ca009c00300d6029c009804702ae05647d8404780260034036806b1ede1104834401380d600340368013087e3dba009c003014e0554006806b02ae1dc4009850d1f6616ec78d401380de01ac053800302ae3e340098f8103c6011c0128017012e106420d84f50bce0a6a04bc0a70006055c236882b01d2003403580610b0a0a6c241847b1e8e3ebc069809507ca062a009c06b014e000c0ab80131e8e0204023806f1f1a14640068061004a005c24a80d30bd616ac20d846d012e3b942dd85431f66242449b8095035e1b4c38f88130eb61d3c15b82c307a9025e00b8025014e000c0ab85eb083611b42d584f500d6004c7a380d3001a011c0378f8d01d2030401183d10536191423d82831f5e09847cb85a507ca025c7ce82910eea0baa14dc06b014e000c0ab8e1b1e59004e03580a70006055c70d80f10162004a023c06b014e000c0ab8e1b01e202c401f8047008a3d1c7d58f810027004c3e240a7801a000c036806b00ee3dbc0748495084a06bc28684b51f3a0a6c26284b900d601dc001806d1ede03a400684371f56120439f83c900de3e3470d80f100c2029c76985ab1f02078c37c83e51f5e11e623c86ea814f01ac0368f6f01d2029a262c06b00ee1c4400684371f56386c0788025002e106420d84f512f912e6240873f079201dc035800d086e3eac001806d1ede03a4000882b08da0eaa25ac06b00da3dbc0378f8d056e0364770442580ee01ac006871100de01b47d985bb11a63ad44a784b511960d4c1d18424896b3ad44a7806b00da3dbc0378f8d067a1092240c07700d60034388800300da3dbc074806f1f1a23d41348fb30b76234c75a894f084b206c4aa429b808a09847c04097810201bc0358f8d0182018401192630df200840f18f971f020a0c145829b012e03447ce43bd84fe1baa009c025002e120400942a1a246447431790da84d306bc286814080ef) (q (ReplayFast.packedGroup 6 0x16ae1018330852f1714337828f052e16ac7534d51873a354275ac3fd0bc13a8e7518b488f971f2c2dc4eaf8b1a163c6c64ead824a151c27f4eab8b1a163c51045d58baa3a9e2e286349d470e845554ea1873e2b4243bc85b10ed2bc61cf8af09d3f041c2764e9d8f42106a4b8c4d10b1225c42af405380a604ca44cc6bf099a22626e1c6b51b85364e6c9856e9d2b153432c4e9399ae0e7c569495f92be4532748c4a90b293a3e32689789d1b112c1fe84849d0f147429b8a229cd3148c29e8a0e9ca31efc3d780229c9f163c3c34e4d80ae068a724c4d10b124682722c64d0fc13856172866e9c2702dc2d84e0f8c9a1af43774c5b8952119259dc4012331248e0d180dd0149232662d86ce916b232445a485d90ba248c59d44138b0a190405084129c17193456d4e038a7633025b4ce03172614bc5b44e038a7614d45b04dc38b92192c4424d679ace14bc29d8dc28043359c297853b143a00846ae4d679ace14d47014d679aa614a46b34105a0d242f47d890eb205e440c161833d02ae03540824e038a3a365a6e1c5231ab9370635886b70d6630726dec14d06a536e62e4864b0c69364e25485b09af735ec5c4858916f535ee2c7858d16d931fe63f89ad0a5a2dba6a8ca6f073e2d2263fc53f0a4a26aa56bc99f0a4e2b5a5fbc0af0172077a5a3c5410a52288a5a0c08b0112068a581c6b70d6a2f224a7c583129e13f2573c1a301ba077a432c6a910c92b863268f24896b113c25a4a6d87422b824bec4cb09f925ee2cb8f2492f32f2c344497787420e745514973884e13d24b8c7bf0ed246824b3c3eb08d1257e3b487be92bb1ac435b8c2290b70e7442d495b8c7a1f7a4acc3ad250522d645a8b4a92ab165c2c68d96929f140c0928552929b0e7c53949498332140a4a3c3a1154d25168b186cc926f0fac38749358b922212499c57509ae24c602e80590a0524be31f8bf6924f36e473f4923873e298243bc87714d92486202891b9d02225644a87dc923316148e44917968a0e7c5354913974e24261d08b0291eb14bc20284e491930e74464489d913a2d0246ac6530d721bba469c30f1e69232e2038c0491930e8455648b5873e29c244ec39f14cd2236446839d07422aba446ca73073e2d32445c57d0b7d215e42b87dc9113163c3774885884e14a444286d0910f1c6c4034885901e1cb42fd48818b861acc8b246c1861e1b0437e487f8b92194c32f487b86120f7a43cc6c906b121de1cf8b4690eb0c2433c4873a45e29ca433c6b30d9d217e32486788efb0fdc3be485d873a0e8454f485b87422aa242bc73309d921561fc85d690a3101c8cb484f84520aaa426c9770e11212634d86ea9083023c8a884fd09fe0fac08f8032907714ec2a08a3a906f382c2dc48358b0210446e0483386ce0d4a418c02d005e0a240648788905b0e6464247bb818a031c3dd482b85a606f60de83ca8e170e643854829805e007c0994827872e2ca240dc0a30fa314c43e886d2902b0e5c597467796560e5c5a046738ce60e6433b4813873a20361cc8c3090170e6463f47f1873a33223f7c2030c291fae18082b08fcf16143ef47e18d7a0eb437847db8b2e2dba3e8c585101209f46de400d8b921acc00647c58e661f723ddc28900621e22122c6b3048a25123d6c7870b97172c41047938d06139a3c8c8090da51e1e35c864f0ddd1de66be864f1ae91dc632686531aed1d962c6858f1aa11d46326865317391576267855c8e9f165c6c94739980a2022398ce391f611c7625586788e23470c276470b873a30f2384c97b168d1b6608889de8cef0e746164673964a0e5c59d4663818a077a330c64b1af5197e21385fa8cbb163c2dc465b880a466230ac2ff056117a68ac85bc8bbf193457345d58e5e208c37845cb8ef21a222dec64f1c9116be0d980ca8827104c24745ab9c1e17722d2c4051b7515b65ce86531755159e35886b7163d15960d488c88a1f03d43dd44fb81a21e4227ac6b9202113160338e4c897306b444342fb81aa0bea0c5c6b503150b8e02082e2896b193436c44a18afa1f9a24ec1ab1d19083e01d820e8903034c3f84479859a3912036c1bf00d911de2c28ee682cb06d40b24381870215b2212c1c11d29108607e8ea685b30b6430a435d86e63852173c0830dbe021c74f91951d3a021474992191d22492475186990d220b9a14dc12306c5015602a823684ff0d7414d827e87ab12c416a80ca85cf17e430c841e85370e841ea82e7010e020421088890c760a6c440442185ce021c04086430c7e0a6c4af43d592e618fc44243cd873a0e6446d435d86ba09fa1b4c8850c86256a1aec4bd05cf0b9c321864106d10b9e17389190c8a0e8444042e785ce0d741e6863d074222221e6c35d06d30e8443a435d8c7e191449142fd822239b2173c3a105ce191444289810b8a1fac3bc87651d02176c1ce887707fa21cc17e888d06fe0d742a184c110fd0d76374836885fb1b3c35a887a85cf0e6446e427f84fe0b9c43182fd113a1904457835d11690ef62a1865885fb0bf425e88b88757187420f42e7810e0204321864505cd0da627e86950cb10d764c085c50fd60a5c3b285dc85fb021c04082fc84ff021c040827f11720bf631e863b05cf22d444e88af053726043f78731080611da13fc8b504fe107c14d89810c3a22ba14dc8b50fd21fe4337864d117d) (ReplayFast.packedGroup 6 0x160c77440a5809602927d3cfa707d6002287dc6b1124d43e67408535128943d602d84fca1e3465c26691a6a1cb193431a50d385c23a9a37fc4b121a50efe3af8aff0dfe1ddc1df50df8b06140a40bc361102d43566808c3707622f4216ac2d505111a0e34185148e071c0c39350d385b61992049c037012505060778140a1a30b0c3ad50b3803642ca866ca6f21930e6454b50c583860542170c1e5051a0b82859c02f083542be018802f06421e82855c2b505e542a685c833d21fd42960da8ae6837703f40dd5097809a04ca849c0e103bd1bbe15282708ca318fc15545918ca21644377509184fa0bf2847c399150d422e02e8236a11304bc8de50778dbe15e43ef5075a0ea2654298898e95d72b245758533133d41d629f8539157d1f0635687c091d7193c4754365862e0d92839c8090d1141c6326892708de3c7a774d15109f9302624b81b11dd1208e3968822876f06c41db904c91d724f43e687d707461fe447547cd8f9a16f21dcc35f23790e3e1af881683df0e3c0f783b91811413606c849723ad1cbe2e2872b0e5e41342ee506f80ba3f42833c7d704fa178c19384eaa0bb06dc8fc40bf8aea02fa82dd0bd067a440a3c0c6bb0f024a0a1b6c36d06a508ee11d85fc9a17160c6854511899a144282cc531106d1a4e350869306b1415e7c685f91f59414e18686fca09b3a9c10182730555411632181790bdd3d4e06c8096829307f414440c183c6052406048f9814623e2702c6411c090b8e06882e28f3f15e47a946758aea1e7a0b2c0f502c90dc6363837120890a8e06782a2891301949194277859e19d2007c277001d121e24486e9090d412635585511e1941162a48658a0870c6c199503fa07e076c5e9503f872e2ef281dd02f1f62055c8345037816a02dc3324797818a031c332448da1d6427c80387972179036e044808f0919029606d80a4a06b02e42d84ccb899e13aa4dcc3a913712da60e283ca92af2da41ce8cca882b10544ab502589ae136c8db50218b062d040928bf6a03702d43314fa1836646da6dbc05b0265358618f91b692ab25546b08db69ea33e84686413b82763d427b0c2af05620be41444e51846a3d822aece510ab91f0618b87c0a02f14fc6884ad7872e296a226cad715d50eee228844d0775405620684d90a0540460db900f9f22077a434d0d310d242427fed0d921d60a448034ff9a1fa443c37691109fa3023c7e842959ff243547fe8295212d3fe6807828d05323fe2807cff10522424a776c3ad075229d2216c45100123bb4216500b874a2c7a7a9c1911ea506ee0dd814c889b47848d682910899120602184809feb07c41434fef837603f40a54fd187d600ca2e7c4690b9e0fac2f74fcf87420e645474fcd87360e645394fc981d205027e3c30305613f0616982889ddb47847764fa7a49e00227d2c3590c260d527d1c2db0cd13e3e7c78b089f4332a41d28c2898b7316c2b7418f831e15aa7cfc71d0b2907ee35881fb236530fe1cd839f187d3d868b78f851f3d363e7b08d8e9f3f04741994f9b87d23e125a3c53b168d3e6626b8f549f2f43cc853828d21c13e561ac8f9382021a927c8c0b501660f2a7c7cdfb04ea32a27c5c11d00653e1618c831b0065255e206812f12ad3dfe2c184d70ade06647044d8f987a0ec45eb4d618b1e363a3b2c7651ac13df62c48d5e9ef730fc1cc8b4c92af255c19a83190065326e650865319353de609783369e833ccc7a04f718b064544019811f09fd3db6051874c80df3ec403790069ed7048c19b4f6987520eb45d94f678a622ec2665ce03199614bc6784e038a6a380a7b2c3a513c935866a985971ac13aae7558a310b2e288a734c52f1cd128e651c8589145d3d8e61683b1178d3d861d683a917813d7e3638f5681f715fc3ef40f981f203ec3524f5d816e031c0ef4f57863e0d5247cc58511f13d562bc856888c7256c3ef857908c53d4e26f856a9ea31acc6d24f4d961a0ec45904f4b89762d6a7a4c57f0dd527ae7a485370a3a27aa7a4ccbf0a5627a27a0cf4119953cce799851f1e6614e44f54f458b2e172a7a1c52d14353cce65f852d13d13cc679985371e613d0666d852113ed382e1d68e0a9e7f15044d44f398a6a3ce2507c5350a82283a79bcf370a5215044c84f378a52150479b4f3d9e7a147c29c89909e7b2af4296898e9e7335642968a189e6f0e844d54f358a3a14dc4d54f339aba14ac50e4f318a3a28b2797cbd313e604f466b4f2d8b8a39f20b0c43b02c13ca635886b51b5518e6139844b0c713c9e1f484309e3f17143194f198b2e3c62751c13d20d135466a88ea29e3b3b841984f1b8c9a2f2c8d94f1989a2467a32fc64b0cbd320e64180229e2f08245d54f0ba3e624f277ec733232d0a5e32582969df715044ca40b18ba602c24bec3fd12f93be620485028b97172c5704eeb8c9a0a5a774c2b924553b962a984fe9dc3086c11580329daf18f42474ed3873a2c5a767c0d905c13b0e1158334852f0a5c3fc87d70fd239841498ea6812f0ad404b48d38d6e234a760c6cd22c6398275bc7d704fa398475b84e69d7b191c3754d1f873e266a342c6c3061e1a12641c7c519050d961b28ebc92ef165c68f489d92ee22721c0c58307013ab645986f287030e0434a8eac92b716144ad4a6d94da2e12583cbab07422c1a75ec12f06653ade08382030669)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6a45ca4391994e0e645d5435d8b1236aa1a3c80b17110bce6c4858f1b610b4e6da8eaf1b8d056681d8159202605747b7415982b605647ad428193f628042988a0a84b70aec3b7425584b20f7a0ffc31b023a38620fdc6430bdd07860e98c3283a30ec4189813d0a5a07ea0e6c51f10a106ce1cd8b2a83530e64645414b838a16c207ec6451ed903064dc8f51075a0ec44e7400b81d20cf40604007892e034c238855903121d4c90e80ad0e4a11540038094800b1d247f28005001612b40a58fea80171d247f2860523c63cea002c6051e7600142228fe2800b1d247f283e90e923f948c78fe90e923f948ee91db1fb2479c25784a71fda3f9c3368087086217c400281e11fc100167f491dd23b63f6415b86051e76479c031800b036607443c7800506720cf48e980fd1fa9064e3038e34831b05ac0a6414b82963f7a0b4c28b05dd052e0b481af1fa903f60aa814a81cf0fa4048400b80161d247f2400b831a002c3068fd88017039c7ea802f001606bc3f98fea8017039c7ea80fd067a3f8412a818d0be2064c0d4833903663f7c00583d71fb9002e00584af1009002e12a91e7032606342f881ff1fb6039c7ea80fd067a3f8419c81cd03c2002c04183d1050107363368fec8017479c0f082f300163e243bb41a9859a0b4c7ee8fdb23ce07fa0c9c02f0922463a0c6c02f086103f60178431100a12b47f580e71faa12440d7845304aa129c7f3808700ca1db48f585f10c1a090c7ec40e781ce032408080ff005e181479d80fd087e3f9207ece3d1c761e32073c02f01ce1d248c78fe481cf096c7ec845303263f6c0f48491031a3f8403380fd1fae020c080825501ce06cc1a38fe5095a129c2578feb0ae23f9c7f681ab0ab218bc39a81cd0fa602b40d4835d07322e0a1a3c01b016e10fc21e8f3b1c5209e20d4c491005e006c22d845907c611b420d8fe2832700b4144418d81fa3f5c073802d068e064c90e818d096212ac24e8fea831b064c90e834708a603f47eb825b1fb2040407f802d1c7a38ec30885f10c1e3f9430481a904aa039c017839103fe063424d85570f123f9a308c02f068e114c07e8fd704b63f64033861101ce00b414485651fb516ce2ab85b2893b3f9c24e83910c11184674b84951fc9064e1a3845301fa3f5c0d4825b1fb2019c041810101fe095471e8e3b032612542498fe51fce183c2b1434788a60d1a304c2891fb50d1e7f6860904b63f6401783470bf210c47f246098be23fb41a3c0fd1fae06a412d8fd904aa00b41448fdb093207fa12dc347020203fc0168e3d1c76093412d8fe50687184430b86a484b7096c21f8f3a84ab0acc8ef8fed005a417412a86090499095682e82551fba0ae41a151dfa3be41767ec82b71fba0b0c7f082b320b905a60d88169068a3f828f2c499058e49920d9d1e503663f9406391e3888a478a8f4c01f04f1114e06b91e4836747a424a91db1fb218140d981b9036e3cec7eb8feb1fc2035c2868452a3d306d47ea51e781aa47963028f3a86870d0c7f051df8576477a12ac2551fbd478e3f28fe2a3bf09647ee425b84b63f7a8eecfdd04d63f7a7c9c0ff1f253fa624a849323ba3f92714c16d1fd137e62c18e288e9310fc21e84371e763fa42fa8fe2868f0d1c7ef434386863f7a0ffc08503fd0a063a48fd683c30adc03381d11bf207840f4828b05023f6a8eec6311fcd476e12e8fde82d306940b4460584de3f7a300c6050c013dee21b843f1f8525b67bd839712d9359629c853f1ac92ab655683971531476631f830123052c868e7839b073e2c8286ad0d5193a0e9460e4c1b983633ec1d28c949ecb3d945e783b118693d961d683a917713bb686a83ad07522eea557ceed14ee2a141d88aae9ddb3bb454183a515353d464dc8f6513f126e64dc89cc9b1f363c7a851d1979a0ec46195075872e2a22575d07515d5063e2bc818ea39f0e741d08399150947362c2848483db07b44e7839d134547264ed8399135d471650191c382222d5a8e0c1b5029946c60748488a33b02148ce4c7380ae1aa43558c72973f015c5cf49b9937226ea8d7c3a9075a2eda66ecbf518c60e946664c7198e2300c1d28cdca35b0074018841ca35704bc2c18b40a34f048c5a040db8c82036a8cfc3612379397e044808d1cbd036e2c0840f01b50b8606c82e09e673cf41cf8f32a33b0afc24451698c8a45a2814c157205139de3208e76a33702bc00c8278a33315cc2b75035817a40d28c9c031005e0c8275ac4cb0cfe3ad486f5191854a0ac28c4c2251ed5461e31f87de82f3160420781791c0925164a28e7e9c5b123c24583fd089638b22d3c45f0b4e15a263cc6df18f131963218c64a30708941555181880e39fa8bcc0e1009d3ace21f8eb2a2ef18643165175887e3caa0a1c0e9028545c60f18240a2db1f5c2f1516b873227528b3c39d13d1458e8f985daa2c3078c8afc2b7028d45761328e1aa2ab0934138514f835a3f22755c6a70d56359a5cfc6a90d561e925bccb79022228b2529ca5302222e7a51cceab1472290a464c5c90c9623228a3c37f15bd450e16f872e91a31aac468514186aa0d640e08f95029930166028dc48fc700743f1513d8732276289dc581081e13f289ccaa719fa09d461b51378d52207424186431ca53dce031806500d23dca777c6ab0dbe3bba792c58d1e4944762a285049dd3) (ReplayFast.packedGroup 6 0x442c23a90049f433e840d14e4d8b06382427f850509b613647d08e4ca3e3074c2a951ef8aa635ea742c583025e46746bd813f00ba3a128f6d0af08353936726841aa14b06ec8524fef9fde42927edc69f0d463f6a74ece9d00013f9e2668f0a800300047f343d580020f522d7c0010b5d3f8e0008fe289bf000426f4ee180023b827e3c0011f8d02c600080b08ea700043a944538002114a3e5c0010f9541be000906e9b7f00046df4ee980023ba27e8c0011fa139460008e509ee300047b84f8580023e1220ac00108292106000884092cb00044b24479800211e24a1c001128536ce0008db28fff00043ff516f800245ba065c001019500ce0008032a2a300048a84f0b8b861afc78551e784e60b7c47e51e38cfe139a5d1c6450fbd22562038ba30cf619f444a85da9b8b232c6e251df8a72476a8eec64501460aba8a1c70d228619ba8edc8cb0f213e2e0cf83369e3b000478e4ee3881238a2182c00102563e2a17cc0010146116c17c83050b0a068c2d780fd08be3b8c8eac02d1f413e4e7c9814c8cbf172432f51d387b60d4a74bc52d1d2d08ce11982b0a38f445485e85f92241426626689ce9fdb426419a4d2d825e3fb4696519d825e34b435184fea31318f470e438b880a170c1c5515b825e437a873c64b1c2942663518502a12b190c468505d844a34b282dc12f1af52f2e359864b1795116e051845a9cc71ec42e18e62a0b3416c834503b825e437c3518332a053170c26686bf080a458a80bc5c3084e176c46784f4a02718fc70e4e4d80b6393241bc58f106d402e12991769ff712ec2608c4e9fdb1a8c86f4d7b8b0614125bec64b0c6516be04585ae96af10045ab47db9af61f6c5be4feb81a603647fd4fe987322a227efc0e91fbd300e35a8c029fcf45442814fe5a4320ab27f1c6df0d4a137e26f84dd00651f061fb87c09fc3193489a4fdf835a46727a1c1b90b7d129e13e84a6851b1b3c40487e917960a3431a48c98d6623226f6c5410a5228aa600d0291f510efe0ab83be97e7147c7a143d5811a0f52571cd15080a34da3edc7db172918ce2378632957f454c8ad87e09373471c5718db890d314d44dc4293852621a44e5851f137d21a6290853918010a4e4de8be90a5a2fca147c869051e0a4c84a4003a242427c88a8003217926e64dc8abe8f7337b43dc4ee18d46136426d8ee11a593f76203885709cd39f62e18e7c9fb71f4c30c4fd9a2761a7c7024fd785c648fc9364e718a6239c27eac08905511e9e02e87a69f8f086411380329f7f0eb41d48b0a966f402c59b4f9ba1ce19b48834f958a72405a7c4ccf9072e32427b2c25924320aa260dcf6518351a3e34b868f0d3a1a8c0a44f8387624a0a7bdcb71073231a27b6c39918d92e1e1cc8b8698071adc3588c028f931aac3e44dc992aa37227b0c4c1097a34a27a8cdaf080634a2444c6bb11113bc624d8ef09beb15ec6fa4f3b82ee1e2a590c28b164106360da818c9df3160477c43bba40e0eea2d3c5730b4d3cc61bb9188918718f446146518606194209dc6cb02753c6631f8fc69ddf0c7c7ca4ee38c7e3d82231cee308c53a7e35a8884980b1aec78c48418b062102287c01b0a1d04ee358813a8edb283c79842918c62122a0a0c1a70281024e148809282d301940d6876c8007000c0b490068007078c00182c5087e3ec4068826d21d505a60f18003086e443457f8777058a080c11c8e9f223611f460290eb04e20364336816901493a7e0f180031dde1d7c03483e5087e3ec474f82a49ddf17e40408087083e401c88d861d086e4434751c05707d611f420d4e9fa31a059c8179069008a03a437c4c05887e09b47d842158d2a085227bc4f7087a3dea27bc4f7088611247df4ba78af6150c2df40b1825a047c0584ba3880e14c46024acf8dbe2b3a39cc7390da52e3e31f88d096eb0e9471f470996ea2e9c3848b8f0b1e2e8a74bc13d02bd2e9609e8ba49d0f1ad482c4e698c7a3bba5d2c3b106261e025d1cba517461c242608b8e974b18ac5d28ba70e122e3c29d87bd8f7a46ca71fc3131cdd37d62a184fe871737d432d415382a60e2c27f45458a8a342a71ec64511a12f2e5e586ce9c7710dc6f84dfd87fa3a7a419c24b106537ee2968ea28e13076c3844df7880e21446fac7c50bb537c62e185fa909f190c17f884e9bdb37b46f886531bed37b6326864f1bd91ee66fa8dfd0c9637ea1dfc08100c6033c3dc40d183c60a640688041077d38d66af8539145d354e2e18787104613d2507c529141d284e7348e87142614ac6a94e298b0213f270cc4f90fd5383e04291d49b8f03940ef4db1a3260fd216bc27105ae09326c4c1db0a992e261ba8b8586621a5c32c45e98bd21f525c1c3991531273e18992b0937314bc2918abc82c7019403181629017423484c833d209520165d48399194901c60388f9a8fd7016c414841c808700dc02080431f051f4e1fa918e8f9704ac08e80b08f1f016c40145f79c1e17dc73f478d8c9a3a9a3c4c63f1ddd1d4e6df823303f51d261fa84308e6b3da45e447258b1a1f2a340c9551bb5185e01882868c230ddc7b5460f8d7622cc44446098fae1dec34085dc8c0b18fc11387ea89cf101c2ed44c988221322255c38f00b20ee20afc6d302be1d1c40844a78cfa139a24ec225102d116e32282b088a7023c2548e3e87c731ec1cc8b8487af)) (q (ReplayFast.packedGroup 6 0x2a5200ac6d3100e1dfc5818f2f13e62f4c487890d1cb20d0408480150586029a1ffc3ff0b8e176a503cb9b162e2e5c55f8b4292172d6c59c8b0f157e2d72309c61303a61842347c24b06b246f407a920906a9184e308861303b62d1a309c6130d1e18441b98a070d96242c2a88aa9176219f430e922914fe0e6c6348dfb177129fe5688dfb14fd2ec65d9839b1762274c6fd8c5497672af453c8dfb131d2aa6554839b13be31b46fd8bbc9553266c5408dfb15a5281e30886cb025e46ac2c18fe909fe24860ed855292170d5c821814e8d1f184417f822508b61b2c3474611827e184428c8f3112161a8c685853503a1184609f89210a3e48f414d8611154a29d410186b71d812486798813e8cfb43e433e892083a349041cf9074827f04fc0e8851f0c26281c28c8f33204204bc7708858950b1714554413f83a2147c309813f140d184e364831704960d848de835506b204743094a07940e18745524415a3561052503ca070d9a201c3bf880914ea251476085c507fa080c6968bb3150a0e6c6168aa9185d2a165448aa121322a125d9ca07128a0ff476082031a5a171436688070efe202453a839f072e2a245458aa9899a414c75b451f8a3e2aa41cd8c388a3f0e7c1cb8a9483a318840e8413f8d96146409f8f41072e2ecc28f853913a92ece4e9852d18a9281e35a86b716060e5c5d942939a0619f435a86b712422fa20e8c49d044a1874503829303a20c6618c8bf384d6116a149cbf305263ce20e8cc030d9a201c8ac81d1192a340e36688090fae25147328f2d19ba0e5c65541d198061b34403877f101209f40e88d031cca2cec6cd4d039b0239bc5f74a07893a300c112861d1ef241748d58d2d116e0ff4367880722b2281c4938c959f12306c90087211929281e68184bd03a3352c5038d25189a07445f14d03993e0e5c68142938d9638d41498e0b1e8128a62a0852914511a3e1b982ff0c3a450c20b81db0aaa1a3a18cc225123a0c6492342f785620bdc1575247a3ba116c17bc2f7051122de351832b248d1a3e43e812b0d1e183412f84f68d1f24741128271054a09e445b80b50d1d492e87b866d227d48fe3448fed101d009601281469ec7101420189fa9d873b8477c821a99bb10142018c40953b48fc54e405f8142017a401ccdd1ec60eb41cb8bb08f1f1ab43c78ec3100539be7378a18845708ac02d8336a4931a8c923cef9099147ce26a84d2953f46ac8f944c9863204c42648f8495132a7c5448abd16ea263a737cc5d1ab20ec471f4683827a1a0c737522d9ab204f450c5201983648027f4c3730d46136c26c8f1c94c32d9c1cc8c5e928f251c530839b1649251e1d08fe8922f48b44a38916a48b0e7458e520da41a1b2c1c2839d16e239161788dfa9113364451d8ce916ea32022e6c64d1111134e3bf813d1cde0d040f182c3028e1d7c37c85cd09a61bf255fc64d157d08d63848b451c8a2e82111c12f1a5a437c11a82228adb15b43844bf397e6356c29c8a2a9bc319346f0415ba0c2056c7d45215a42a3362880cb71073a334a7ffd0ff086e43f2003d101220a41fc0038ffea44f20545a250d587320e7461b4605813e1812776ceed21a92a9e9138aa68e9f04444e642f385e616343a7522993b60e6c4cb4d659aca48a28f9c12f23e53f361cd8c3292d73f344b5522ba4560e6c65ec39914b10c1665e83a518a5086e921822b04360c12434c39f10d1490e198833702563e12182c3051f0a0cca8e7ca91240d29d68e7839f072e29d28e7cbad073629da56bd1cf16422b5c52e5241953e0e6c616523f873630aa633cc670a5a27628b7c407197943263c990c88447088c8a850158b0604bc80a919d09fe136c8b7523d845a1842809cb1d177f0e645df4a83a026476492480088b630e8454141bf837e16c261dcc3b072e0e7c54b4c3b95560e6c61d52398f2e0f3a915cb0b074229d2552caa5073e48aa91bc39f14fd48d62008d3e95230e641d08a909da73b4c5e7523389b608722a2c545129d48c626f8568a19329ac1cd8b2e8f270e841cc8a92845f08bc368ca6f07362cca117c3a121910876117821d00650ca6368880904fa1dec3c983288467190c11940ab81560022917c22d102d47fe59691fea45b0e7448b4aa7954e0e6c61b522b873630d264ac397192948a651d853114291f1664a839719f517863e285e0a44f0e5c1cf8a92a44b0e745d04e13873a2dca2b9c5730dd50eee0598e12815702ac1dd5223809a140a909c39f151d0d1618b8345029a03d419941318262484a87ad0f509fd3cfe29a8f3e9c6b38d428f852d143d24ce26b8932a4430e646174ef38b2e3bca90fc35f21113a1e2c78e86a43b0e644f047f18fe22d9a90bd217073a0e5c599521b8732321a90bcc3b07322d2290ac39d16ed484e0908032a4230e6464a520d935e0e744f7520987860532499c6ab0dbe24cc3e34b2d873a0e5c5965207965a0e6c53451ffa3fe30d2902c20308b5480667b872119f547fe1cc8b42a3fb0e8c75651f987323242862d0c520d147de8d58ee0827f04bc8d58ee1027d47d631e8efe8f0304f43c051f39dc213fa8a1c12f2285442e17f86ef0c29393672680a32215450e1b9887c9fdb19348a141fd83fa0a1a753c2751d4d08c62818fed09b61364118821f0065442e2c18e0909fe136c7d05001a21611c42379000a217) (q (ReplayFast.packedGroup 6 0x9bc7c3410b96061b3440487d71d02334c3658385167a189c1d08a631541042600a8b030d9a201c3db880f0e5a04244f489f1099a00362e4800d084e17fc19d818a8213005458186cd100e202408486ad0d96154440887470f6e1dfc407872d04fa04f4722826b04ba0994137849f04220b44266818b00d2109c20f8b3b196a116c0b081070216043c19a8c3722721a8c1868697063638fc26981fd029e39ca0b0c16109d10b46662856719910846313813d0d9a201c3db88090fae08440c584271d0233d2108ccc3198a17144428653199904263658551070a39144f489f1134a133408440498b920124464864b1796079414680d905d63f4c108423b8d5a3d22118c39d163104368fb915a8213172436040498b92195c11d4015821200546e086cd101e1cb4086823105a2012418a8bc9082b159c3138bd4862b042411882d1002a3704366880f0e5a0434024839d1626159c3138b1c80933704366841500921724407872d10121f5c589889311222c5c52c84271d3e39841ff8205041617fc32b8b0b047a1d7c37c84d5062a4ac220ac5c90d960e146e086cd101e1cb440487e90fae1aac20a875310ee1f141ce88850ca62f6243bc3fd1e4e39fc5fc84271e12445403585528f8b1fa43eb8bf91cc23cb410180ed17b51d4e3f487d7162e398473f8f2d04060ff40768b0e882b37044838e611cfe3cb410183fd01da1d4a168c109021a2c6a118c109021a005458c839d17a104362c180151b821b34407872d10121f5c36591f7025e063c86f84ff07fa154c81f8e7f179e241c48692368213042400a8dc1021a293c56b86cd10121f5c8fb812f031e437c1fe8e7f19ea334c2e488850ca633ea086c10d02122b5a086c10d0462172408480151b821b3440487d723ee04bc0c790df07fa39fc7508e9f0ca61f12118c10d021200546e086cd122e20243eb91f7025e063c86f83fd1cfe2bba086c109002a370436688070efe21dc8fb812f21be0ff4503810d031f08b420a410d80262bc2084c583002a370436688090fae201c35586cb05a2293c1188385031e18fc18086270212172444a8427110a043432989f8912b334c7308f2d0406116c65641099b821b345a2810919e9063e36580151b821b341688a4f04620e1440387b7101e1cb44cd830f112a00342658a630ace109c26889f519ca04f428b85871eaa063c3cf8631029a4192531ccd914fe29da44ac0151b821b34407872d05a2293c365823121aa266a118c583101e1cb440487d7235604bc112890d046210541fe8e7f1129293e6e086cd100e1edc3bf89f31e5e335c67e84270d06145428b867f110a1bb468342d18b0600546e086cd100e1edc3bf880f0e5a20243eb86ab0d96293c531838514de18fc1808627155217241ce8ad1084e3a7c32989b7021b1edc3bf86cb027a145434184d105a23d240864ad196e22b449028e6095a32dc47968b5095530e7440a410d8aa604346fd4a6f94de1b2c00a8dc10d9a20243eb880f0e5a201c3bf87b7149e298c1c28aa9242a29fc5414aa9873a1724407872d0ace15b474f4a8394ee485253fc8c923ce2f2a53bc5c90d9a203c396864b047217ec25e8203045210dc6dd8d2094df1b2c00a8dc10d9a20243eb880f0e5a201c3bf87b7149e298c537839d136129be53780150d96370436688090fae203c39688070efe1edc5278a6316ea0e745974a6f8d9600546e086cd10121f5c407872d100e1dfc3db8a4f1c26298e8d591f7025e4174112890d21be21f420a83fd116e39fc5228a630ace109c6488a49074a1a0a531cd9d097a3482522ca451b322dd46464a4f8d96293c4868b308ddf0aac15885a30ddd24362c191f7025e24347724a4f802a37043668b31100e1dfc00a91ab23ee04bc82e822521be21f420a83fd116e281c0098d39097a378a503cda1149e2dd464b499b967a2d142b38b48921f298c2b38a6e921b18fc180857b078e2a0c33c42398b9223243258bcb04e617f416f82a904721bba483cc19182a305c2b38bf88ea72f943a98be0918310c41f984fc912b33d467c856719a51d4e3258e3a89931a8c26447378a622252049c0cf0125105620a8223a356088a37bd1ab2029197e2c1919c8c73136477c46138dc20bda068c2b701a1002e033800a854700dc15142bf81ba44da0f7c2bf03dd118e92784628b8f23043a945678d7e197a1a0ce512485083636988090682079a0afc613002a188430e815f0da620242f8820d06820e7466189ef2122334a1a0c1090da50836369880903cf0e7466389f32122335a0afc6b70da620243f487d70e12281c08bc5c51cfe398479690f907fa080c0768b4e821b0d5c7f74049873a0e8453b40158c3a005430986d30be201248ff8109873a2c0c40487e90fae201c2e28e7f1cc23cb44c0820d15ae0ff4101832501da4ac45e289e7195a241c8f940498da6159c084804923fd04260848b17135e3a5c5b841098da620243f487d70b8a39fc7308f2d07fa080c56b810901da2d4474b89a681db477431c88f88093041c40387b710121fa43eb84e10b8a39fc730898107fe0ff402490df09961bf40f380ed022e1cdc37b806500d21454450410988ee2c3a00ac61d0c261c2436988070efe20243eb85f1073a2c0c7978cf713e62f4c1ff830f0682057c0838327021a3ad40f58014814f266c5408ad316ea) (ReplayFast.packedGroup 6 0x88e8a5822285271324199424189ae316c05f423984060ff46964223802a090411c82230c4e32c425e8cee8447160c20782231dce227211cc23919d109062c186ab002a1b2c14986270482103c32088490a890a4e00a86b70d9a20443a5823919a6197467d42418976130465c42398d6e1b3440487d70b061b2c2e28ec1124e3cb410183fd0a8a34b42658ad711a63b9c59c42138a5227f200ac6cb002a1464109876d0463160c54f4217935214c44d6421383da150400a420d947a12fc502420ba07646ac2068340840b04b408f8dbe83d711dc7e880fc83cf3cb45aa418b9e36177c6048ae082c335d473e8d1682bf323c6e28c4c827f15b43f08baa826f011c890410b953a0e5c1cf8a868213155478640a78272002204dcf2d195501262608d2e80830c0431f86ee802b005402080490136271c5fe9157101209f40538a75045a2fbc59d831917c5029e04d804117fa00545f789c722ae20242668c1711962f8c53a80a30c8a1f4481f8c0e8137010404d8e930136012409f8dc100821b3440387b7002a2b140538d1f1b821b3440387b70efe04f40c58427140d029e09f8f2f19fa109c0c5409b8082026c66b839718d9026e00a8041009204fc6e086cd100e1dfc04d822d0c86042c3658551014e27cc1cb89de814f133414586cd100e1edc191813d03163914135826f04ba460c20a8f75209e417c82a82b703d6083c3aa920f084e051a04dc0150082012409f8dc10d9a201c3bf81090216026c6e086cd100e1dfc1cf80a681371b3404d8808821728646638d5916ea3172084c049027e010400a8137021236846cd84050025042600a8041009204fc09b8dc10d9a202413e81090cb6291a084c0150082012409f81370d9615446e086cd0212201c3bf880916ea04f408541379b821b3440387b70efe203c3968d6d143235646ba922d084e37c434185170dda3602085c2250216477422d841504d641a2085cc8f11963132084c8091b82331c04dccfd19ae33dc2e184cd139e30e2024c0410da62024384801503cd01060208a750092026c09f8dc10d9a203c39688090fd209f402080150c86189c084820d026e2ffc0858bfa826f08b459d813717e62f8209bc5c91d3e159c3298c2682172f2c6dc82df04e6460a024c049013604fc6e086cd101e1cb440487d7008200540af810b026e3a0491b41379b821b3440387b7101e1cb440487d7137a23144638be917d62fb453c8ec10b8a0ffc74f84270416081432b85ff047a1d7c37c84d5026e14520afcdc1120e43e4084410b844a09f43eb830102163a045fc8b3b08b62f7a085c63f17d6217c397409b808200543658049070a1b4c407870d01361874313810b062a4914369880f0e5a159c118410b8c3a370431385d90da6203c39682290c86042c5ff823917f5042e3658551213e0a2c377826d04b23ec485e803b03c6084c3aa920f0482411c2e486571d3d04265f48bed1b862fc204dc0490da620243eb8015008205847408b17138642445fc40418092042c020813f01360422006c4cd0d6e0032084d153101e1cb41cb839f021e30ec2b38a9281370124084810b008204fc04d86b722a6202413e83970fd2057a106c22d066e37f4712415f845a057c13581ff0c8608cc155809f04e6171c1fe919709ca19fc31a8c6b0c9631ba0afc3371c4a041c1fe87108137010409f810b18150106024815f0c3a042c8a9880f0e5a010448b839d073e243a020c0150d961544024838502be18742ec810b021208a484f828b0d960e148a9880904fa15441ce820d08da028c803804101361c0c10b420d8d960e1435b890b16762a0c5b9415f95ae042c365815f0c59042e313810b02121adc87c8aa48217042c180863f027e189c8ec8273021201248a988070efe20243f486b721f229142e4885f0c69042e00a80490c4e042435b86cb0aa243e490641098092454c407870d10121fa43eb86b7002a1b2c2a8820d027e0a4c0858109027a3914132826f04d6097431682ef158e0e7c19d8ac285df0c8c1458643230609cc1778415829e054401680c505110bbe827905f20aa3dd40f182b7041e03543aa8759241e1ddc0a388c905dd0a4e149801503a10a4e1068015044a0c0431386cb0aa218fc15882a5093e08ec22d9153100e1dfc1498d1309762222106c015041a217219dc5c921ce192c4428abc841b005402486cb070a0cec8a9880f0e5a1adc106861d04521fc41ce823916c9083619d80150d960e148a988090fd21f5c35b862d082a17c410681168677005402486270d960e1420a9153100e1dfc40487e90d6e0cec1768a89072e0e84592433b8d6e1b2c1c284150676251220ac6cb0aa228547228d5486770e5c66e431597fe2fec8738a7a85db3b042e2894505a3080c108c3fd01d905861ce8b10821f0e7c1cb8a8a8217356c6ab85c921ce23245e58abd04e60b7c11282ed2306343c3218b7d1cfe3552084ca171436172487388c91796263c13982df044a0bb48c189fb0c862df473f8a1480932c0c00a86cd10121f5c0248bc71d022f3c30e8bc916061b34407872d082a2f42024c0150d962c0c36688090aa21f5c0248611070a18740848e45197e3a04669410993d23a044f74049802a1b2c58186cd10121544407872d0fae042465f8cd51d021724669810b064608b43138cd90c9601242fd909f087e)))) (q (q (ReplayFast.packedGroup 6 0x3004830437d8dc61b7c37080091f4e16aa1bacf010aaa22dc19a43739492101450d4365888a449a105c20b0527111437b420b9f6e10fc892414b9e7a2b2429b899e826345e42a2405d82620dcc02e833703a645e2098d18d00bb0174149837503a604c46c491ab0a7a40ea098c1db0526074c1ba805d0a9a0d942c1812f20763de4105833321661f8c34e81311c3a075c3ce8fa11f3209840a583de852701740ed91f080bb01741ba81db03a6196434b8333025e284c3a18b890c4609841ef85ff0cad08ae57b8f74824346ac097829280bb197c1b986f90b0a01742f5840b1cee490a02ec05d0cbe0dcc0e981db09921be431684e504560df409087a50cad1be60e9837303b6132432f86ad0ada179c2f58337093e0dea2b6c703153e105a100c6411dfd04ae356811d02560cac3e9856d01920a14100465fa0b6074c3b686f880bb074c02e862b1241017637e865f00b91c0e2c18585082d197e1ba86590c4a1a4434b895b066604bc20b405d8dfa1c0c3138711025e197c02e84fe8e23189c37e81d30eda105c24f91888e071bf42c185850c4e105a37ec6fd03a624841ba903b1b111bf61b9903b03a6076c50987308df30dcc398405d8d36136402e87c908351bde21b8fb88d1f12f4260868f1a6904c6115808f07d604c2360c6c1147e12f450046398c723e32377c15720c9036e71480db22a104c67c281308d8312ec2608a0889932d1c264468f85a63d8426089768d0745246a684bb1bad19f686784372195195e88a843f1f6118e621f90b88c23016c20e45ff838a10ca2efd10520d60cf485f45c99afe10046a445a594ae2864523895d0b4916ae24785948adb0fd40fa87d28acf278c1cd899e85b70b6c91c446b85ae0f7a1ffc3ff0ae1119e233843708d515168c68336879f0f3c76f453d89f20a4e20482928993132429e852314591326520852b1b2d04862c08fe91c5213fc204812109923c7228bc1e301a2457a1aec64d0c963692169c35d05a5145635083fa826304c419944e5862e1b243474415882a443226acc5904ea2b02269c2751591132e582839b19490b4e6ca8dd90b2e0b4a1aeceaf06ba0b4a1e7ced5105d07160648dea829707140a580c9079d04de3dc8136882b3ec421d911487ff1ff41fd438590ae3b7218ac5c31fb90be644386ce85db310c2c48c4685a315f444588c31e86480a120c5410a52289211cc7d70fd239fc7468f1e8323135c12083eb0add05e622d91dd05920522093c191006503f635a89348137116c47e847701fa07c4837879f1061003604d800c802b0e64384400d802a00345fe8c0f0a4a1ad441b8c22802b026c00a411b81b605e4702811b024e36fa00ac239001a00547988a7484730b441768239001a2b5c18a8641070a0be45e44385873a189c1ff42f985f22f1a176c23905a2103c23b8ad685a30b44006853b06290b4611c800d0da620243f487d71da62b5c2e281e783ce39fa11cc2d105da08e218acbcd073a2c52168c00d05a22c341cc8bac8473003453a80151e6208e400682d1873a0e5c5854239801a2f145e78bcd17922c0c292840312890036006851f002a3cc411c800d16610abe8f190668473003400a8cd703aa00346768d070d6e149441b4089811a022415742358b8a249c0f3c2d11cc1074618a8397242504fe1cc8c2a821f203459f40ed8c861aa4567400d802a07540f3810f001a21a409f810f0a321bdc076413f83ce043c076800d002a075443485190d6e0e1432f82031c01043e0768015247a005400680ed027e3cc435b86cf100e20240e88aa5150a043a09fc01501da04fc105817f0ded079e00a8f3101d904fe00a86b701da04fc7988aa4827f251411c8ec081db079c076801503aa045e29d852916dd03b6076800d0c4e045c6a88abf1119045e00680ed022e079c313861d0d6e1b3c4039159027e29fc11a4117801a03b408b81e70c4e1adc367880904fa242c20a8abf16f62cec5b5441596ee2cec5b343ff8c820ffc53f861d09822e321ffcb9116ee2d9c17cc4cd1035045e04d81e701da003400a811705f2103c06d86cb024a253c0bc863924650be61cb8ffb1655045e31380eda3fe03b435b800d0d9e20241ce87e90fae045c56b40ed802a03b40ea85190d6e04942c1850507fa249c1c240ed81362b5c17c800d01da079c5c584c1172d079e1ce800c81db1adc76082030d9e20244a2839d07fa17143f487d701da079c79684c116b50e16294853b1b210be6006801515ae0e1428c86b705f2080c7608b2c870b049472642f98d6e1b3c4048397024a0be43eb839d165a3cb4591433b861a16aa18cc5c50bb625f437e42ef864e3982111c3b10bbd0036006809b83aa0052006c2231c061adc366880904fa00346608cd1167632c48cb83fd08ee0c52006c09b04460c6400686410c4e0bbc05187d1099a130466c42ef85de0052006c015013648f41118e0301360c6400692211679003635b86cd100e1edc407872d101209f459d800d0c3a32d218cc6270982332218acfcd15450bbe91e8ad685db48f400a409b8d6e088c70182ef05da1b34404827d0136330c6698b3b1965026e3eb867d01350bbe35b8e030d9a20246608cd119d213342e289cf18650bb670186cd100e20241768ad7154a07445428c2f07362a82176c6cd10121fa417680a30c8a330c66984cd0fa1) (ReplayFast.packedGroup 6 0xfa4306860720761db42a89059078e00346c78c21184a3f8461441218636053c01586230c3a1a8434b805d078e0104090887d066e099c129900b001a1e5c0df82931d861db42a890590d010a4e35686470ae506fe02e800d1b1e0cdc101887d0636053c00f802b078e01042bf91b712463b0c14983df0eda169450e8a4b190628da090c6230c3a01740978107078e15443b684ed2205042e04683c712ea223c480898312fe363c2f940418082086c02e90210a9e15e42c286e91cbe00640068121017a106431586230216095c1fc4121924a12ec4a9409d872e32ea020c121037e01741e3862b0c420a5c020800d0996161431e83f107d60fa4245809d0a2a099c7b5801687e30484265863d0062010402e81bf050e003414b86270c5618841e3903b09ca14842a28405239a0fc4892820b154e17e412f90c28a8b35fc6bc86531b09148689490e3096b101425a44cb80620484020805d037e0a1c00682970c4e18ac31083c709960fa420b8f7904ce14562698515154d147e64d8ca88a2b147c3298c3f1611134e897843f1f79132e00683c7207613943f0912921ba3e3c55386530a3d01063108040852f0174315885684033d7411f4121837e080401883f702420a5c02e83c703a2441a25acd7f09a631821fdc6610ee21de21fcc05d078e40ec10582671ed6153439a429780ba08040068d8f0c5200c41fb8121052d0fde1129246852f306c7768aaf18760a5c28f41218402187402e81bf001a0f1c3118d8f02420c2c1f488f92076359c2a5861709ca18bc89384051afd048602e81bf040200343118d8f078e1ab41fb812107d600248b486170996359c2a5862f098237521fbc6230ba6007c015803120760fdc1fd84df0a890fde31184610a8908060df820107d20fe41fb84b51e62089481d854d170912d60df820106160fa41fc805d07ee18a432383c700121ab43758acf02163e2c13385c903a330ec28f864b154d042e5578c3f07360e7c61d81d10a3e042c25a8c3087f30174311800d0d050a56401867b018214842f0420180ba0f1c14a8009037e1ab410083f70c520fe43818417025e21f475e43f9852a102c19883f90f61102e351851487f306fc10083f7207618a402e83c7081618621fbc05d001a0f1c6c7862d0f72063c91e8555004244d2100c6230ba6080430e84170ada094c7bc429587d640ec1fb8295123a0894798869d0d2e1d0c2a684f6852b0fac018805d078e0a1c1fc82950416099c7b58734852b40ec02e8aaf09ee09b413380a50ce20a521fcc3f90c52191c1f5903b089601741e386ad0a322b3c2ae86198cd2082a1fcc3eb07f206fc02e800d1b1e0f1c10087b9225e10dc894456d840218642b68697125a154a395cc1b10063bb433d80c10b86133435f886f1cd9157660d8803155e10141cd839f187e07442ae8c308ce33dac509466984ce3dac2a6440b9836200c33d838b1dd90b6668483971949080681d861d0402402c30c8f6b04be155427b42018d2e0cc42a5885c837f01741e382010616002416c85850a9e086c1f4903b23ea017400683f3078e011c31181be85b30804185805d078e102c10d8029011a00640138e5705b2153c37485791cbe0034334862312ea24fc492888f120239ac46b454fa34e2fda020c2251e620102205c201081612bc3118432881708041f4903b07e60c2c02e83c7001a06fe6c781bf0a890c2e04783f10435080602e83c706161cac00491f5105e01741e3872b00120c2c2c28e891dfe080400690370f2e363c2a783fd0906132c338892d02461a8c18d8fa11eaa161c260840a8ce301740ef454f8a9e24b409186a30d422d041fd821a8a9f40ec2a787d086170c2c3158670837f15e47aa856f096206fa2f0cc1b10063bb433d84cd0b8617842744669843607d405d8668874b322c67983a5182519c6417830a816b02d405b866686170174185872b101a00346c783c71ed648f400486ad0ce2206c38186ea90bb15b43d8480d86163dac02e8f31247a0f1c39580090d5a20343818ebc8617154c42e82310c4e105c39a42cf859e0c2a42ec5530462008442e90370a79217602e83c70ea6215e0068d8e8e571cac315882f8c46011a395c72b1ed6023c10d83eb0f62023c10d83eb2076152a40dc2670415203613383ce8cf719ec63847b184ce13da395c08f04361cac1f58735826213da395c08f04360fac81d854c8cf71cd41d88f69185d0d766d5835d1b5119866c186611b0117267de8445225115162a58d670b52151489944ed9836363c40185c9080a13b43d887330e562044366867b0bb51fc63f087f11ae117266c7853510050ffe35086a30c620ffc21844d5a24e43842e487e109aa1fc620084051a791f8620184051a351f4e4cc899d132e1f344d0479d808e1e720adc15b22051f4601091028f8b27244e289c30f9a2732317d13121c218bc89a45738dbe15ca3cfcd8f0f3b1ee4883475993ee0e5c4f147539f7610fc895436586ca3eea3a1c6ad0a7a0a9407180b50291143e287814e8e230314059830a8dfb3eec21d912a8df30c2c8aa46f7835e421a340c159139517de2d485f68b5716a42d5465f8c9637822ffcd930ad517de2a2911e8b570b4c88f454592aa1a046e485891b5914f60278279009a0cda0a4c14905511396579839b1925102e6088dd71baa376c2fb8dce87bf)) (q (ReplayFast.packedGroup 6 0x1c313822f05b20e641d08fcf097e2a1a16cc1b3097e08b2151c00715ad0a6e00482db052f0bfc09c429587422a52149c3a1046109d61cd8b28848b001c117423b83b60032102c58303f60814822423387322a32118c399152908b652f839b164506ce0d98a66844b2c5458e821b897e2c3a071c0e30561029e17f861d0c861aa43d185730b9e011c0534023897a3d8426080228417130425e8d348047008c68841ff8cf6109c77641f3884e2aca0e8ccaf12f632b20e3c2f30c9e0b4a0e0c535004506fe29c8dc482631e84098418f823a1132098c1f311bd04be361812e80e32ed45d7807102622ef20bccd331a3614cc505415f990e313c648873718bd056e62a91db188504ae0958c6682a7057c62e4131889e0912097c7b31c9104ae29f852513a9047677d805f8a7e14944c8402589be11844a081990e99001e02f8007062e0a6c8cf8817023a04ac02f8007093a0092095c6c704a63e92024c4bd0091048e35d86b91b3101f66ae84271af101060208de4804b0174091807d093a0092090c2ed188901f603e922f004904360de8b690ad501f6012805f2112043403e805d1e65043614d802481770fbc2eb407d804a0c5c02f829b00fa1b24125887906aa07041a2407d804a0c5c02f8331040601743c887d7154a24f455340719ece2eda02fc361004b017c313802480bf001c1bc805d10ae009402f805d078e001c038863f00f901c602e800706f201c203ec07d0475017e012800706f201740068d8f00be048c8ec827301760e5c5e08c9319521af42ea86210a3d02ee02e800706f200341bb87591b1e2f5c6868c3d19e20c4c3c08cda813b0e948d791d0804b01741e38025045a001c1bc800d1b1e02743dc8047031e01c40ff826b04de08cc22d8fbd013e171c20c83e9087e44ba04ec61d004901c6006812280bf34141cb8ca0804b001c1bc862d000e09bc02f86ad044a009419a86970d3a1a8c0bc800700ba0de4006809d097a0b62012c05f044a0094003812f17e6105a02fc025026215fc003837706f20174356826b04ca097402f8b41066a1a7403892491d7901c634b869d0d460f1c3568417001a07f46c7831b0d4615fc5a080bb00e2048205dc57f1682015c7d081cb03b2169c06582dd0c0e048202fc6ad065604bc30883ed07d610b430085510eda00341e386171b1e18bc7cb8b00804b0174003805f001a0894145810d0be20de4191826b04ba116c1e38d8f0fe23edc85190c321de083c0f182b70049017e09880bb00ba001c1bc826b04ca097435683350d461a7434b81fd001a363c1e3857f1682082c30382dd1d7a017c7c2842b1b6502ee003805d001a0de4086837704ba0f1c05d8d8f0f9615441c9832f017a182c095404380863fc401d8f4e8263001c1bc862d000e09bc003837900ba0ddc135826504ba04c40a980210aaa127c1e38eff001a363c86390f3214e3eec151900909060d920a9cd2d0462116c05d83748263001c135805d06f20ddc09880210aaa105c27b86070d061b4c40483c706ca200c60d88cb080a01ac9258d4e8263001c1bc83770aa608c2091c1bf155903ee0da8152817b02f407d86fc821714ac88a40bda24a3edc22091268177003405d80bd021504862a8876d0ea503ee22384391f7101ae03583b1075a30aa035cbaf07522f12020cc9304ea2bca003c05d00821ab400381d5078e01ac31e85a1108a15cc34e8009043618ac19983eb025e1544168409d813a3142035c041000e01ac116822503aa143c7fa805d0c560f1c0068d8f01f604bc81d8e850bea0f7c2b3406b80ba0f1c020857f0d5a001c00681d506623de4351869d0d2e01ac2d088650c5607f46c780fb882e15443b684d4800f01042bf800704362d04083801903aa46ac05e80af00ba00341e3812104ae14f40918629083a03ec10541239b1e0f1c3ce400780821ab414a8629000e13742b9812310fa0ccc323869708c219642dd8f548247017409082950c52001c0838123025e03ec01883c7026224741fb8417032a0ffc7ff4131852a18a402086ad000e15cc26e864708c206548cc40fb85260cec14b40078082075402082950c5200bc02e83c7024215fc0a7800710fa0cdc1998fa104061a8c34e830d054a37d407d82530c8e0a5c23f8483081610cc3fe80c7236e0f7c3e2907f038e177c2ac8a21146628d47f38a10800f01741e380410afe0a5409881210c52001c083812f0662080c14983930d5a056c3fe83f50daa16fa0adc041052a001c02e83c702620484314891d020e04bc198820305260e4c07d864704c200c4143804704a60b74017814f02b61f4c3e281d120b20e7c4f541d18c5204c41c9812f0daa1e3c105415b8056056c2dd8db308ba12ca003c041052a04c4097862900620484023805d078e0c34196800707ee076437c80c908660a5c0e884d2852f200c60d8eed205219ea003c041052a1a5c32c830d025e041c017814f0c520174090872b033a06542dd841700ba0f1c7ff830b120a418483f80ef000d0a56090804700ba00341e3879e8527200c60d8405052906fe1cd839f187904860908333025e24741988ce7125a143c02e83c70c46099c129876d0aa2416400683c71b1e056c4e541218082187431181d50242086c00c80af017a46ac29e918f0aa2107427b410b8cca042a090c623063601741e3814f0242) (q (ReplayFast.packedGroup 6 0xe645a5440b856e13ea204d147052e19143f343b59f26468c0a642558392095409343a58d92047412585810aa60cc41d29151006603d417641279ebe36f2050c1bb0bfd000626d84ef09e20002012c4d7039220d401285ff0812049a000c00101423e821d9c3b3076a41321ffc54323690fe68e98270862728bc50f838b14a9070e36386a703531a7c3519140823f06ec0e18312804b37e426b8575106a047c0198461004a15bc0d4848687ef10145a7432b899a0cac76e43f18d7e3a04467887e87df17a476e43dd86623dc4208812d0a090bb63f6841b0a0103d618f80f505d90e9600d90f50d463e921bcc2091e150cae19587dc86ef0ddc538839b16690dde1d08b8286ab163c6a943458a5e1ae4213858f21e10cae39984e8859f02d4167431d8bb2100c57143138aea0c2e26b85fe85db092c43c428180b208da13ac7510e11088e6f98dd10cba368a10bc09f0425081e1018219044e0c4c2f141fd9f8248641aa41ab84da099c22d419b84961b244198f572381060e0ce832a811b02347ea411d805a0c741238fa4819b43549134077801a004600381db033620240fe83fd0fae39fc008858500ee1aac08e8645014606ac0d18183019a1baa0d5c107035507f60088477023906ae32280a30e121fbc304411d80ee004436581db03a6075c08e863d0f921a3441a894f04f203c41ec83dd00121c747d3411d87a2076c0e9819b1012201c8ac87d7023a06ac4b58e6106ee081c0fe8223197907f686683771e2d06fe48c827883571c241d08ae9152a2b4c5408f83121106a62c28483129105860b086f7208105860d381ab20d501de00881db00ee074c32280a30c2a080c0cd81611011066e34486d30d9e1adc1bc41618fae3984384860907321b6462e415b9b6e123a03bc1db07a2074c03b815b02c225ac1178377040e088c915416183b6074c0ad80110c7a01dc2c286211b821b3440482390c7a21d20afc64d12d5056e3658aeb0742085c29c853f16c1054e13a8a6482731b2c7ca8280802304e4008815316b9004600881db0272056c0af84bf0022076c09c81a902b5057e1cc8ca682b72e5425f8baa82a70e64629413982721304008815316b60e646274153897604e609c815303b6056c08b85d90a3239342a081252279056e0ed815f061600440ed815f2436056c416415f83b60044344880722b2054c14583d1172222a4455818b0e11056e34488090fd21ac48384139827200440ed81d302b6058429f85310732274a0adc1610d1220242ec839902be12fc62089d12122056a0b0c2ed061504e600881db03a61ac409c81610a7e085a0b0c1fd0d6204e43448809097e39945a7415383b606cc25d81530742423a0a9c1530736297a09cc1bf16a90046008830902c21e2431f8b8f1f3e04e4004416192d6076c0b0922b0c4239e41cc8709073621ca0b0c68910121f5c0a983a1152a3cb45434153965612ec5914139827207143108fa28023076c0e986cb0aaa00842ec841702a618140eb82790c4224bc39884f704ca12bc008865082a7074c0ed819b0d960084344922b1012054c73c862102c1054e35885d902a6337449341618fae3994864865302c1066e0cd834486f314ec60942398c9208e2103c68910121f5c73085c50fd22a5c52d8e8f21ca081c76743778d1220243eb83a10e12171473086d1051b1ac4326828c86eb192443a41c1880a07021b2c7e321150d8620384ea823b04741d08c7e868b2e545b5873716b90cee2e18972866f280c2008a14866b10c41e741b39f9e06ca06dc40f01b506462ba819086631364771432f800e1b42196c0070f8d002e022800a8657094c7b2431b9cfe3b746f741fd83fa2d6a189c3fd00010c2e1cc8c4685db1a24404813b05b70e6462b413b8fae04ea157c85f1e4906fe5b081bf135907f65c8873716cd07ee326863283370e845768abb0e6e2b2a09dc407055d046620385e281db464c3be40998c3a008a044c64d1a8101c67e89230804707f4011800715ae190c84a80ed0b9e002492b87fa804707f436582db0c4e001c011802115ae03b490b813b12d9008e0fe82db0c4e01c40038ad70c8603b417686d31012022413e921700460ff42f781fb0d3e1a6435085d102320264632819b05ed0bb6365895685b7189c0ea81fd000e0bb4185896d000e07f490b813b03a312f4053413b82761b3c40391590c8607f4003884d1e36193416f82ab04e626e425e81d105b6348a185c0ed05d907ee32181fb0ba236fc04f82f685db07f415142dd872e2ce216dcc4b1de634aa16cc5290a8228ba14dc0c90f050a4e26b8df9032a17fa112cf2712ce12ca109c583003604b47d041fd84260bfc112407785261c2201ec6c900ee0a1401e81fd01923f6a109c071042608960ed82d88427190c15582b106ce074c152921904e1070e0e180be814f15041094071800e0bb4038800d0c4e0b6c053901305ba0e645d784bf176d029e31380a680e30bb4003829b0c4e0b6c07690130c3a08941cc807117750b7658784bf16290a6e00686a90afe189c16e82db0c861bac2e7829a85db001c11d82db001a0b74313861d109e09cc176830b119212f45ac839918950c2e38484bd07323132176c6b70d9e201c8ac82ed06160e645d587511cf10c2e64c8c7b190e329c3298f2485db1c241cc8c9e85bb03b416dc23b05b3) (ReplayFast.packedGroup 6 0x117c23b840f03ea056c8ea81a28387190c3548acf1229035606a8f5d01461aa48b4901106f906fe3dd91ca83530d9c56f41a58a5646fa0cdc4f91b6d053e0218f27086200bc0a7822a830713bc20e41618aae16a2096c12d22a1052617f8229091504de3d6864f15b60ecc4bc412781d212da090c069010e126c932411f856e411a058c0b121bd04367d78fb30ab23dda07ac1f1000e08da068c51b0b1e183a065c6311e4e1212050c3c70011024e2be863d047219e2038cf5d016a198c3334055948627041d689ec80a70f1c004844b072607fc32a404982ae41e2021c433086202dc8f4404182b206d40a6801b005e0404176841c807b00f43658553168e012485e80931f623c340308023067201c42f8804101ea02843f58ae500a64434021909f200e11d402a40a18aa6253c1d2870f07d2195a038c03d168e1b2c2a98049217a024c7868061004601c4020409386720a941368267200e43ac84f807d856e032a038c5531e1a018403888290862195a038c5530242253a020c6cb0aa62d1c8178859012615e4020404d94aa109c5174041808240441a94041836a028201ec04900460ce4068804d0be21b24311811d099242f42fb8f0d00c200f407a80410fd604cc5728053221a00d484f90070fe211b402a90971f6101568b880cf060e1d7a020c57921ea01c44a7403d8c4613242fb8e0900aa188431184c91e1a1b2408e868322d201f4886803d21b212d4020407d80a2422c3d28279206e000a02ac62309921b2408e8621205e3ec401c86231e1a42f419c868308da45a403e8055200e033c04a803d0e460d6c86c407d84e21c446e3404d81a20124011807d024e132431685f71e1a15e403083f3021a1fac88687f10c7a105402681be821b047c1a981370219049e068812280e3047c03891bb06a501f609184c90bee01f488a857907e5048e363865881a3154c31180490aa6070c01180d1024e013409141278a9a17d486f412384f202cc7c8812681a3008c024855301a215340918e19079d04de7c886628247160c363811d03861a9c86f90a506a61a4c1ac81b71dde2b9c8dd8e5b1ac23e64837827081a310cc06480c70796049a024c0d10d96154c5a3825f04b2092c12380230092048c3f5882908621052091c12d02423ba2024d0eb205e048c0248092824735ec090cf270cad0346068802302420c0431f81230c56154c264830121d618fc2fb824b026e15e430283f302921fac20a4149848e21047bf8fe4826f17dc024c57900910486068862b004622d203ece09205e01f4529842716f10346068824b0c5a1b1c74a80230492092c316812104be096412981370d8e1a9c123812d22a209240ce8148826f1b1c74a86c70d4e160c852813709ae37e40a48197032104de2d486c1156a1a3c169412384a24642090c25904a6116a024d0a520d201240d281ad201e440a068cad70047076c1b380d1000218a41e885530992008c152826d04ce1232011c367000218a409084c90aa618747d88123004617ac71c41238d52130a068c24b000218a435480d10aa21db4313812304a6130c011412386ce092c314813681a300040908629049603442bd86a904a60e3401140d18aa60cc4068412180020d9c230844c81ab0bfc114845a81a3094c01140cb81a2411a049c5a9223e28e43ed81110eca358c7be8d6880c31a540d44049a0d23ec419c8159205e018407487128003076c00083670aa6132402480930c5a17c4364824b023a0d9c85e83c107a20ce41ed90eb056e090c57f877701960a948bc848c819742f487582b71f6209c406a82eb05162f0c02a8ffc81270f0c1e0836707a20c240eb90eb0196024c7d882a522f2401c84f8f190ede478415a90d881271244875866b1e1a0f4406a809321b247841458b8f0c7e45a417a8417103a1c743ba910d200e446c9318472812703540318339010a0bec15a90ab217a1dd43b9842524c61d6c8348093034e401c0cb908480930d9c024887b0c5901261b3819a8003076c1b386c7023a18ac31191b50d4e153412a83a307820f0c00081c311a2160c0eb80cb004a011c7e083b506b20c7c0c1828b05fe10241388203044e0a9c090830b05260654038858702c218ac024820b072101262c191b50a3218ac3118049040e1f543ee91590e96235437a864d0445012602481230872372a0b0c7090732323c64b8c9f0f9a328a090cfeb008e12442d4894b044a05841e7856303d21f6c8008399024107a685f90db0542019c0f4418386ce46d42a6858303ae009410983f8804b09e400b9222800309541e183c1236a15341b386c7023a18ac31186a70692094c12c858303ae032c02381fd000210241548183013e3a72000c04711a2160c3a480250c8e16a400086a510aa12ca12ac36704a90af684a854a83d307a415e8e0e89971b7c2bb8ba2893b3f1c154448b88b60262208c4110e162cd223fc58f08710816207820488c3190c114884f2432442a091c123009301246ce4123824613046f441238b1e048a112c5a90449048e0918ead1b9a12f469741258afe0494207911c87e71ff42b1843107e615a222ec5631e4e4732227c6c707791136314837688731aec46a882310fd046e08d809886630cc47ec92332275084e3638933023a08dc02a8212885b193c6f340258b062b3c0128646885708244754411872e))))) (q (q (q (ReplayFast.packedGroup 6 0x20243f487d707a2171473f8e611302080c1c78051074202440fd84bf14850246425818b1419014604889b300a213044d6405180a2025404889b3136e150c07e89af0c4626c409986950ec226ac1fe90168267014404a8543235207b207ec09500a2150c04889b3107e0cc40a04051936e02444d989b500a226bc30e89b11356193c07e8708812b025404881411365025604889b3012a26d40288133135d02564d589a91e6a18a44d78405012a3bf43ee40958c5226bc4d48e810e11024631389af00a218ac4da40518d9601444d880910c4226ca048c091130a26dc38485c50d621a2491f8927101219143f481fb134d014638489b5012a26944db865300a102564db89b510ce20243f487090b8a1acc8b2820307a220f441c80950ca60a2c31a82730ca226cc09b89a2828312f44d3413382661b4c407870d02821c2432689b6828300bc4c28e15134a13040ed89ac826714a44d54115a2ce26a2089c5850c8a07a2080c007162503fe1898a4c819f00bc06a40a9819e2e440548f4a81df249c38440eb881a0872067c1db242d02a65d5868910121fa43eb86b10e1202a45cb8235065d02a6344880f0e5a1ac43848b7710fe18745ce4095930a02461cd89a280a301444d140638d660be42fe40618062007c11b405ba0ae3ed2028c3a915b5012e00382db16c101163fb814d0202140201fc03f216e012c105403f80963e34054804507d2463c0488f271d8e3b2401f80ff02d60bc40308602807f011425690bf00963e3406b90c10922016c80f8039007e42ec04380ef20a206bc02890b105764aa2028c045095a42fc82881af00963e3406b90c1018e0324031803f2176021c02d901f01de014438b87010e7a479409390b506723882028c04b1f1a035c02d901f007203bc03c404b809642f4022809507d207d4028827902ce4144112805b203e03a401f90bb0926021c07780e704ce09b4860908d21620aec06c866d0b1609ec0d781ad215a42fc85a84ad12c9025685b804b01d501a61d0814a808b18e404a90b920a218e40228509217a012e0be82a502290116828804b0e7e0f2431c805b203e03a40778267211a011440c404b807e42ec85c905100960f9424d863900b6407c0748069010e03bc0a182690282453c19c90bf20f642d4133908d008a033c22b879b0df607944b190ac819f07d404587ff007e258c472404ba0a211b401f90bb217207d4238846f1fe642dc729819720f6012c06b8f8d0bea10f485e404b834e016c80f80e9217200fc85d804b0e7e48ec905812103120acc2ac90bf0372250c25890c105760b04858829d2159012e0d3805b203e42e40778fc90a1242f42fa8638807f044c85b820b007e3fcc06781f5009645ea089c113022b00fc7f9411380ae07d423e8e5307d63b2420c90951d4503ae22190bc819f044c85e409583ea06d40b3815c807f00fc02d901f012a03a482880cf03ea059c00b403f9f1a016c80f80d3007e03bc03c871924c605d204ac0eb217a0254089c43d0c6242e204ac0eb217a033c069805b203e00fc07790bb08e2025439187290e761c1408a84491f1a10f429790b922fe09b407390b10cda4302075c0d300b6407c01f80ef01d63e3408990bb0f522bea089c13301d717d4067c05b203e00fc07790b7088a12047c687230e76110c85e80cf04ce044c193908c819f016c80f80e901d607aa054c4492179016e103918d00b606540e581db20f605947c680cf00c602040c380a9092a124c10290b8830f3e34067871f02eb2bec85d81338c6218e2054c1a701de1cf4054875b0dba061c15983af06720f1485a405b842604cc85e805b216e46342238f8c80b705d485e805b087a42e20bac213026705d42a6405b8426016c1f484190f4a161473b81330426016c3d285e507d23b1c76480f90c1610c2099c21300b61e941f48341026605d411142138426088e11190bc844b141c3f990be844711248c68f8c82cb0594828421389f242dc0fa8f3b041711147c64207833a3fca0c6d1ef0aa9057613c801b029903be077815d0c7103be16580ee82bb03bc0aa82a51f1a057422290b682bb03bc0aa8ec71d92067480f815702ba414485e81b501fe054403086031e4d03be10390b701de031c3f28639040e42dc0aa81f5002d03be0c6820b20a23b1c0fa8155040e42dc10980171f1a055c80f8e31216a06b40328ff301a63b240ca837b20f603bc11190bf092e159485682c9053e0a12111c0d3010207d43fa90b9092a159485682c907aa114c86090bb058e497c57d4213a3f60d4a105c155036a05340138ec902a206ec0b281f5000e008c3e1418d840e42dc0aa81f51d8e3b2400b8f8d0c7209c422483e90f4e42f427784f9203e055c82880ff0319081e7f980d302aa07d423a8437088a42e47c6826704f209b4846801f21620a6417180910e4e430438382bb085d0636301843081ff03fc0c642058c6242ea0fac1f5016e08143f290b6840b11140708f8c83eb038431c41eba0f6108482841e9814638b20e1c6230c56451c023829682b7001c5b140d584520262037c51d1db100be314806f035600ba037c22917e500be01781d50b0a39dc0aa80a30516035410280f1057a359c03740d58bd611da017c0d5006200bc00f81ea81ab001c11480d5005a028c35486130985035605186430e9a035420985850386) (ReplayFast.packedGroup 6 0x356c6aa821307462b7c2158abc828318ac07f81070cb21a540ed81410fda050e02581430982360a0a1c4c108fe35f20a0c1db0c5603fc32c81070d2a188c0e981411c12140479384270b52445488b852b1471050602584c10976346208bc527028503fe27081410222045c311862903a603fa0a0c1170cb21a5c083833316f618a41c58b9a826b101480b411783b6196434b81070666045c09a81b90c5613045bb4135822e044431581d3144613045154117822e04d408881d309c218ac3148a3f06e60d1209ac1410cb21a5c0838333236a06e428d858f026a014409e8143a18a447a09ac58f0a3613340a08659020e1abc09a85130ed21f3c2dc4135826a0604756833d04be42f208bc6590d2e041c1998143022e06e20c8c58f1166393a0a1c11103a618a41c584c1147505060e1862b236a076c0a08bf10982012a0a0c1db0c56074c0e88191028646d408889bf028227020e8c1c30322188c8da8bed0222074c4e241c3820e220c32c41918c56196434b810706661a548da8b1d032237d43f6821b037106468da86590d2e041c1998b11236a188c32c869706662c64589838b031f18a458b41438cb21a5c0838333236a2c7c34a885903a61d3c5fa4141822246d408b81d31391045e32780d081b7001c05440a781b6075405340eb8396004a06dc0a703a6001c08b839d2295029e50780a701d6029c50785190286081c003818f00b23cdc11080db03a205020c7c519040e15ec355850509fe17b44244143814e0902075c0070a321b2c41d8c7f040e0e84114818e814f28a4075828b141e2d1c2bd80a70b8a01dc19c851905b21ac4344864d1d1e172c404880715b61f5c3f4831903620f4c0f790e481d7029c0758eeb05b103ae0758a0f014e2d1c2bd8519028614b44c98f451341050e56c86b10d121934404880715b62a2c3eb83870631029e5a385c50d96283c28c857b014e3ca436791651012201c3eb8319064a03de0038178814f03ac05389270d620b62053c51907fa0b4420180a681d7283c51481430a32399c704867507fa064407b82d90d62249c12080eb040d050e5148a0f0a32135c33a913b07fa0b6487d8240828337b43138240825f25c40a1855b025d04de23a8fd682670e74009412b897e004a06ace610e11024e04880930c562782049c093012b13040a6409383b60352048c09113b602544039159101e1c3440487e90fae024c4f089d513ca278c42189df0b8a19345708e610f1a19bc2ce859f051a07947a940938c4e27544f189e50d62024c0a6812b106d024e4ed89df0416025440487d70602024c79689d081ab001c0f6409593ca1a244f1409193c6001c02883a103da05244c4405f812241cc3eb805f00ee1a24730880f0406025431f80d506060e3c39780510c42194c09b40d5a0e61fa402f87d70d62025411a8e61040617142ed83fd03da34b406a873713a60e5c4f440d593a20e5c4f34095a0e61f5c02f8e61040601dc0a08989073201441c783971315017e0488141012a265c354863b159e070c02f4095812a035400391c881370e644ed4095800e01441cc802f13b5024610b800700a21a244039159044a3a3c25f8ae105be0e642c381330122026c5014091842e08940038689101e201c8ac8e8f0d62193437883d315c216dc04a8051073216d409980771fda19140484225800e088e90e8050812b27bc4238094842f001c028921d00a21a244039159097e17341cc8133005e27f202fc05f0f79082e0038132838716344c9839b13ad032e2be820b0c8a18ac10b80cb03861f7a065c57d0c8a188c06583c706de088a10bc20b228e085a111c44f0626088c4ee839713e1088e8b5864f084e08760239118842f0c8c0f6421382ca16f2105c9910416263c10987dd0e66196a109c4051dba188c4cc420b8c5626742a186231332082c10987d51dba0ff47148695073a46a44c542138e360cec4d0420b8c4626644c68403202e2682103cfd9013108162c7851b0b7107ee29a873883eb1c6c2fd41eb8e661a120dfc6df037d060e1f681828207040c19041e98b060f720bcc0a9175100ee01d92a8827304e40bc41e1899e21bc66541cb87320532009c1b91726069c5c886271716188400941b9834e18ac5c841a78e12069c25e8b54834f06cc5ca81a702262e2a0d3c61d171a19dc0d9884f0c5209cc4648b92830f085c8a841658b86207c41087d70ed63b7421b84f482bb0e2c0254013971a1b2c00983fd02ba11dc0d9415d96aa2e4c5ca86b1080603ba009c013172505360b28c89029a001c0ae8c33029206ca0b2c629029b001c595814d13b20e740f0414d800e2cac0a681b9000e2cac4b480071902069c644816506ce061c31e8adf19160e8c1ba8ada8373069c6448541000e32040c38b2b190e1b4c1d0880f151e19146458fed1909069e0c38007165632043158c871f9e32140898c8a830f061c6448c470c5612f4643418982223f720c3cc81188e100c64586b1124e32120bacedd0fae1fe43ea91590c9e16f43c38f59076e19ba0b2cb2b002205320aec007073a2caa0a6c39d1865052e32789788287257c72440978732025a0a0c3a1012d04de1cc89dc826701441d0898881fb0e7404bc00700a1025635886cd100e45642c888090fd21f5c730878d15c23c6c3908eeb098e07941c48593012d0246369880722b2)) (q (ReplayFast.packedGroup 6 0xe6443640f58742001c141403390121fa40c7898100660e840038708806704e40c780f510121f5c0c7803301031fa44c0818c80ff1b2c0964033825201fc0418087010212ac1af838f0772087c101893d0bba107c2e080332106066480240338d921ab407c87c1006503d62ec808301020214436839910c612ac1af838f077203d47fb819920f9063e003818f033e06320d3c6a9005e3d2446e81a5897e05320cfc06f010a23241d5418f800e050a0c0c0a70da501be0378180831b005447b4181800e0f3444d814f872e225a0a1c8ed073222ba09cc8db0732001c44d4129810e020404286df05ce04e472581291ca904e60cb82e680df076c0374129906206fa037c14f025204e400380d10a32020c0378181031a214c26885890abe1efc3b491bf028506360c680870106063c8a685611271063e3df87690732188c20f88e309a216240d2418d8106014445184d10b12157c3df8769034a107c30f84c1117101be0378181914a0e64473406f81a2151c0378399031d01be0c087bf0ed21ebc451889f09a2162447a806f031a22ba0c7c1810f7e1da43d788e111c6133c2c488f500de23b40c6c61b083d0606041808712de4534494414f92a2001c0e581b88287188c20f4139800e04e2094c007025204e645d839911fd04a6003827f20ed045e6178399000e2cf205dc007169d0296003867280c30e6c64e4045800e0184052804500220a2c90f81b301760e8414584bb045902ee02280110d12201c8ac83a1014a0a2c90f81b301760e6c5948f250e123bac3298b330c42432205dc04500220e84052921f1cd202a47758708814b0a2c00380a5074206cc1cd89471d0e2c9a052c00700c30a2c4b54045800e2c82020c30907a219ac0aa862b0c4e029403080bb0672076c43d80411ace15540ac90eb1f620d2c1a68351007e09c417d90d903e207f2020c1db01e205540118553008202e402281588177055431580a500c203c431086270612076c17881590aaa06343e48b8f0fc60d9423540618176076c0cf806102131aac08440618c4e03c431083090dd618f431f806108d600c43f1833480c301841b283348177045c05d887a822f1aac0ed81099ace042205dc0f10c4e02ec0cf86eb0c7e0a040148022817706740cf830904e20d241a780f10c42189c1e891a50176076c6b38555200e427c875825b224102ee12380f1022e02ec2798749079d02ee35280bb09f9045e07884f909e21a9409483ce814b055415280e1002e02942c28ed6814b099c0aa82a51e32038413c801d050e007c00b81390c56097c232918d054a3c648cd830907a2076c0c68117014904e60aa862b04ce0a9478c919b04be0c241e880c9016e0a1400b878b03b6063408b8021091904b60288399012104ae94082b082530fd40fc83430bad038e15280e304f1029605290010272123208bcd7b1d363aa409640d186fe0342085c4e70cfe0d8207fc06721a103463158007021646d4068818f0256042c8da80d1163e03fc58984c1034e109c25e8d53161e161c44540d182160344094805081a3042c07f80d10c4646d408b814316f5045e095814f030204f4095810b236a045c0ed81a6822f05542c78116830303fc085821307622c9a0a7c155021603fc0688623236a18a40a78b70828705540a7412b800e050c095810b01fe034431191b5163a01440a7c13d084e14ac0a7907906ae40f20a1c00702161c245d5812b01fe11fc09bc1dd002504ae085800716ed042e0ed862b0256196406880ff0216060409b8d5b0c52367420285c3061e1abc6ca81e10a5e0e846c68fdd15aa132c69341378c56042c09b80ff038607740a141c381fe06041879029025618ac3148de9026e079407f4181821618ac09580ff236a309c5ff8bf10c5230641f88c1e821718ac085812b0cb21a543b086750b520b4c0c081c3088611247e241378216196434a8e9b026e076c509413783b604ac315810b01a2196434a86230b5604dc0f6902e826f0eec3fe87b109ee09b412f82a50f16409c33e80052072407415b813683db15e43da41c38ec219d42d5410b8c56070c09580ff0c4618a47938d9d1bd2109c0858a4903cb07746e6847f1bc5070e09581c3236a18ac5df41c387fa0e8418780ff0b8604ac32c86af0732458c76e87d522b21dfc0e183a3067e07943158ca683cb0e8c09586590d5e1bcc285862b18dd070e09583230c562b7c8664181a31a140207fc1db0c4618ac07f8dd3098237ca07fc6230cb21abc07f81db0c560e840e581811b462be42c7852323fa2b7a0c0c0ff0257076c26081ca81ff076c00386230cb21a4407f8b6503022d642c1812b173a461c8644181800e06e431186590d22256c0a0c4c1173903fe31180ff000e2dca07fc007236a188c5d08b19099a03440ed81b90b1e23c43d587b703a6468402840d18cb21a5c3118107066603fc0a081c303022e845b2862b03b606e413a80d0830304a407f86590d22188c353818122d21e4a0c0c1c301fe188c0c08d15022228120c0c1c301fe188c0ed818103ca083452841e5822235dc0e8c4bf009506063128a13082e06040888d6b063a44320c0c4bb147904a60948658828303fc32c81070d2a188c0a088591aad050632c8697020e0ccc31180ff16e604440e98a2681ff18ac0a080ff0cb21a5c08383330d2a21645af8d5f0c52) (q (ReplayFast.packedGroup 6 0x76c0d04125824a013c1cc83a1097a2a1a092c1290489013e07380f5081e190404c8129000e04dc0928f491232013c13280f0826f00bc09a409981ea02640178129000e08ec09ac1b3098208ba096c577010d04a631380f580ee03d2090c0e712620cb207ac20b002203d4548812081eb04840ed801103a620ec0948399029a46cc403915901ea1304648412980224842090c01100ba0f444568b1717361adc0948b9702421b344039159042e0a2c0c5870882530174008920700ba00445cd8689100e4564094801301ea2e6a094c0e700ba00445cd8689100e1edc090863f162e07742b98051010e30145b841218a8214ec09b805081eb039c181863f055e2b3c043c087025a04a2043c12101ea076c043805d026a12f40a58db4826b12ec043412183a6021c0ed84bb1461021e0ed808701ea2184068408781ea0e042c181390c52188c1bf81d70c5605745d180f50702021c0a4818d008e021c02e8153024204d456e839b18ed04d60b287868243021c09a80f507020bc46c582f30c9623ac83682090241057634d8835010e16a402382790946071c2cd41499b5e04d463a8c0714662e946c3413981ea0e0409a8bdd188a34a44ff8d1d174a021a09ac0f5000e188c09a8b81073231da09ac0f50c56001c1f1813501ea18a4003808702722db46c3821307420e8c0d48acc8273021c09a80f50c52188c1b58007084e13040a4813907fe0e0480b893b007a3d44370845d1e11052609a84c10272076c0ae413981ea04d431481db1b5d04d607a812d0272338c3158ce5199e05240528629026a33820a4c12d01ea0dbc3158ce5089e130466f4143899a07ac17e41398c4603d2096c39d031d048653e8993027a2b32087d119105210c207ac007021e209c07a8812821f001c08780f5800e04e409681db028604e4003814901ea04820a4c00705fe0524009816f0406116c0b4416f800e050c0c088090fae03520b4c4bb16a505260a481430022060440487d7027205a410183991cc231e4041416985fe116c1cc814d097631120a4c007114e0e644744139828605240038138826b04d4043412194ca01145bf40ff800e2e6a073c0ff01ce10f42218f0704823c0a073c0e704de08cc073826f02fa3c3207fc26f01cf0484224812101fe08b43728679087a110c71380e71c4504860b7812101fe08b437281930cf1048621f8f2b0d561a9c2a585bb024203fc11686e50cf21a9c355819302fe08840b4917482ff04840b7c6a70d5638bc70d816982fe1542090c6e70a3216fc75540ff848608dc11686a90d0e1a9c35582471c22036415b81e51c46105c236823904e2383431681e30be2457c28b875f0ece2bfc8f58dff0eba1e545cf8c731c4e03fc7158495087a0f940908ef1085238bc2cc8e330aa21bfc0b78e1f02d2381a11cc24722b90796123915d048e10dc71386a90d4e18b43038e37093217c42218e2f0486036411b8e11045a1aac1388e0d0472079470381af1c6616ec8c24247848608dc35486ab088a10fc1238ecd1da2105c5cf87a701ce11b47238ea51db60aec3368fd6848f10fc222824704ca3c0c35587a71e0d091e12182b70892111411b822d0d521a9c35582710c5a091c7598eb11d720fa45cf80e70fea08e43088e431d7e3aec73a8e5d093206bc1df42478be210fc224844501ae1a9c3559161241e1c5c9568155048e1544791424782aa1a9c35582410aa23caa120c6ab0d52105c37386e50481090e1168e17045a111477a86e70d521aac372843f082e3bdc120cb9f052108de11b860d04820974110424184ba386a11cc6a70d5605bc2a842378d521a9c316422d845a08dc37286310dce08e41488b9f090908e635486ab082e09ac2228f02846f09ac11042338d4e4122116c26b04da386a112c2250ca6192c6f4422b9bba197c6ef4225885a378a110c43f1e0d008e0038022801f036400741a18342004a041c1d30105082e00391fe827f001c105839d027d086e7319196842f0044103c007239d072e003820716e5052e1bf804080c7193c2e183390302018c3d6814b11022b6c407811f0e5a2bfc27a849501b2072a106c6a3061a22f4281420b85ba2c8a103c39918d501860308afc83f73e441be4095800e07ec3158a97012a101452d8371012614dc088862315260cac54541fb880a07ec54c40ff8d161aa48bb4033806603fa0f8c033236100ee019803a831700cc0c54169806605a2005c033001507be01992a883db00cc82641e580663c520f0c0330911072e01984c4838700cc93241bf80660ba20dcc03323ad06862608f4a82130a940d080f1103a461c08441a799f645bc666419f88060fda0c7c007104d06360038a6c82eb076c009414f8a8603420a1cc7d000e2e1a09cc0f502a504b65bf839918e904a6003810e8237044419440f5874208ca04bc2290235021e00383468107001c0004081812e0242037c175006701bc003814f006501be1ce8033800e00cc0378689025900ce0198083010102161d087088103202400380810285020e0418007073201bc365862702f1020e31388fa806704e4019880900de00443c28087119a25844768083010a0e52043c06f002203d41458809010e0da43c28129000e020c0428893117e0e5444b4129873204a40d340878fd2021c0428637000e04b645f8399120503d607a800710c6) (ReplayFast.packedGroup 6 0x21a03ac575010d018e36f80868013002403b405f80be00240bc405f826e018a027c67b03fe200c2718c1a808318ac003800980c6002402f4021800e018a004c1db010a189c31f81d30102155401080090272013c20b8129060643dc02e804107a20a2c78c900d04c6093c7e190cb00ea102a000c00101d901de000880480c70004208405f80020dda027c0010fe101160008ca8805b0004628401580022a62008c0011942001c00a400f844a08aa006c4d7010d000600680cf00020a8a006c0770003003c0068001040d00360ed80010c4e001c09a4001801a013c0e98011000e003c053802d044e00044778399116100061b3800700023c3c8be80f0805b0d9c17f8007011a000437086910d3a0aac08e81fc80230d9c006809708c1003600880cf00ee00b4008828b008a003c1e882ff03b63594004800d0b0a116c0b482030da62024403881122b21d1c02f812502c635cc6b7818b1ad9017e01681db001e293451d805f148d00360ed800d00c6003c0a68c49097e3242031c399008900360168007001a0d9c020807e805b00440678045073a0e6400781d3186900460c0804507320044003802d073a0e840488063100e456404180eb10d6189c298818b045d004604886b10106189c02280070d12201c8ac83a1073a076c6a8885b10e20042048c00712d5020e022800f1521018e0038946808b011403180cf017d01160038045015213040094063800e003c0ad80ff00c6004c7438b7080ef003c1054063808a003c07f80070152003c384864d1d1e2b6c0ed83d316850116003800f008a189c0ed91fe808b01140e9800700a201041b3800c808b001c009800f0c4e056c07f8531236620443a58205220100b614a8708805302dc0fd401195c21c840518e8e801f003c2ec802900ee018c0c088090fae001c0088f2d109900a60088203030220243eb84030bc50046022802d001e176405d8011030220243eb877b0b06487c004802900c6080c2f18e61018603541fe891f0d920834048406385fe00240468082805300a405d818110121f5c022802d001e136426b84db05fe018c046818680c7080c7e38e61123d00a605d8011001e17640148062812302c4048408580122e3a031c0090105011603b818110121f5c13e8085008a018c08581cd0232477c083832701260d8c593406380c602ee016813e80c7021400381811012076c73d80ea808b02140228181100e456440487e9005a018c05d86b101b6037c1cb8cb90e420e243c640df872e32da06dc1811012101c09d800701dd02ee03180bb072e341a05dc063005a060440487d70bb239fc1cb81a680c700b40428063030220243eb80bb1cc24604101838f07322d7205dc18110121f5c06d8d4b04060462031c02d008a02140c088090fae02ec06d82030732035408c83b9020e003c10f84ab062e060440487d7040617742e0827d1a8e247c0318d410d92052c0438e7103b634c206dc38f002902ee042818110121f5c7404085810a00b462083990175028e15c81b103d90216022800714c219cc0ed81d0808b01140c0880904fa021404381c1014902160a9800e808b003c0c08809005a001c022820322da067c1cc8cdc808b0c0c31f82b106ce074c0ed8108805b01140168f6d030220243f485c5001e1f5c0f3402d8302202413e865b005a01143eb800f0146041c177839918ba021406d8df88147060440486b5008a1fa43eb800f0c120e6411a8084805b01141cc800f0302202402280df0b02191405180f71f42123c01683fd05ee080c8b640f7814616043eb8645020e182424783fd1cfe021206fc181101209f404381c10fd21f5c0078c5d18c61ac411a40db87fa45b2042c20308b60bfc4884045800e060440487d701aa080c3f48709001e17141088e7e801f003c022800704621c22022c007010a003e1518011030220243eb8e6104060e3c00780bf008a036c539400f854600440c088090fae3984101838f001e0d9c02080bf008a074c02f8994817f076c151400f817e003c00390cc801f003c1cc80de81c715a404340df854602fc0c088090fd21f5c1e88a9b152a39843c682e11d1d036e1cc8a9a801f0a8c0088367000e02fc539806314d6092c01f8a5b0e1200440c088090fd20ce41e8878d001e3a3a05fc3a1017e036c003815f0e11036e1d080da817f0e8436580f70546001c0c0880f0e1a19bc06c880907421fa43eb83d10e12035475390d2813f02fc0434067867201ac182400983a6037c37082ff0562027c07180df0dc20bfc15592190562116c145845101e210d403382b70dbe0f441ec819700120e9c2ca8e9101b23c840b740df84ce03c436f822907b200248ca80df1d46119a06fc2ff00121b7c370812b055a037c41880c920de11dc2ca416f892206e20b4c63d013103b6649839901d9054e31f815281db001c5cc40e781ce03b20b2c0e723d904c6073813082bb039c6d8415381ce2b3a0a5c0e71fc5052607390ae8273039c8b4412981ce207207cc0e701f1046e07381f881eb039c720409981ce1baa048c0e70d4901a600380ea801b013c04c800701ea1b2c0068f3f045201a2006c04f0132080c00380f5001a08a44a380910d621adc2d8409187321b2c08d8090801b04a4003800d0d9605e409bc4c102e9049608884a70651013e07a80cf009e00340928129000e)))) (q (q (ReplayFast.packedGroup 6 0x41947d6825f2151008600a80cf2229004e2c180fa8017050400940038042055400a802902ce05c4136826704be002c875902f01b210cc83480150082000c88a87d903ee125488190591fbe4362005c43d002a00a412f803f004205c40b381550082002c3ec81f7005a05e486b9065097240b2016c0150865002e21e8443002a00a412f803f04ce09b4010817102ce01ec0cb8155008a03bc01680cf0f4a095c81590fd20c6426c1f0800a805b05e4161817920ca446481690e9067a06b424c81bc805300a47d88445087e44342d691148053110c224843d1f5616b47d6402383820d4a010c015008210cc010802300e2032c0e78a13005206dc0da819700d6093482c911f238e00b2014c1a7032e0bc40fc4023804200542198045000e048c17881d901de008c3f58017030a056406040218b06011401081bf018a3d0c2d986950d22021427e8195010203d449b4021832e077c0e780cb0b060054219804505e207ec01480e501c2093413884f70042037402c84f301c602bc0f490b31fa107ee0ef81cf0196160c2d7809f01ba005c3c5850481bb061406e803103ad03e638a80f883f303bc0228015000e00843f581f880430564060802083e318c43fe80e2837b03640f84179a1fe10f4881406b80d605e20c2c753089210f47dc40f781ee2cdc0a64179808a03bc011404b8a3a148c0254023804605e48958437224d05e6221843d224901ae02291ac80cf019c0358be681bb24ac2248eca806316242cb80d0805300c405b918f01c213dc00e80450836001c06e80290272073205ec045235a00c400e857f03f605e40bf81bd01de008c0c280bc83f700c42bf8015037a04a406180ef04de005402291ad03f3008c05e41ed800e07320dec8010b7d06a60d484050379013e256858304ae16b426c84fc8047008c0274029804600a2033c02300cd07ae01181fe83cf008c14d41e5804620aa065c0232035028601180a08003032c0004115804604520efc023202101c6011807080ab008c02a41dd889e0002029c02300a5048e091800083b7008c167409d804602720ebc0230cf501ae011806a83a7008c8ff41d18046485a0e6c02315ad07260119214838f008c8b941c180461fea0dfcba7000106f60118c1a8373008c77640c1804603020d9c023155d06c6011896c8353008c40141a78046424a0d2c0231f21068601181bc833f008c7ae419b88c600020cbce830001063e0118276831b008c8dd418b8a9200020c3c6d70001060636a800082ff1b1c00041798d8a00020bac02319d505be0118cfc822f008c08b4169804632e20b2c0231965058e0118cf882bf008c674415d8046077a0adc02313e9055e01189ec82a7008c4fc414f80462d120a6c0231699052e01189f0827f008c67f413b80462f4209bc023137504d60118bce8263008c5ea412b8db60002094c659000104960118a5c8243008c555411b80462f3208cc02319f5044e0118d00821b008c679410b8a8e0002084c5430001041e6cf858d1b21040e1c1800081ff008c10040f9804623ca07bc0231f7e3d32077c023078d033601180cc81db003c20283fa81d7120c09440dfa31a0f3a06dc19b1c32000436a85e501f102ce3fb80b30f15035612f803e81a3001c1eb40cf8b063c9c46040c5877a0002061c36f0001029601180a4817f101410d40b1a13611147c040a3a0621ff47454097880a0e1203ac6b90d76072a02ec3791499008e0e98022808b18a400040238002008c6c480d08047000406885830a8e075c011802504f207248129250805f444421b91188047000401180d1005e1b6c31186d5008a017402fc3cf02ba10c2011c00101a21b5436d80450c4600bc2a38023023a0064013802b1d320f3a02bc7fd079d0116000802f0b0603442a3869b0a06075c04b402f8002160c0688547005e1f7c36d81d7002e03c2017c0010c5600042f386231e4e034436a86db0dc2160c27c8b4109de0ff402e8547029e075c011801705e23dcc0178051008a01d417f825907b6015c02f80a31476130452440a3841226744cc806f1341017e4c382091385015e40589cd1386272447589c4808b000406885470dc2160c27c8b410046179c36a84ef00ba04841138e3d02c900be00080d10a8e1b6c370858309f22d0401182f103ae005c0a785e70c463c9c36a84ef00ba0114017805700be3d1c7ad8fad01a6125405180b10242086408181308147000407480d10daa1b6c101807507b60964600803f001606b4161833d084606fa03ac0a308d5017e00080d109f213bc07888d10b06068c15f8056808b3dbc022844520c501167b7802f8002034427c86231e4e02a2016c1cb181a163c60e40219f52440c220844721fe3c9c87e40158c460002008c00d00e9002606291b88003017c0048021002a076c1cc8001005e02fa000c399000200b4004802103b60692000c001002a0e6402280090226004205fc14d097e00b205dc43f088a40f43fa903881633e048258157203102a621f86ef2059015e2418ea300ae065c040841b02c20fa4053c10d087e445c84085592225017e003805e8147046c13840978f1603c2048cfb5222210ec88c401587420e6400a408d9ec60cda043c437088a40b40218f5a80eb01d40714085801a01d427f4009800e0022041c55708d102062b7808680ff15c404340778af2) (ReplayFast.packedGroup 6 0xc28c801f0042003c18d87dd0e66009c428835c804f35146a7864b1a95007e2029234803700640048045002a000c28c80470036007c2028021004e3c1409c802b0062170c329864f1bee369a018c1cb099a246c1ce816e8057012c3278088804f002c0ee802d082e008e07881388043002c0ee8f13222204e420b401f8012002c00a8047003201140ee80030316001c0078f130272105c888808d0802044469b8d212066109c087401b8016077400382751e2604e420b9111080a2d5a00cc00b0012077405240058006062c152826d04ce097c147803f004202cc0024009802a0022006c13903d9001600583392046001403e9018801300640208009003610fc00f8f27043a000c00c800900e60114085801b003e03cc20b91ad1e4e10fc006858702c204b40118035007200dc0c18fd10146400c0cc808080470064004800b0006011400d801f1e4e00340b084990216105c236843f20ca035c222804102aa0ce428c80790f321c5c840875700da444c22c845507ce003c48d83fa801b12640058003087e419406b810b02aa0ce488b81af004600343cc81ef21020b040f290d6801b03cc8d6843f00e6000c01a8039006e060c7e88e8b2006066400640238932035c21f815500160db487f8253058e00ec84e401f81ae1114005807302aa0f3c831843303261ff42489111221e079c0d7836d21fa094c163803b0161006e001816b0031002600180190216007c0b080090ffa018c01384a900363eb402b8faf008a105c2368ef1015a1ca40b5800300160114085841708da008c075825304b23d1c7c082e31f39006e00f818d000600640b6801b0015009e11f8002803f007c0208046804b079c3ec401f803e099c00f80191f663ed402282611f3a00940b58002803f002c001801902aa0ce400f826d1f023ed412c803f03c60b1411e8763231605ac00583391ede0d4c36e82cd03423dda00fc00b000600640aa8339003e3ed48769123214205b40bb906d2066049c3a291eb023e035200fc0450006006400f8fb31f3a05ac012c0410006006408581551ede00940768faa804b06bc03282bb094a002c19c8f271f5a14340a2923b01b2070a010c00b23c20d4a00fc01902fa000a00dc25f06d90066001854d004a00842ec800b02fe001c08e801b007a007c0458019004e00ac047919b1d32029a012c69b0dc603c407080248043011400580070036007c010803d1e2200c40834021815e02e40ae401f80061534005800700c6027c045803c8037002c0038161206a018c01e400b8006002c0b582f100150036053807e801701140038015001a007c020800b022e072c0e48f7b073a0e7c2028101114201ba005c01b001a010400f801500ea001c01081330042000c28c858f0016064421390f10a2210143a08c19104a2562005c007073a002a010c0030a320164010858f0322109c029816280b305d402c815e80a71014878401f814a010400f80030216003400a801b00a6016c08b814b02b6055c213835480b7007c001810b01f9014e00380030216472400fc0030216003400a801b000e067c07c8433003e386406f401f8006042c0cf843301fe02a4020807100a60a942fa8fff003e3fe2029cab507be1bb47da400d801a0e7402980150036000c28c800717362c7c02d805102162dac05f8b7a80b7001c5bd8155084e04f4832819f0865014e0068015000e4892006c117002a000c28c8007001a014c089814d0232054c18785c302160294202889880b3000c28c80be80a7146409d8137026a042c05f80a4801b006c006811b00821304098400d802a006c003813d022604340a68119061e170c097807702860294006842703e24192019c39d02a5006e0018109000e005400d805300663c9c02291ad082e04e484580eb0942017c02c805b04b2168c14781b280b7001c001818b008a006c00a80331e4e014c06d8109235a105c09c908b0942017c02c81d904e2063c06081b90152016a02fc1c508f20b5a02cd0ff087e3ea2019c0030302005400d8053000e017a00dc01b005b17d4001401f886e41948019117035a034c240849704be1c7c019803e803709b400d401d8006062c831910f0a1a00b200dc0ef0006062c152801b08ee121c8be91790c620074143828f03663ffa00dc00303160a948cd917d003a006c00f81ed0c0a127416a8289019200548c78465005e400402c804a80cf297c0888ab080b303bc0338f9a8097351c6a786531a8500a688c80ed2211008609f84c102e9000e0cb80150082011c0148003038a008402280150082110c0d480ed226900a60148003038a0164025843d221212bc256910f1ff216dc068404b804200a402c8003033e07140228015009605e421e84490f4a01ec035404b804200a402c804b03ad01ae7938fac80b3443400181c52206005479381eb222900a600181c50042031c05b80c9008a0054020800702521a440ea8151017a09340148059221a1fac20b80170272071c0824059800615fc05b85bf087a1124256802da212005c7d640298886000c01081c5008a06a48814021832e000c0e28021002a033c0f58178804300a401084490886005406785830006124405b91091f5a005c8c6826d04be05540b3902d09fe43a401f821520ca03a406c82b7038a07840d690fe805300842248015019e000c19c81c50026)) (q (ReplayFast.packedGroup 5 0x6400a80750b6a067c219800f0b1a3ab421e912c801b005400181d703721afc0028027001a042c00f80850a461c92006c01503720014013800303ae163c35f85b5000e067c06580c1039e149c3928063001e027c00881810b5e18c4073819b03d602d48a24005800e06c2001c015002e027408480cf03d606e4009857b0b7e3d0c00280850a0a16cc05b80030016075c060852b0052012405d4005802a033c011800d0009005e0778069021200542bd85bf009e0092001c003002d00a6213852b1f95009e003864f00820742012c0230309000e0bd8002804709bc001402184ca000a00fc173000500660958002801b4634006840f081a067400c8063010602aa00cc00d0b06179c04c400da31a0064006844b08f6236424f843d0ca900360cb80a1001a006200ec26b0005006e12e80028033000c8c68007126e067405581870e1e065c0a4400f810a065404f400b8206000a004c0c300050016001812b09ed000e020800b00120774001818b000e005402280190036003c20b801f003a20a4218802100461014884800503e62ae2002c00b008a077420b8005079d008e01080090016005400181dd000e062c00f801d105210c4022800f082e006c69f8d371a42059469d8ab70c9e109c17280050122076c8744021808a006c00f8019002a000c28c8007239e0c54864401f8036001c00f84bd045d007e00380030012062c00581dd008a0064007801f003600548e28021140a26345048a0d0d72193c0114021800e000c004818b001607740228019001e007c00d80150222019c5ae8b5916b601d4013401f811a101420091c2803b000c004800b008a07740078417002a062c043902a801f002c0048015001e097c016801f06a6009400e401f8006062c152857d016606ec0d1401d801600240ee80150006062c02180450052097c01f807306a606942dd802f086e17e400e81ca801f006400f8405008a0054023800f088a3ed200fc01b0032011400f80210742002c548839901290086010801b0032002c0228015000e00ac5358a69024a0fbc1d480948057008400a80750036011400390c9004f001c32791cf00473b742e187d50fae1c6c3fc85fb1c2a109c08b40218036091200fc01b000e2c1c00d80190012011400a80030316007c0ed81930042008c0888a55145e268404984cd06220172011c01500420114001851907422bf456c832b15e90086003814d174229cc5bd82e5084e43a200fc01b0032002402280150006062c003801f22223c9c70c911920660134088894d0299007e00d8015003e192c030401f800e244a00dc01b0356008a00dc009002a011c00d8019008a) (q (ReplayFast.packedGroup 3 0x114006801b0012002c20283a107de00042608054803b000c002800b02290016002804500220034088809703a5006e00681391521004e008800d002601140e94017873a0032009c003014a101476e87dd0e663b1400580328023002c00680050a6e00cc0028537008a002c04d80270d7210142e18edd0faa10f40fa400f8016088a006c015001a000c00781b100160024022804100a203dc29b8b6316ce110c1f7400f839a06c400480f70036006407790c70042429c0f1801d21e60adc0118fbb002a0104145820f0eaa483c0a38027008e44d2006c815029d00160528003801203bc00185b5001a002c0cf81cf000a) (ReplayFast.packedGroup 2 0x1c00a80cd000200640118011093e01040068003073a0e8409c8120800700340008041008a47e4001800500020044020800d0b86005c052818902d100160008041001d00060088041003217c40098027000a000400180450016105c0468047227d000600e8005002600640118011093e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34784 : (runProg 6 (evenMask 217) (s34784,get4 s34784 0) p34784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H2_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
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
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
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
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h40 h64 h78 h80 h84 h93 h100 h107 h116 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u104 := (R u40 Z2030 40)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s34784 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3835,(R Z6993 u28 28),(R u1 Z4 1)⟩,⟨Z859,Z4852,Z859,Z859⟩,⟨(R u36 Z1723 36),(R Z5479 u107 107),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u116 Z2640 116),Z5956,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4231,(R Z7355 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1070 u93 93),(R Z5218 u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1968,(R Z5566 u93 93),Z1968,Z1968⟩,⟨(R u57 Z2946 57),Z6200,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4416 u93 93),(R Z7735 u28 28),(R u65 Z428 65)⟩,⟨(R u84 Z1221 84),(R Z5308 u117 117),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2186,(R Z5646 u127 127),Z2186,Z2186⟩,⟨Z3322,(R Z6536 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z596,(R Z4727 u127 127),Z596,Z596⟩,⟨Z1439,Z5392,Z1439,Z1439⟩,⟨(R u126 Z2391 126),(R (R Z5785 u117 117) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3575,(R Z6796 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3883,Z7100,(R u65 Z25 65)⟩,⟨Z897,(R Z4868 u107 107),Z897,Z897⟩,⟨Z1765,(R Z5504 u117 117),Z1765,Z1765⟩,⟨(R u116 (R u84 Z2699 84) 116),Z5996,(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4277 u107 107),(R Z7530 u28 28),(R u78 Z291 78)⟩,⟨Z1108,(R Z5238 u107 107),Z1108,Z1108⟩,⟨(R u7 Z1995 7),(R (R Z5582 u93 93) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),Z6284,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z476,Z4542,(R Z7765 u28 28),Z476⟩,⟨(R Z1282 u93 93),(R Z5327 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2246,(R Z5719 u107 107),Z2246,Z2246⟩,⟨Z3373,Z6604,Z3373,Z3373⟩⟩,⟨⟨(R u80 (R u78 Z693 78) 80),(R Z4783 u127 127),(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5411 u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2423,(R (R Z5807 u107 107) u117 117),Z2423,Z2423⟩,⟨Z3672,Z6832,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3990,(R Z7178 u28 28),(R u1 Z41 1)⟩,⟨(R Z941 u20 20),Z4887,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u36 Z1827 36),(R Z5532 u93 93),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u126 Z2815 126),Z6040,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4316 u93 93),(R Z7596 u28 28),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),Z5271,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u40 (R u36 Z2047 36) 40),Z5610,(R u40 (R u36 Z2047 36) 40),(R u40 (R u36 Z2047 36) 40)⟩,⟨(R u57 Z3033 57),Z6400,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z515,(R Z4645 u127 127),Z7819,Z515⟩,⟨(R Z1365 u28 28),Z5345,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u36 Z2262 36),(R Z5743 u117 117),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3425,Z6718,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z748 71),Z4806,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1584,(R Z5429 u93 93),Z1584,Z1584⟩,⟨Z2507,(R Z5832 u117 117),Z2507,Z2507⟩,⟨Z3738,Z6857,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z88,(R Z4048 u127 127),(R Z7248 u28 28),Z88⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5198,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1902,(R Z5549 u93 93),Z1902,Z1902⟩,⟨(R (R Z2873 u117 117) u127 127),Z6124,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4383 u93 93),Z7656,(R u80 (R u71 Z365 71) 80)⟩,⟨Z1184,Z5289,Z1184,Z1184⟩,⟨Z2136,Z5626,Z2136,Z2136⟩,⟨(R u126 Z3197 126),(R Z6456 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z570 u28 28),(R Z4691 u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u84 Z1422 84),Z5375,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5761,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3501,Z6742,Z3501,Z3501⟩⟩,⟨⟨Z811,(R Z4823 u93 93),Z811,Z811⟩,⟨Z1659,Z5459,Z1659,Z1659⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5856 u127 127),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3786,Z6892,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3859,Z7005,(R u1 Z10 1)⟩,⟨Z882,Z4856,Z882,Z882⟩,⟨Z1743,(R Z5484 u117 117),Z1743,Z1743⟩,⟨(R u116 Z2646 116),Z5964,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4243,Z7367,(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5225 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z1973 u104 104),(R Z5570 u93 93),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2950 121),Z6220,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z443,(R Z4434 u107 107),(R Z7741 u28 28),Z443⟩,⟨(R u84 Z1226 84),(R Z5312 u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2198,Z5650,Z2198,Z2198⟩,⟨Z3328,(R Z6544 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R Z621 u14 14),(R Z4770 u93 93),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u30 Z1449 30),(R Z5396 u127 127),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2402,(R Z5791 u107 107),Z2402,Z2402⟩,⟨Z3610,Z6806,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3915,(R Z7128 u28 28),(R u65 Z29 65)⟩,⟨(R u84 Z903 84),(R (R Z4872 u107 107) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1791,(R Z5508 u127 127),Z1791,Z1791⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6004,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z308 7),Z4285,Z7539,(R u7 Z308 7)⟩,⟨(R Z1123 u94 94),(R Z5243 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2018 71),(R (R Z5586 u93 93) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6356,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z482,(R Z4555 u107 107),Z7775,Z482⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5332 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u36 Z2250 36),Z5725,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3380,Z6632,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z719 7),Z4789,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1557,Z5415,Z1557,Z1557⟩,⟨(R (R Z2448 u107 107) u127 127),(R (R (R Z5813 u107 107) u117 117) u127 127),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3696,(R Z6839 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3998,Z7203,(R u1 Z45 1)⟩,⟨(R u84 Z948 84),Z4891,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u40 (R u36 Z1836 36) 40),(R Z5536 u93 93),(R u40 (R u36 Z1836 36) 40),(R u40 (R u36 Z1836 36) 40)⟩,⟨Z2825,Z6052,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z332 71),Z4340,Z7605,(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),Z5275,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u40 Z2054 40),Z5614,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R u121 Z3059 121),(R Z6412 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z522,Z4654,Z522,Z522⟩,⟨Z1378,Z5349,Z1378,Z1378⟩,⟨Z2287,(R Z5748 u117 117),Z2287,Z2287⟩,⟨Z3439,Z6723,Z3439,Z3439⟩⟩,⟨⟨(R u80 (R u78 Z787 78) 80),Z4810,(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5434 u107 107),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u57 Z2518 57),(R Z5837 u127 127),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3757,Z6863,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4196,(R Z7253 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1013 84),Z5202,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R Z1922 u117 117),(R (R Z5553 u93 93) u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6142,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4392 u93 93),(R Z7690 u28 28),(R u1 Z389 1)⟩,⟨Z1202,(R Z5294 u117 117),Z1202,Z1202⟩,⟨(R Z2160 u58 58),Z5632,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3207 126),Z6472,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u80 Z578 80),Z4699,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1426,Z5380,Z1426,Z1426⟩,⟨Z2342,(R Z5773 u127 127),Z2342,Z2342⟩,⟨Z3517,Z6750,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z823 1),Z4828,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),(R Z5464 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2599 116),(R Z5861 u127 127),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3803,Z6897,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,Z7031,(R u1 Z16 1)⟩,⟨(R Z886 u20 20),Z4860,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1756,Z5492,Z1756,Z1756⟩,⟨Z2655,Z5978,Z2655,Z2655⟩⟩,⟨⟨Z247,Z4253,(R Z7502 u28 28),Z247⟩,⟨Z1079,(R Z5229 u93 93),Z1079,Z1079⟩,⟨Z1977,(R Z5574 u93 93),Z1977,Z1977⟩,⟨(R u121 Z2954 121),Z6244,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z456,(R Z4456 u117 117),(R Z7747 u28 28),Z456⟩,⟨(R u57 Z1242 57),Z5317,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,Z5710,Z2210,Z2210⟩,⟨Z3337,(R Z6560 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z632 78),(R Z4775 u107 107),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1461,Z5400,Z1461,Z1461⟩,⟨Z2409,(R Z5796 u107 107),Z2409,Z2409⟩,⟨Z3645,Z6811,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3951,(R Z7134 u28 28),(R u65 Z33 65)⟩,⟨Z907,Z4876,Z907,Z907⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5513 u93 93),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2738,Z6016,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z319 71),Z4292,(R Z7578 u28 28),(R u71 Z319 71)⟩,⟨(R Z1128 u94 94),Z5258,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2023 71),Z5601,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3019 57),Z6370,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z486,(R Z4594 u107 107),Z7783,Z486⟩,⟨(R Z1336 u94 94),(R (R Z5336 u93 93) u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2254,(R Z5734 u117 117),Z2254,Z2254⟩,⟨Z3386,Z6664,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z725 7),Z4794,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1566,(R Z5421 u93 93),Z1566,Z1566⟩,⟨(R (R Z2452 u107 107) u127 127),Z5818,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3712,(R Z6844 u28 28),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4014 u107 107),(R Z7217 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z999 84),Z4895,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1885,(R Z5540 u93 93),Z1885,Z1885⟩,⟨Z2833,Z6068,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z337 7),(R Z4355 u117 117),Z7615,(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R Z5279 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R Z5618 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6422,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z544 u107 107),Z4667,(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1386,(R Z5364 u107 107),Z1386,Z1386⟩,⟨(R (R Z2292 u100 100) u107 107),(R Z5753 u107 107),(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3447,Z6728,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z794 80),(R Z4815 u93 93),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1606,Z5438,Z1606,Z1606⟩,⟨(R u121 Z2542 121),Z5844,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3762,Z6870,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4201,Z7262,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1017 84),Z5206,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u40 Z1928 40),(R (R (R Z5558 u93 93) u107 107) u127 127),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u116 Z2905 116),Z6168,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4403 u93 93),Z7698,(R u1 Z404 1)⟩,⟨Z1206,(R Z5299 u117 117),Z1206,Z1206⟩,⟨Z2166,Z5636,Z2166,Z2166⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6496 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z583 80),(R Z4710 u117 117),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1430,(R Z5384 u107 107),Z1430,Z1430⟩,⟨Z2347,Z5777,Z2347,Z2347⟩,⟨Z3524,Z6756,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z843 65),Z4833,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z5470,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2613,Z5866,Z2613,Z2613⟩,⟨Z3821,Z6955,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R Z7085 u28 28),(R u65 Z20 65)⟩,⟨(R u84 Z891 84),(R Z4864 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1760 u100 100),Z5496,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2665,Z5988,Z2665,Z2665⟩⟩,⟨⟨(R Z271 u14 14),(R Z4260 u93 93),(R Z7522 u28 28),(R Z271 u14 14)⟩,⟨Z1088,(R Z5233 u93 93),Z1088,Z1088⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5578 u93 93),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u121 Z2958 121),Z6260,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u78 Z467 78),Z4531,(R Z7753 u28 28),(R u78 Z467 78)⟩,⟨(R u121 Z1270 121),Z5322,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,Z5714,Z2242,Z2242⟩,⟨Z3352,Z6580,Z3352,Z3352⟩⟩,⟨⟨(R u78 Z683 78),Z4779,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5406,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2414,(R Z5802 u107 107),Z2414,Z2414⟩,⟨Z3663,Z6821,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3985,Z7148,(R u1 Z37 1)⟩,⟨Z917,(R Z4882 u127 127),Z917,Z917⟩,⟨(R u36 Z1820 36),(R (R Z5517 u93 93) u117 117),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6028,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z324 71),Z4303,(R Z7590 u28 28),(R u71 Z324 71)⟩,⟨(R u7 Z1137 7),Z5263,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u40 (R u36 Z2036 36) 40),Z5605,(R u40 (R u36 Z2036 36) 40),(R u40 (R u36 Z2036 36) 40)⟩,⟨(R u57 Z3029 57),Z6386,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z499,(R (R Z4619 u107 107) u127 127),Z7799,Z499⟩,⟨Z1341,Z5341,Z1341,Z1341⟩,⟨Z2258,(R Z5739 u117 117),Z2258,Z2258⟩,⟨Z3413,Z6708,Z3413,Z3413⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4799 u93 93),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1574,(R Z5425 u93 93),Z1574,Z1574⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),(R Z5824 u117 117),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3719,Z6849,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4031,Z7232,(R u65 Z69 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5193,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1895,(R Z5545 u93 93),Z1895,Z1895⟩,⟨Z2839,Z6100,Z2839,Z2839⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z4367 u127 127),(R Z7648 u28 28),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u71 Z1174 71),(R (R Z5284 u107 107) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2117 121),(R Z5622 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3107,Z6440,Z3107,Z3107⟩⟩,⟨⟨Z550,Z4675,Z550,Z550⟩,⟨Z1391,Z5368,Z1391,Z1391⟩,⟨Z2310,(R (R Z5757 u107 107) u117 117),Z2310,Z2310⟩,⟨Z3491,Z6737,Z3491,Z3491⟩⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R Z4819 u93 93),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨(R u80 Z1638 80),(R Z5442 u127 127),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2560,(R Z5851 u127 127),Z2560,Z2560⟩,⟨Z3778,Z6888,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4218 u107 107),Z7274,(R Z162 u20 20)⟩,⟨Z1044,Z5212,Z1044,Z1044⟩,⟨Z1955,(R (R Z5562 u93 93) u117 117),Z1955,Z1955⟩,⟨(R (R Z2928 u104 104) u128 128),Z6184,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4408 u93 93) u117 117),Z7714,(R u65 Z421 65)⟩,⟨Z1212,Z5304,Z1212,Z1212⟩,⟨Z2177,Z5640,Z2177,Z2177⟩,⟨Z3318,Z6508,Z3318,Z3318⟩⟩,⟨⟨Z588,(R (R Z4719 u117 117) u127 127),Z588,Z588⟩,⟨(R u84 Z1435 84),(R Z5388 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z5781,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3550,Z6771,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z851 65),(R Z4837 u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),(R Z5475 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2632,(R (R Z5870 u117 117) u127 127),Z2632,Z2632⟩,⟨Z3827,Z6978,Z3827,Z3827⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3840,(R Z6994 u28 28),(R u1 Z5 1)⟩,⟨Z864,Z4853,Z864,Z864⟩,⟨(R u36 Z1724 36),(R (R Z5480 u107 107) u127 127),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u116 Z2642 116),Z5958,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4235,(R Z7356 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5221 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1969,(R Z5567 u93 93),Z1969,Z1969⟩,⟨(R u57 Z2947 57),Z6204,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4419 u93 93) u127 127),(R Z7737 u28 28),(R u65 Z430 65)⟩,⟨Z1223,(R (R Z5309 u117 117) u127 127),Z1223,Z1223⟩,⟨Z2187,(R Z5647 u117 117),Z2187,Z2187⟩,⟨Z3324,(R Z6538 u28 28),Z3324,Z3324⟩⟩,⟨⟨Z599,(R Z4732 u127 127),Z599,Z599⟩,⟨(R u84 Z1440 84),(R Z5393 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z5787 u127 127),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3579,Z6798,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3884,(R Z7118 u28 28),(R u65 Z26 65)⟩,⟨Z899,(R Z4869 u107 107),Z899,Z899⟩,⟨(R u36 Z1767 36),(R (R Z5505 u117 117) u127 127),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z5998,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u78 Z293 78),(R Z4279 u107 107),Z7531,(R u78 Z293 78)⟩,⟨Z1112,Z5240,Z1112,Z1112⟩,⟨(R u7 Z1996 7),(R (R (R Z5583 u93 93) u117 117) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),Z6292,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4543,(R Z7767 u28 28),(R u78 Z478 78)⟩,⟨Z1288,(R Z5329 u93 93),Z1288,Z1288⟩,⟨(R u36 Z2247 36),(R Z5720 u107 107),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3375,Z6614,Z3375,Z3375⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R Z4785 u93 93),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1553,(R Z5412 u117 117),Z1553,Z1553⟩,⟨Z2425,(R Z5808 u107 107),Z2425,Z2425⟩,⟨Z3674,Z6833,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3993 u93 93),Z7179,(R u1 Z42 1)⟩,⟨(R Z942 u20 20),(R Z4888 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u40 (R u36 Z1829 36) 40),(R (R Z5533 u93 93) u107 107),(R u40 (R u36 Z1829 36) 40),(R u40 (R u36 Z1829 36) 40)⟩,⟨(R u126 Z2816 126),Z6046,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4328,Z7597,(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),Z5272,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u40 (R u36 Z2048 36) 40),Z5611,(R u40 (R u36 Z2048 36) 40),(R u40 (R u36 Z2048 36) 40)⟩,⟨(R u57 Z3034 57),Z6404,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z517,(R Z4646 u127 127),Z7827,Z517⟩,⟨Z1372,Z5346,Z1372,Z1372⟩,⟨Z2280,Z5744,Z2280,Z2280⟩,⟨Z3427,Z6719,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z749 71),Z4807,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1585,(R (R Z5430 u93 93) u127 127),Z1585,Z1585⟩,⟨(R u57 Z2509 57),(R Z5833 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3739,Z6859,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4191,(R Z7249 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1010 84),(R Z5199 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1919,(R (R Z5550 u93 93) u127 127),Z1919,Z1919⟩,⟨(R Z2874 u117 117),Z6128,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4387 u93 93) u107 107),Z7659,(R u71 Z366 71)⟩,⟨Z1196,Z5290,Z1196,Z1196⟩,⟨Z2151,Z5627,Z2151,Z2151⟩,⟨(R u126 Z3198 126),Z6460,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R Z4693 u117 117),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1423,Z5376,Z1423,Z1423⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5767 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3503,Z6744,Z3503,Z3503⟩⟩,⟨⟨(R u1 Z814 1),(R Z4824 u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1666 1),(R Z5460 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5857 u117 117),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3787,Z6893,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,Z7009,(R u1 Z13 1)⟩,⟨Z883,Z4857,Z883,Z883⟩,⟨Z1744,(R Z5487 u127 127),Z1744,Z1744⟩,⟨(R u116 Z2647 116),Z5968,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4246,Z7489,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R (R Z5226 u93 93) u107 107),Z1076,Z1076⟩,⟨(R Z1974 u104 104),(R (R Z5571 u93 93) u127 127),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2951 121),Z6224,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z444,Z4451,(R Z7742 u28 28),Z444⟩,⟨Z1232,(R Z5313 u93 93),Z1232,Z1232⟩,⟨Z2202,(R Z5651 u127 127),Z2202,Z2202⟩,⟨Z3331,(R Z6548 u28 28),Z3331,Z3331⟩⟩,⟨⟨(R Z623 u14 14),Z4771,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u30 Z1450 30),Z5397,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2403,(R (R Z5792 u107 107) u117 117),Z2403,Z2403⟩,⟨Z3613,Z6807,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3931,(R Z7129 u28 28),(R u65 Z30 65)⟩,⟨(R u84 Z904 84),(R Z4873 u107 107),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1803,(R Z5510 u93 93),Z1803,Z1803⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6006,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z314 7),Z4287,Z7548,(R u7 Z314 7)⟩,⟨(R Z1124 u94 94),Z5244,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2019 71),Z5598,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6360,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u78 Z483 78),Z4562,Z7778,(R u78 Z483 78)⟩,⟨Z1317,(R Z5333 u93 93),Z1317,Z1317⟩,⟨(R u36 Z2251 36),Z5727,(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3382,Z6638,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z720 7),(R Z4790 u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1559,(R Z5416 u127 127),Z1559,Z1559⟩,⟨(R Z2449 u107 107),(R (R Z5815 u107 107) u127 127),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3707,(R Z6840 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4005,(R Z7205 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z952 84),Z4892,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1871,(R Z5537 u93 93),Z1871,Z1871⟩,⟨Z2826,Z6056,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z333 71),Z4342,Z7608,(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),(R Z5276 u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2083,Z5615,Z2083,Z2083⟩,⟨Z3071,Z6416,Z3071,Z3071⟩⟩,⟨⟨Z540,Z4655,Z540,Z540⟩,⟨Z1379,Z5350,Z1379,Z1379⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R Z5749 u117 117) u127 127),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3441,Z6724,Z3441,Z3441⟩⟩,⟨⟨(R u80 (R u78 Z788 78) 80),Z4811,(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5435,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u57 Z2521 57),Z5838,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3758,Z6865,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4197 u93 93),(R Z7254 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5203,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1923 u117 117),(R (R Z5554 u93 93) u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2878,Z6144,Z2878,Z2878⟩⟩,⟨⟨(R u1 Z392 1),(R Z4396 u93 93),(R Z7693 u28 28),(R u1 Z392 1)⟩,⟨(R Z1203 u20 20),Z5296,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5633,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6480,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R u80 Z579 80),Z4703,(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1427,(R Z5381 u127 127),Z1427,Z1427⟩,⟨Z2344,Z5774,Z2344,Z2344⟩,⟨Z3519,Z6751,Z3519,Z3519⟩⟩,⟨⟨(R u1 Z825 1),(R Z4829 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),Z5467,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2602 116),(R Z5863 u117 117),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3805,Z6898,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,(R Z7043 u28 28),(R u1 Z17 1)⟩,⟨(R Z887 u20 20),Z4861,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1757,(R Z5493 u127 127),Z1757,Z1757⟩,⟨Z2656,Z5980,Z2656,Z2656⟩⟩,⟨⟨(R Z268 u14 14),Z4255,Z7508,(R Z268 u14 14)⟩,⟨(R u30 Z1081 30),(R Z5230 u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5575 u93 93),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u121 Z2955 121),Z6248,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4518 u107 107),(R Z7748 u28 28),(R Z461 u14 14)⟩,⟨(R u57 Z1248 57),(R Z5318 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2212,Z5711,Z2212,Z2212⟩,⟨Z3339,(R Z6568 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z651 u93 93),Z4776,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1464,Z5401,Z1464,Z1464⟩,⟨Z2411,(R Z5797 u107 107),Z2411,Z2411⟩,⟨Z3649,Z6814,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3959 u117 117),(R Z7136 u28 28),(R u65 Z34 65)⟩,⟨Z908,Z4877,Z908,Z908⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5514 u93 93),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6018,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z4295,Z7581,(R u71 Z320 71)⟩,⟨Z1129,(R Z5259 u107 107),Z1129,Z1129⟩,⟨(R Z2024 u104 104),Z5602,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3020 57),Z6374,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z490,(R Z4603 u107 107),Z7791,Z490⟩,⟨(R Z1337 u94 94),(R Z5337 u93 93),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2255,Z5736,Z2255,Z2255⟩,⟨Z3388,Z6672,Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4796,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1568,(R (R Z5422 u93 93) u107 107),Z1568,Z1568⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z5819 u117 117),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3713,(R Z6845 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4015 u107 107),Z7220,(R u65 Z66 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4896,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1888,(R (R Z5541 u93 93) u127 127),Z1888,Z1888⟩,⟨Z2836,Z6076,Z2836,Z2836⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z4356 u117 117),(R Z7633 u28 28),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u71 Z1169 71),(R (R Z5281 u107 107) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2097 57),(R Z5619 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6424,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),Z4668,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1388,Z5365,Z1388,Z1388⟩,⟨(R (R Z2293 u100 100) u107 107),(R Z5754 u107 107),(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3449,Z6731,Z3449,Z3449⟩⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R Z4816 u93 93),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨(R u30 Z1608 30),(R Z5439 u117 117),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u121 Z2547 121),(R Z5846 u127 127),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3763,Z6878,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z141,Z4203,Z7265,Z141⟩,⟨Z1023,(R Z5207 u127 127),Z1023,Z1023⟩,⟨Z1931,(R Z5559 u93 93),Z1931,Z1931⟩,⟨Z2908,Z6172,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4405 u93 93) u117 117),Z7701,(R u1 Z405 1)⟩,⟨(R Z1207 u20 20),Z5301,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2171,(R Z5637 u127 127),Z2171,Z2171⟩,⟨(R (R Z3234 u61 61) u64 64),Z6500,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z584 80),(R Z4711 u117 117),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨(R u84 Z1431 84),(R Z5385 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2377 126),(R Z5778 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3545,Z6757,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z845 65),(R Z4834 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),Z5471,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2625,(R Z5867 u127 127),Z2625,Z2625⟩,⟨Z3823,(R Z6961 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,Z7088,(R u65 Z21 65)⟩,⟨(R u84 Z892 84),Z4865,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1761 u100 100),(R Z5498 u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 Z2694 116),(R Z5990 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R Z272 u14 14),Z4263,(R Z7523 u28 28),(R Z272 u14 14)⟩,⟨Z1103,(R (R Z5234 u93 93) u127 127),Z1103,Z1103⟩,⟨(R u7 Z1990 7),(R Z5579 u93 93),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2959 121),Z6264,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z470,Z4534,(R Z7755 u28 28),Z470⟩,⟨(R u121 Z1271 121),(R Z5323 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2243,Z5715,Z2243,Z2243⟩,⟨Z3353,Z6592,Z3353,Z3353⟩⟩,⟨⟨(R u78 Z687 78),(R Z4780 u117 117),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5407 u127 127),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2415,(R (R Z5803 u107 107) u117 117),Z2415,Z2415⟩,⟨Z3665,Z6822,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3986,Z7152,(R u1 Z38 1)⟩,⟨Z935,Z4883,Z935,Z935⟩,⟨(R u36 Z1822 36),(R Z5518 u93 93),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 Z2809 126),Z6030,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4307,(R Z7591 u28 28),(R u71 Z325 71)⟩,⟨(R u7 Z1139 7),(R Z5267 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u40 (R u36 Z2041 36) 40),Z5606,(R u40 (R u36 Z2041 36) 40),(R u40 (R u36 Z2041 36) 40)⟩,⟨(R u57 Z3030 57),Z6390,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z500,Z4624,Z7800,Z500⟩,⟨Z1355,Z5342,Z1355,Z1355⟩,⟨(R u36 Z2259 36),Z5740,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3415,Z6713,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z742 71),Z4800,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1577,(R Z5426 u93 93),Z1577,Z1577⟩,⟨(R u80 Z2487 80),(R Z5828 u117 117),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3722,Z6852,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4034 u117 117),Z7235,(R u65 Z70 65)⟩,⟨(R u84 Z1004 84),(R Z5194 u93 93),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1897,(R Z5546 u93 93),Z1897,Z1897⟩,⟨Z2848,Z6108,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z361 71),(R Z4371 u93 93),(R Z7649 u28 28),(R u71 Z361 71)⟩,⟨(R u71 Z1175 71),Z5286,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2119 121),(R Z5623 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u116 Z3117 116),Z6446,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z555,(R Z4679 u117 117),Z555,Z555⟩,⟨Z1392,Z5370,Z1392,Z1392⟩,⟨Z2313,(R Z5758 u107 107),Z2313,Z2313⟩,⟨Z3495,(R Z6738 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R Z4820 u93 93),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨(R u80 Z1640 80),(R Z5455 u107 107),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5852 u127 127),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3780,Z6889,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4219 u107 107),(R Z7322 u28 28),(R u84 Z181 84)⟩,⟨Z1046,(R Z5213 u107 107),Z1046,Z1046⟩,⟨Z1956,(R Z5563 u93 93),Z1956,Z1956⟩,⟨(R u57 Z2939 57),Z6188,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4411 u93 93),Z7715,(R u65 Z422 65)⟩,⟨(R u84 Z1213 84),Z5305,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2180,(R Z5642 u127 127),Z2180,Z2180⟩,⟨Z3319,Z6512,Z3319,Z3319⟩⟩,⟨⟨(R u80 Z589 80),(R (R Z4720 u117 117) u127 127),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1436,(R (R Z5389 u107 107) u127 127),Z1436,Z1436⟩,⟨(R u126 Z2386 126),(R Z5782 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3564,Z6772,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z853 65),Z4849,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1706,(R Z5476 u107 107),Z1706,Z1706⟩,⟨(R Z2634 u52 52),(R (R Z5871 u117 117) u127 127),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3829,(R Z6982 u28 28),Z3829,Z3829⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R Z6995 u28 28),(R u1 Z6 1)⟩,⟨Z871,Z4854,Z871,Z871⟩,⟨(R u36 Z1726 36),Z5481,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u116 Z2644 116),Z5960,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4239 u117 117),(R Z7358 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5222 u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z1971 u104 104),(R (R Z5568 u93 93) u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6208,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z436,(R (R Z4420 u93 93) u127 127),(R Z7738 u28 28),Z436⟩,⟨Z1224,Z5310,Z1224,Z1224⟩,⟨Z2188,(R Z5648 u117 117),Z2188,Z2188⟩,⟨Z3325,(R Z6540 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z615,Z4768,Z615,Z615⟩,⟨Z1443,Z5394,Z1443,Z1443⟩,⟨(R u126 (R u78 Z2394 78) 126),(R Z5788 u127 127),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3591,Z6799,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3885,Z7121,(R u65 Z27 65)⟩,⟨(R u84 Z901 84),(R Z4870 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u36 Z1771 36),Z5506,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u116 Z2703 116),Z6000,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨Z296,Z4283,Z7532,Z296⟩,⟨Z1114,Z5241,Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R Z5584 u93 93),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2964 121),Z6350,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u78 Z479 78),Z4548,Z7769,(R u78 Z479 78)⟩,⟨(R u30 Z1293 30),(R Z5330 u93 93),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2248,(R (R Z5721 u107 107) u117 117),Z2248,Z2248⟩,⟨Z3376,Z6620,Z3376,Z3376⟩⟩,⟨⟨Z705,Z4786,Z705,Z705⟩,⟨Z1554,(R Z5413 u117 117),Z1554,Z1554⟩,⟨Z2426,(R (R Z5810 u107 107) u127 127),Z2426,Z2426⟩,⟨Z3677,Z6835,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3996 u93 93),Z7181,(R u1 Z43 1)⟩,⟨Z943,Z4889,Z943,Z943⟩,⟨(R u40 (R u36 Z1831 36) 40),(R Z5534 u93 93),(R u40 (R u36 Z1831 36) 40),(R u40 (R u36 Z1831 36) 40)⟩,⟨(R u126 Z2818 126),Z6048,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4329,Z7598,(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R Z5273 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u40 (R u36 Z2049 36) 40),Z5612,(R u40 (R u36 Z2049 36) 40),(R u40 (R u36 Z2049 36) 40)⟩,⟨(R u121 Z3046 121),Z6408,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z518,(R Z4648 u127 127),Z7831,Z518⟩,⟨Z1373,Z5347,Z1373,Z1373⟩,⟨Z2281,(R Z5746 u127 127),Z2281,Z2281⟩,⟨Z3428,Z6720,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z751 71),Z4808,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1600 u93 93),Z5432,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2512 57),(R (R Z5834 u117 117) u127 127),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3754,Z6860,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4192,(R Z7250 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5200,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1920 u117 117),(R (R Z5551 u93 93) u107 107),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6132 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4388 u93 93) u107 107),Z7660,(R u80 (R u71 Z368 71) 80)⟩,⟨Z1197,(R Z5291 u127 127),Z1197,Z1197⟩,⟨(R (R Z2157 u46 46) u58 58),Z5629,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u126 Z3204 126),Z6464,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u80 Z573 80),(R Z4695 u117 117),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1424,Z5377,Z1424,Z1424⟩,⟨Z2323,Z5768,Z2323,Z2323⟩,⟨Z3505,Z6745,Z3505,Z3505⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4825 u93 93) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1672 1),Z5461,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2589 116),(R Z5858 u117 117),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3789,Z6894,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,Z7012,(R u1 Z14 1)⟩,⟨Z884,(R Z4858 u127 127),Z884,Z884⟩,⟨Z1746,Z5489,Z1746,Z1746⟩,⟨(R u116 Z2649 116),Z5974,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4247,(R Z7491 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R Z5227 u93 93),Z1077,Z1077⟩,⟨Z1975,(R Z5572 u93 93),Z1975,Z1975⟩,⟨(R u121 Z2952 121),Z6232,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z454,(R Z4453 u117 117),(R Z7744 u28 28),Z454⟩,⟨Z1235,Z5314,Z1235,Z1235⟩,⟨Z2207,(R Z5652 u127 127),Z2207,Z2207⟩,⟨Z3333,(R Z6554 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z625,Z4773,Z625,Z625⟩,⟨(R u30 Z1455 30),Z5398,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2404,(R Z5793 u107 107),Z2404,Z2404⟩,⟨Z3619,(R Z6808 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3939 u107 107),(R Z7130 u28 28),(R u65 Z31 65)⟩,⟨(R u84 Z905 84),(R Z4874 u107 107),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5511 u93 93),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6008,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u7 Z317 7),Z4289,(R Z7568 u28 28),(R u7 Z317 7)⟩,⟨(R Z1126 u94 94),Z5245,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2021 71),(R Z5599 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6364 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u78 Z484 78),Z4571,Z7779,(R u78 Z484 78)⟩,⟨Z1322,(R Z5334 u93 93),Z1322,Z1322⟩,⟨Z2252,(R Z5731 u127 127),Z2252,Z2252⟩,⟨Z3384,Z6644,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z722 7),Z4792,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1560,(R Z5418 u93 93),Z1560,Z1560⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z5816 u107 107) u127 127),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3708,(R Z6841 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4006,Z7208,(R u65 Z63 65)⟩,⟨Z969,(R Z4893 u127 127),Z969,Z969⟩,⟨Z1876,(R (R Z5538 u93 93) u117 117),Z1876,Z1876⟩,⟨Z2827,Z6060,Z2827,Z2827⟩⟩,⟨⟨Z334,Z4347,Z7612,Z334⟩,⟨(R u71 Z1163 71),(R Z5277 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2086 57),(R Z5616 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6418,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z541 u107 107),Z4662,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1384,(R Z5351 u127 127),Z1384,Z1384⟩,⟨(R (R Z2290 u100 100) u107 107),Z5750,(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3443,Z6725,Z3443,Z3443⟩⟩,⟨⟨(R u80 Z790 80),(R Z4812 u127 127),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R Z1604 u127 127),Z5436,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u57 Z2524 57),Z5840,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3759,Z6866,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4199 u93 93),(R Z7256 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5204 u117 117),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1924,(R (R (R Z5555 u93 93) u107 107) u117 117),Z1924,Z1924⟩,⟨(R u40 Z2888 40),Z6148,(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4399 u93 93),(R Z7696 u28 28),(R u1 Z395 1)⟩,⟨(R Z1204 u20 20),(R Z5297 u127 127),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5634 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3231,Z6484,Z3231,Z3231⟩⟩,⟨⟨Z581,(R Z4707 u127 127),Z581,Z581⟩,⟨(R u84 Z1428 84),(R Z5382 u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2345,(R Z5775 u117 117),Z2345,Z2345⟩,⟨Z3521,Z6753,Z3521,Z3521⟩⟩,⟨⟨(R u1 Z827 1),Z4831,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1694 65),Z5468,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2605,(R Z5864 u117 117),Z2605,Z2605⟩,⟨Z3806,Z6900,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,Z7046,(R u1 Z18 1)⟩,⟨(R Z888 u20 20),Z4862,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1758,Z5494,Z1758,Z1758⟩,⟨Z2658,Z5984,Z2658,Z2658⟩⟩,⟨⟨(R Z269 u14 14),Z4256,(R Z7512 u28 28),(R Z269 u14 14)⟩,⟨Z1082,(R (R Z5231 u93 93) u117 117),Z1082,Z1082⟩,⟨(R u40 (R u7 Z1984 7) 40),(R (R Z5576 u93 93) u127 127),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u121 Z2956 121),Z6252,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z462 u14 14),Z4524,(R Z7750 u28 28),(R Z462 u14 14)⟩,⟨(R u57 Z1254 57),Z5320,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2213,Z5712,Z2213,Z2213⟩,⟨Z3341,Z6572,Z3341,Z3341⟩⟩,⟨⟨(R u80 (R u78 Z679 78) 80),Z4777,(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨(R Z1473 u61 61),(R Z5402 u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2412,(R Z5799 u107 107),Z2412,Z2412⟩,⟨Z3651,Z6818,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z35,Z3967,Z7138,Z35⟩,⟨Z910,Z4878,Z910,Z910⟩,⟨(R Z1817 u107 107),(R Z5515 u93 93),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6020,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4299 u117 117),(R Z7588 u28 28),(R u71 Z321 71)⟩,⟨(R u7 Z1132 7),Z5260,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 (R u36 Z2031 36) 40),Z5603,(R u40 (R u36 Z2031 36) 40),(R u40 (R u36 Z2031 36) 40)⟩,⟨(R u57 Z3021 57),Z6376,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z493,(R Z4610 u107 107),Z7793,Z493⟩,⟨(R Z1339 u94 94),(R Z5338 u93 93),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u36 Z2256 36),(R Z5737 u127 127),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3390,Z6692,Z3390,Z3390⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4797,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1569,(R Z5423 u93 93),Z1569,Z1569⟩,⟨Z2454,Z5820,Z2454,Z2454⟩,⟨Z3715,(R Z6847 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4022,Z7223,(R u65 Z67 65)⟩,⟨(R u84 Z1001 84),(R Z4897 u127 127),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1893,(R (R Z5542 u93 93) u107 107),Z1893,Z1893⟩,⟨Z2837,Z6080,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z340 7),Z4358,Z7639,(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R Z5282 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2099 57),(R Z5620 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u116 Z3105 116),Z6428,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z546,(R Z4670 u127 127),Z546,Z546⟩,⟨Z1389,Z5366,Z1389,Z1389⟩,⟨(R Z2294 u100 100),(R Z5755 u107 107),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3488,Z6734,Z3488,Z3488⟩⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R (R Z4817 u93 93) u107 107),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),Z5440,(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u121 Z2548 121),(R Z5848 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3775,Z6884,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4211,Z7268,(R u36 Z156 36)⟩,⟨Z1032,(R Z5208 u93 93),Z1032,Z1032⟩,⟨(R u40 Z1937 40),(R Z5560 u93 93),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u116 Z2911 116),Z6178,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4406 u93 93) u117 117),Z7705,(R u65 Z415 65)⟩,⟨(R Z1208 u20 20),(R Z5302 u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2173,Z5638,Z2173,Z2173⟩,⟨(R (R Z3235 u61 61) u64 64),Z6502,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u80 Z585 80),(R Z4716 u117 117),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1433,(R (R Z5386 u107 107) u117 117),Z1433,Z1433⟩,⟨(R u126 Z2380 126),(R Z5779 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3546,Z6760,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z847 65),Z4835,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),(R Z5472 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2626,(R Z5868 u127 127),Z2626,Z2626⟩,⟨Z3824,Z6964,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,Z7091,(R u65 Z22 65)⟩,⟨(R u84 Z894 84),Z4866,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1762 u100 100),(R Z5502 u127 127),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z5992 u28 28),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u78 Z288 78),Z4271,(R Z7524 u28 28),(R u78 Z288 78)⟩,⟨Z1105,Z5236,Z1105,Z1105⟩,⟨(R u7 Z1992 7),(R (R Z5580 u93 93) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),Z6268,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4535,(R Z7756 u28 28),(R u78 Z472 78)⟩,⟨(R u121 Z1276 121),Z5324,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u36 Z2244 36),(R Z5717 u107 107),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3357,Z6600,Z3357,Z3357⟩⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z4781,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5409,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2418,(R Z5804 u107 107),Z2418,Z2418⟩,⟨Z3670,(R Z6829 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3987,Z7154,(R u1 Z39 1)⟩,⟨(R Z938 u20 20),Z4884,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 (R u36 Z1823 36) 40),(R Z5519 u93 93),(R u40 (R u36 Z1823 36) 40),(R u40 (R u36 Z1823 36) 40)⟩,⟨(R u126 Z2812 126),Z6032,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4308,(R Z7593 u28 28),(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R Z5268 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 (R u36 Z2042 36) 40),(R Z5607 u127 127),(R u40 (R u36 Z2042 36) 40),(R u40 (R u36 Z2042 36) 40)⟩,⟨(R u57 Z3031 57),Z6392,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z503,Z4631,Z7802,Z503⟩,⟨Z1358,(R Z5343 u107 107),Z1358,Z1358⟩,⟨(R u36 Z2260 36),Z5741,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3422,Z6714,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z745 71),Z4803,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1578,(R (R Z5427 u93 93) u117 117),Z1578,Z1578⟩,⟨(R u80 Z2493 80),Z5829,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3735,Z6855,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4038,Z7241,(R u65 Z71 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5195,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1898,(R (R Z5547 u93 93) u117 117),Z1898,Z1898⟩,⟨Z2850,Z6114,Z2850,Z2850⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4379 u93 93),Z7652,(R u80 (R u71 Z362 71) 80)⟩,⟨Z1177,Z5287,Z1177,Z1177⟩,⟨(R u121 Z2126 121),(R (R Z5624 u107 107) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3120 u128 128),Z6448,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z561,Z4682,Z561,Z561⟩,⟨Z1393,(R Z5372 u127 127),Z1393,Z1393⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5759 u107 107),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3498,Z6740,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z803 80),(R Z4821 u93 93),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u80 Z1649 80),Z5456,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5853 u117 117),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3782,Z6890,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4220 u107 107),(R Z7333 u28 28),(R Z189 u100 100)⟩,⟨Z1047,Z5214,Z1047,Z1047⟩,⟨Z1957,(R Z5564 u93 93),Z1957,Z1957⟩,⟨(R u57 Z2940 57),Z6192,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4412 u93 93),(R Z7733 u28 28),(R u65 Z424 65)⟩,⟨(R u84 Z1215 84),(R Z5306 u127 127),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2183,(R Z5643 u117 117),Z2183,Z2183⟩,⟨Z3320,Z6524,Z3320,Z3320⟩⟩,⟨⟨(R u80 Z590 80),Z4722,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u84 Z1437 84),Z5390,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2388 126),(R Z5783 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3570,Z6775,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z854 65),(R Z4850 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1712,(R (R Z5477 u107 107) u117 117),Z1712,Z1712⟩,⟨(R Z2635 u52 52),(R Z5872 u127 127),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3830,Z6988,Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R Z6997 u28 28),(R u1 Z7 1)⟩,⟨Z873,(R Z4855 u117 117),Z873,Z873⟩,⟨Z1729,Z5482,Z1729,Z1729⟩,⟨(R u116 Z2645 116),Z5962,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4240 u117 117),(R Z7359 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5224 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z1972 u104 104),(R Z5569 u93 93),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2949 121),Z6212,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z440,Z4425,(R Z7740 u28 28),Z440⟩,⟨(R u84 Z1225 84),(R Z5311 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2196,(R (R Z5649 u117 117) u127 127),Z2196,Z2196⟩,⟨Z3326,(R Z6542 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z620 u14 14),Z4769,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u30 Z1448 30),Z5395,(R u30 Z1448 30),(R u30 Z1448 30)⟩,⟨Z2401,(R Z5790 u107 107),Z2401,Z2401⟩,⟨Z3609,Z6802,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3895,Z7124,(R u65 Z28 65)⟩,⟨(R u84 Z902 84),(R Z4871 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u36 Z1773 36),(R Z5507 u127 127),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6002,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z304 7),Z4284,Z7535,(R u7 Z304 7)⟩,⟨Z1121,Z5242,Z1121,Z1121⟩,⟨(R u71 Z2016 71),(R (R Z5585 u93 93) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6352,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z481,(R Z4554 u107 107),Z7772,Z481⟩,⟨(R u30 Z1305 30),(R (R Z5331 u93 93) u107 107),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2249,(R Z5722 u107 107),Z2249,Z2249⟩,⟨Z3378,Z6628,Z3378,Z3378⟩⟩,⟨⟨(R u7 Z716 7),Z4788,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1556,(R (R Z5414 u117 117) u127 127),Z1556,Z1556⟩,⟨Z2429,(R (R Z5811 u107 107) u117 117),Z2429,Z2429⟩,⟨Z3689,Z6836,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3997,Z7185,(R u1 Z44 1)⟩,⟨(R u84 Z945 84),(R Z4890 u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u36 Z1833 36),(R Z5535 u93 93),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R Z2821 u117 117),Z6050,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4331,Z7601,(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),Z5274,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u40 Z2050 40),(R Z5613 u117 117),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u121 Z3048 121),(R Z6410 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z519,Z4650,Z7837,Z519⟩,⟨Z1375,(R Z5348 u117 117),Z1375,Z1375⟩,⟨Z2284,(R Z5747 u117 117),Z2284,Z2284⟩,⟨Z3437,(R Z6721 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u80 (R u78 Z785 78) 80),(R Z4809 u117 117),(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨(R (R Z1601 u93 93) u127 127),Z5433,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u57 Z2515 57),(R Z5836 u127 127),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3756,Z6862,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4194,(R Z7251 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5201,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1921 u117 117),(R (R Z5552 u93 93) u107 107),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R Z2876 u127 127),Z6136,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z387,(R Z4391 u93 93),(R Z7688 u28 28),Z387⟩,⟨Z1198,Z5292,Z1198,Z1198⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5631 u127 127),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u126 Z3205 126),Z6468,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u80 Z577 80),Z4698,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u84 Z1425 84),Z5379,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2336,Z5772,Z2336,Z2336⟩,⟨Z3506,Z6747,Z3506,Z3506⟩⟩,⟨⟨(R u1 Z819 1),Z4827,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1677 1),(R Z5463 u127 127),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 Z2598 116),(R (R Z5859 u117 117) u127 127),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3801,Z6895,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,Z7018,(R u1 Z15 1)⟩,⟨(R Z885 u20 20),(R Z4859 u107 107),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1755,(R Z5490 u117 117),Z1755,Z1755⟩,⟨Z2651,Z5976,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4248,Z7494,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 Z1078 30),(R Z5228 u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z1976 u104 104),(R (R Z5573 u93 93) u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2953 121),Z6240,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z455,(R Z4455 u117 117),(R Z7745 u28 28),Z455⟩,⟨(R u57 Z1239 57),Z5316,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2208,(R Z5708 u107 107),Z2208,Z2208⟩,⟨Z3335,(R Z6556 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u78 Z629 78),Z4774,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1458,(R Z5399 u117 117),Z1458,Z1458⟩,⟨Z2407,(R Z5794 u107 107),Z2407,Z2407⟩,⟨Z3620,Z6810,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3947,(R Z7133 u28 28),(R u65 Z32 65)⟩,⟨(R u84 Z906 84),(R (R Z4875 u107 107) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1814 u100 100),(R (R Z5512 u93 93) u107 107),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2735,Z6014,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z318 71),Z4291,Z7572,(R u71 Z318 71)⟩,⟨(R Z1127 u94 94),(R Z5246 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2022 71),Z5600,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3018,Z6368,Z3018,Z3018⟩⟩,⟨⟨(R u78 Z485 78),(R Z4590 u107 107),Z7781,(R u78 Z485 78)⟩,⟨Z1328,(R Z5335 u93 93),Z1328,Z1328⟩,⟨(R u36 Z2253 36),Z5732,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3385,Z6652,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z723 7),Z4793,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1564,(R Z5420 u93 93),Z1564,Z1564⟩,⟨(R Z2451 u127 127),Z5817,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3710,(R Z6842 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4010,Z7211,(R u65 Z64 65)⟩,⟨(R u84 Z998 84),(R Z4894 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1879,(R Z5539 u93 93),Z1879,Z1879⟩,⟨Z2830,(R Z6064 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z335 7),Z4351,Z7614,(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),(R Z5278 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),(R Z5617 u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6420,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z543 u107 107),Z4666,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1385,Z5363,Z1385,Z1385⟩,⟨(R Z2291 u107 107),(R Z5751 u127 127),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3446,Z6727,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z791 80),(R Z4813 u93 93),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5437,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2541 121),Z5841,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3760,Z6868,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4200 u93 93),Z7258,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5205,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u40 Z1925 40),(R (R Z5556 u93 93) u107 107),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6160,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4400 u93 93),Z7697,(R u1 Z398 1)⟩,⟨(R Z1205 u20 20),Z5298,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2164,Z5635,Z2164,Z2164⟩,⟨(R (R Z3232 u61 61) u64 64),Z6492,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z582,(R Z4709 u117 117),Z582,Z582⟩,⟨(R u84 Z1429 84),(R Z5383 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2346,Z5776,Z2346,Z2346⟩,⟨Z3522,(R Z6754 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z828 1),Z4832,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1695 65),(R Z5469 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2611,(R (R Z5865 u117 117) u127 127),Z2611,Z2611⟩,⟨Z3808,Z6910,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3868,Z7061,(R u65 Z19 65)⟩,⟨(R Z890 u20 20),Z4863,(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R Z1759 u100 100),(R Z5495 u117 117),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2659,Z5986,Z2659,Z2659⟩⟩,⟨⟨Z270,(R Z4259 u93 93),Z7518,Z270⟩,⟨(R u30 Z1087 30),(R Z5232 u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u40 (R u7 Z1986 7) 40),(R (R Z5577 u93 93) u117 117),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u121 Z2957 121),(R Z6256 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z465 u14 14),Z4526,(R Z7751 u28 28),(R Z465 u14 14)⟩,⟨(R u121 Z1265 121),Z5321,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2214,(R Z5713 u117 117),Z2214,Z2214⟩,⟨Z3351,Z6576,Z3351,Z3351⟩⟩,⟨⟨(R u80 (R u78 Z680 78) 80),Z4778,(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨(R u62 (R u30 Z1504 30) 62),Z5405,(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2413,(R Z5800 u107 107),Z2413,Z2413⟩,⟨Z3661,(R Z6819 u28 28),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3982,Z7145,(R u1 Z36 1)⟩,⟨Z915,Z4881,Z915,Z915⟩,⟨(R u40 (R u36 Z1819 36) 40),(R Z5516 u93 93),(R u40 (R u36 Z1819 36) 40),(R u40 (R u36 Z1819 36) 40)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6026,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4300 u117 117),(R Z7589 u28 28),(R u71 Z322 71)⟩,⟨(R u7 Z1135 7),Z5262,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u40 (R u36 Z2035 36) 40),(R Z5604 u117 117),(R u40 (R u36 Z2035 36) 40),(R u40 (R u36 Z2035 36) 40)⟩,⟨(R u57 Z3022 57),Z6380,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z497,(R Z4614 u107 107),Z7797,Z497⟩,⟨(R Z1340 u94 94),(R (R Z5339 u93 93) u127 127),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u36 Z2257 36),Z5738,(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3412,Z6700,Z3412,Z3412⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z4798 u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1571,(R Z5424 u93 93),Z1571,Z1571⟩,⟨(R u40 Z2459 40),Z5821,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3716,Z6848,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4026,Z7231,(R u65 Z68 65)⟩,⟨(R u84 Z1002 84),(R Z4899 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1894,(R Z5544 u93 93),Z1894,Z1894⟩,⟨Z2838,Z6092,Z2838,Z2838⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4364,(R Z7645 u28 28),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u71 Z1172 71),(R Z5283 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),(R (R Z5621 u107 107) u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u116 Z3106 116),Z6436,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z548,(R Z4672 u127 127),Z548,Z548⟩,⟨Z1390,Z5367,Z1390,Z1390⟩,⟨Z2295,(R Z5756 u107 107),Z2295,Z2295⟩,⟨Z3489,Z6735,Z3489,Z3489⟩⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R Z4818 u93 93),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨Z1637,Z5441,Z1637,Z1637⟩,⟨(R Z2556 u117 117),Z5850,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3776,Z6885,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4215,Z7272,(R u36 Z159 36)⟩,⟨Z1038,Z5209,Z1038,Z1038⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5561 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u116 Z2917 116),Z6180,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4407 u93 93) u117 117),Z7708,(R u65 Z418 65)⟩,⟨(R u84 Z1209 84),(R Z5303 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2175,(R Z5639 u117 117),Z2175,Z2175⟩,⟨Z3317,Z6506,Z3317,Z3317⟩⟩,⟨⟨Z587,(R (R Z4718 u117 117) u127 127),Z587,Z587⟩,⟨(R u84 Z1434 84),(R Z5387 u107 107),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2382 126),Z5780,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3547,(R Z6769 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u65 Z849 65),Z4836,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R Z5473 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2631,(R Z5869 u117 117),Z2631,Z2631⟩,⟨Z3825,(R Z6972 u28 28),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3882,(R Z7097 u28 28),(R u65 Z23 65)⟩,⟨Z895,(R Z4867 u127 127),Z895,Z895⟩,⟨(R Z1764 u100 100),(R Z5503 u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2697 116),Z5994,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u78 Z290 78),Z4275,(R Z7527 u28 28),(R u78 Z290 78)⟩,⟨Z1106,Z5237,Z1106,Z1106⟩,⟨(R u7 Z1993 7),(R (R Z5581 u93 93) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),Z6272,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4540 u117 117),(R Z7763 u28 28),(R u78 Z473 78)⟩,⟨(R u121 Z1277 121),(R Z5326 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2245,(R Z5718 u107 107),Z2245,Z2245⟩,⟨Z3372,Z6602,Z3372,Z3372⟩⟩,⟨⟨(R u80 (R u78 Z691 78) 80),Z4782,(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5410,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2420,(R (R Z5806 u107 107) u127 127),Z2420,Z2420⟩,⟨Z3671,Z6831,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3988,Z7155,(R u1 Z40 1)⟩,⟨(R Z940 u20 20),Z4886,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 (R u36 Z1825 36) 40),(R (R Z5520 u93 93) u127 127),(R u40 (R u36 Z1825 36) 40),(R u40 (R u36 Z1825 36) 40)⟩,⟨(R u126 Z2813 126),Z6036,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4311 u127 127),(R Z7594 u28 28),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),Z5270,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u40 Z2044 40),(R Z5608 u107 107),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u57 Z3032 57),Z6398,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z514,Z4644,Z7814,Z514⟩,⟨(R Z1364 u28 28),Z5344,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2261,(R Z5742 u127 127),Z2261,Z2261⟩,⟨Z3424,Z6717,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z746 71),(R Z4804 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1579,(R Z5428 u93 93),Z1579,Z1579⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z5831 u127 127),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3737,Z6856,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z87,Z4042,Z7244,Z87⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5197,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1899,(R Z5548 u93 93),Z1899,Z1899⟩,⟨(R (R Z2872 u117 117) u127 127),Z6120,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4380 u93 93),Z7654,(R u71 Z363 71)⟩,⟨Z1182,(R Z5288 u117 117),Z1182,Z1182⟩,⟨(R u121 Z2128 121),Z5625,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6452,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4683,(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1421,(R Z5373 u107 107),Z1421,Z1421⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z5760 u107 107) u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3500,Z6741,Z3500,Z3500⟩⟩,⟨⟨(R u80 Z809 80),(R (R Z4822 u93 93) u117 117),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5458,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2584 u52 52) u58 58),Z5854,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3784,(R Z6891 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z194,Z4227,(R Z7353 u28 28),Z194⟩,⟨Z1049,Z5216,Z1049,Z1049⟩,⟨Z1960,(R (R Z5565 u93 93) u127 127),Z1960,Z1960⟩,⟨(R u57 Z2945 57),(R Z6196 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4415 u93 93),(R Z7734 u28 28),(R u65 Z427 65)⟩,⟨(R u84 Z1219 84),(R Z5307 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2185,Z5644,Z2185,Z2185⟩,⟨Z3321,Z6532,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z591 80),Z4724,(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R u84 Z1438 84),Z5391,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z5784 u117 117),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3572,Z6794,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z856 65),Z4851,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1715 36),(R Z5478 u107 107),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R Z2637 u52 52),Z5954,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3833,(R Z6992 u28 28),Z3833,Z3833⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34784 ok34784)
