import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1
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
private def s41323 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359083) (lf 8191246171619522560036) (lf 90117)) (node (lf 126455112851618) (lf 8855256902879259574312) (lf 126455112851618) (lf 126455112851618)) (node (lf 663561) (lf 9150539935839179931724) (lf 663561) (lf 663561)) (node (lf 991333) (lf 1130517867088445482) (lf 991333) (lf 991333))) (node (node (lf 112160656171140) (lf 1035922479140667403) (lf 112160656171140) (lf 112160656171140)) (node (lf 792728653582860428) (lf 9150404810258172526636) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7583965261) (lf 9150621006130030886998) (lf 7583965261) (lf 7583965261)) (node (lf 974931) (lf 5903588682303826657288) (lf 974931) (lf 974931))) (node (node (lf 10256777044239291965446) (lf 1035947767908483083) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638307581975) (lf 9150503893848021368884) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798001593970114710) (lf 1103490769484300296) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986864191) (lf 7453223273088327909388) (lf 7986864191) (lf 7986864191))) (node (node (lf 990879889489084556) (lf 9150422815860589019164) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 516157) (lf 8265105215404137693238) (lf 516157) (lf 516157)) (node (lf 14967070935) (lf 765696606900404250) (lf 14967070935) (lf 14967070935)) (node (lf 3440941) (lf 8781397859094644441110) (lf 3440941) (lf 3440941)))) (node (node (node (lf 106663500726404) (lf 3449251) (lf 7674701312056231444522) (lf 106663500726404)) (node (lf 401449) (lf 954855486690852904) (lf 401449) (lf 401449)) (node (lf 15772246211) (lf 1035940071327170636) (lf 15772246211) (lf 15772246211)) (node (lf 131407546245291) (lf 1130525564072607792) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 5435957257) (lf 1116991671687872523) (lf 5435957257) (lf 5435957257)) (node (lf 3288703017) (lf 9150539918246993887276) (lf 3288703017) (lf 3288703017)) (node (lf 102157552558725185994768402) (lf 9150639022727563657306) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2056403) (lf 8191147077034557440008) (lf 2056403) (lf 2056403))) (node (node (lf 14563942537) (lf 1053968763756265483) (lf 14563942537) (lf 14563942537)) (node (lf 8120606761) (lf 8265123228703135580212) (lf 8120606761) (lf 8120606761)) (node (lf 15101272279) (lf 1130494775330652172) (lf 15101272279) (lf 15101272279)) (node (lf 3383707) (lf 7969786150348663422988) (lf 3383707) (lf 3383707))) (node (node (lf 15100813469) (lf 8634040082585348653084) (lf 15100813469) (lf 15100813469)) (node (lf 13356277955) (lf 1035927976699265078) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714764448) (lf 1130500274231050272) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3473723) (lf 6494019610548032061466) (lf 3473723) (lf 3473723)))) (node (node (node (lf 11074117765) (lf 3539327) (lf 8191237178713918963774) (lf 11074117765)) (node (lf 90067113590792198824411146) (lf 1008898682219397160) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323595) (lf 8486484175180238897236) (lf 130306155323595) (lf 130306155323595)) (node (lf 1080994218401956012) (lf 1103490773510832196) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 14161207443) (lf 981886979388424203) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 1053936877919043628) (lf 3959873587) (lf 3959873587)) (node (lf 12544308434414017740820) (lf 1117021358502264932) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121147479) (lf 6124985642184786214924) (lf 8121147479) (lf 8121147479))) (node (node (lf 85232590957989897477251082) (lf 6641602571436743295004) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105015911276699) (lf 8855473082258443518004) (lf 105015911276699) (lf 105015911276699)) (node (lf 121510733439131) (lf 1130491477332590612) (lf 121510733439131) (lf 121510733439131)) (node (lf 3178773) (lf 7969930265536739541004) (lf 3178773) (lf 3178773))) (node (node (lf 15235113123) (lf 8634112140179386712092) (lf 15235113123) (lf 15235113123)) (node (lf 5704818693) (lf 8043735281518988918842) (lf 5704818693) (lf 5704818693)) (node (lf 6778560549) (lf 1130507971080994852) (lf 6778560549) (lf 6778560549)) (node (lf 3457357) (lf 7969876230037792391194) (lf 3457357) (lf 3457357)))) (node (node (node (lf 221195) (lf 774711497837576203) (lf 7969930296323065118788) (lf 221195)) (node (lf 24741897609229) (lf 7896017206044386557996) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 8265123247394833252438) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584210993) (lf 1130522267282505802) (lf 7584210993) (lf 7584210993))) (node (node (lf 117110136283283) (lf 963886874261880843) (lf 117110136283283) (lf 117110136283283)) (node (lf 4094074917) (lf 8486322028001467220020) (lf 4094074917) (lf 4094074917)) (node (lf 65427317907527) (lf 1130480481410842632) (lf 65427317907527) (lf 65427317907527)) (node (lf 991321) (lf 7010456379322219577356) (lf 991321) (lf 991321))) (node (node (lf 33537051025429) (lf 8486313007608072929308) (lf 33537051025429) (lf 33537051025429)) (node (lf 4094074909) (lf 7896125297933001785398) (lf 4094074909) (lf 4094074909)) (node (lf 15101304989) (lf 1130494776001740822) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 7231979442191768993812) (lf 3490077) (lf 3490077))) (node (node (lf 99517145063557) (lf 8043591156435308150824) (lf 99517145063557) (lf 99517145063557)) (node (lf 126458200121538) (lf 1035930175722520634) (lf 126458200121538) (lf 126458200121538)) (node (lf 1071983720075411622) (lf 1103490771497566246) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3473755) (lf 8191237162221244547104) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 286731) (lf 3506539) (lf 8781623046772594769956) (lf 286731)) (node (lf 26940786663461) (lf 8264979106917989695528) (lf 26940786663461) (lf 26940786663461)) (node (lf 58829979623499) (lf 8634040108973627719756) (lf 58829979623499) (lf 58829979623499)) (node (lf 8121098281) (lf 1130534359763107882) (lf 8121098281) (lf 8121098281))) (node (node (lf 139275) (lf 1116987273641295883) (lf 139275) (lf 139275)) (node (lf 1062946280693858444) (lf 9150422824656682041388) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192721) (lf 8486511200076538052698) (lf 62128917192721) (lf 62128917192721)) (node (lf 679987) (lf 7010438362724686807048) (lf 679987) (lf 679987))) (node (node (lf 14429905047) (lf 1117012562409111563) (lf 14429905047) (lf 14429905047)) (node (lf 1107989974220161190) (lf 954862083760619572) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 66526426882133) (lf 1103496267042521096) (lf 66526426882133) (lf 66526426882133)) (node (lf 210014640652350) (lf 7453232280287582666764) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 2214846487) (lf 8486421093999130017820) (lf 2214846487) (lf 2214846487)) (node (lf 516129) (lf 9150548930943806783542) (lf 516129) (lf 516129)) (node (lf 53332287299617) (lf 1130511268944838682) (lf 53332287299617) (lf 53332287299617)) (node (lf 3178801) (lf 7969849206241004863510) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 7969876238833885413418) (lf 2483101701)) (node (lf 92919941079177) (lf 8043744278822639026216) (lf 92919941079177) (lf 92919941079177)) (node (lf 1679437) (lf 8855473095452583051340) (lf 1679437) (lf 1679437)) (node (lf 129207851638955) (lf 1103489673596534846) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1204243) (lf 963870381587218443) (lf 1204243) (lf 1204243)) (node (lf 91882494582086001678942224) (lf 8634040091381441675308) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14295916691) (lf 1080987063388242016) (lf 14295916691) (lf 14295916691)) (node (lf 1728691) (lf 7969849198544423469064) (lf 1728691) (lf 1728691))) (node (node (lf 118757323341960) (lf 1117021358502264839) (lf 118757323341960) (lf 118757323341960)) (node (lf 34638710399019) (lf 8855419039062914973748) (lf 34638710399019) (lf 34638710399019)) (node (lf 16711885013) (lf 1103489670241091596) (lf 16711885013) (lf 16711885013)) (node (lf 3260681) (lf 7674701295563557027852) (lf 3260681) (lf 3260681))) (node (node (lf 2885984291) (lf 8486484144393913319452) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 8634112154473037873206) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 1130512368859136032) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 7674611231267590848538) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221798021) (lf 819740897712504843) (lf 8191246185913173721150) (lf 13221798021)) (node (lf 102815948431523) (lf 9150593959243499175976) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 8486511196778003169364) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584211047) (lf 1130522266879852612) (lf 7584211047) (lf 7584211047))) (node (node (lf 1220629) (lf 1053944574500093959) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 8855473077860397006892) (lf 12148170915) (lf 12148170915)) (node (lf 119311307415701) (lf 9150666053121420951658) (lf 119311307415701) (lf 119311307415701)) (node (lf 974903) (lf 7231790286609372577804) (lf 974903) (lf 974903))) (node (node (lf 120409073885339) (lf 774704904525938716) (lf 120409073885339) (lf 120409073885339)) (node (lf 1126004372998078618) (lf 9150666023434607001652) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 120410684874907) (lf 1103489670777962516) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211543) (lf 7010456383720266088468) (lf 3211543) (lf 3211543))) (node (node (lf 29140078370853) (lf 9150666010240467468316) (lf 29140078370853) (lf 29140078370853)) (node (lf 116561924366530) (lf 9150539925943575281722) (lf 116561924366530) (lf 116561924366530)) (node (lf 7449927719) (lf 1130514568150859812) (lf 7449927719) (lf 7449927719)) (node (lf 3375445) (lf 7969930273233320935450) (lf 3375445) (lf 3375445)))) (node (node (node (lf 24740957921293) (lf 1008898681950502923) (lf 7969930297422576746566) (lf 24740957921293)) (node (lf 11068316686594672508940) (lf 8486313016404165951532) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1712327) (lf 8855419057754612645974) (lf 1712327) (lf 1712327)) (node (lf 132507192107185) (lf 1103500669920936016) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12147925125) (lf 1035944469373550603) (lf 12147925125) (lf 12147925125)) (node (lf 99517816152213) (lf 7822257255745224917044) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038939215052822) (lf 1103469878763061256) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056427) (lf 7674539165976971395084) (lf 2056427) (lf 2056427))) (node (node (lf 10478020865789331144716) (lf 6863008536317934354460) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516155) (lf 8486421108292781178934) (lf 516155) (lf 516155)) (node (lf 8265136760400524181660) (lf 1103486372377247766) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3178789) (lf 7969876226739257507860) (lf 3178789) (lf 3178789))) (node (node (lf 810740302977712260) (lf 8633886966795087544360) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 5973352519) (lf 8634112156672061128762) (lf 5973352519) (lf 5973352519)) (node (lf 7584145509) (lf 1130517866820010022) (lf 7584145509) (lf 7584145509)) (node (lf 3318163) (lf 7453250307880231714852) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548899) (lf 3408241) (lf 7969849215037097885734) (lf 548899)) (node (lf 26940786663433) (lf 9150422822457658785832) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175328519691862294538) (lf 8486484170782192386124) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 61030076801099) (lf 1103490772168654896) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 385035) (lf 954862082686615563) (lf 385035) (lf 385035)) (node (lf 7449485359) (lf 8486421102795223040044) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353741) (lf 1035947767908565082) (lf 132506252353741) (lf 132506252353741)) (node (lf 2007267) (lf 6272586614173472079880) (lf 2007267) (lf 2007267))) (node (node (lf 10134659209) (lf 1080987063388209163) (lf 10134659209) (lf 10134659209)) (node (lf 9076653868811560468630) (lf 9150539922645040398388) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510288981) (lf 1103512759717183496) (lf 6510288981) (lf 6510288981)) (node (lf 3187075) (lf 7231889365801174908940) (lf 3187075) (lf 3187075))) (node (node (lf 4228112411) (lf 8043735265026314502172) (lf 4228112411) (lf 4228112411)) (node (lf 401441) (lf 8634058111277509328950) (lf 401441) (lf 401441)) (node (lf 1585320401054597152) (lf 1130517866014703642) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3473717) (lf 7674737329858134196246) (lf 3473717) (lf 3473717)))) (node (node (node (lf 4630618117) (lf 3506557) (lf 7453340386469849055280) (lf 4630618117)) (node (lf 96768366002340) (lf 8634040089182418419752) (lf 96768366002340) (lf 96768366002340)) (node (lf 44535388872717) (lf 8043744303011894837332) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224435015574619766954) (lf 1130514569895690302) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 3422773267) (lf 1053942375476805643) (lf 3422773267) (lf 3422773267)) (node (lf 16107577516) (lf 981879283478380588) (lf 16107577516) (lf 16107577516)) (node (lf 14698569923) (lf 9150621011627589025888) (lf 14698569923) (lf 14698569923)) (node (lf 958565) (lf 7969876220142187741192) (lf 958565) (lf 958565))) (node (node (lf 50029859676187) (lf 6715371533333206204444) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638576115739) (lf 8634085131775761973300) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909905995) (lf 1103496267310956556) (lf 52232909905995) (lf 52232909905995)) (node (lf 3244301) (lf 7969876222341210996748) (lf 3244301) (lf 3244301))) (node (node (lf 11208532131) (lf 1008892085149630492) (lf 11208532131) (lf 11208532131)) (node (lf 15235375299) (lf 9150639002936354357302) (lf 15235375299) (lf 15235375299)) (node (lf 15772475619) (lf 1103500666699710496) (lf 15772475619) (lf 15772475619)) (node (lf 3227975) (lf 7674638252865355120666) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 963856087935844363) (lf 7969930293024530235454) (lf 319495)) (node (lf 102266125508770) (lf 1116985074618499112) (lf 102266125508770) (lf 102266125508770)) (node (lf 130306155323589) (lf 1035944469373681748) (lf 130306155323589) (lf 130306155323589)) (node (lf 13503521126143666995246) (lf 1103496271203270726) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10182836931262867980292) (lf 954875276826345483) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282388627) (lf 9150666019036560490540) (lf 12282388627) (lf 12282388627)) (node (lf 9002984002601856041108) (lf 137999716098084) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130775) (lf 7969660049559096819724) (lf 16712130775) (lf 16712130775))) (node (node (lf 119859250954395) (lf 9150359765465805717532) (lf 119859250954395) (lf 119859250954395)) (node (lf 499771) (lf 8043618185729653817398) (lf 499771) (lf 499771)) (node (lf 9224362949183415074970) (lf 1130517865612050452) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162395) (lf 7010483405318030360596) (lf 3162395) (lf 3162395))) (node (node (lf 55528894275589) (lf 8264916056523206393896) (lf 55528894275589) (lf 55528894275589)) (node (lf 116561924366468) (lf 8265123232001670463546) (lf 116561924366468) (lf 116561924366468)) (node (lf 61029808136231) (lf 1103503965503078436) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490133) (lf 7010510433512864399392) (lf 3490133) (lf 3490133)))) (node (node (node (lf 80999653353768227677749252) (lf 819749693805658123) (lf 8191327260602071187536) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 6863008545114027376684) (lf 97318390292621) (lf 97318390292621)) (node (lf 1827019) (lf 8634085150467459645526) (lf 1827019) (lf 1827019)) (node (lf 132507124990128) (lf 1130534362313244752) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 117108525670533) (lf 981902372551442443) (lf 117108525670533) (lf 117108525670533)) (node (lf 134152566636692) (lf 8633913994989921583156) (lf 134152566636692) (lf 134152566636692)) (node (lf 119311441649815) (lf 1130494775062216712) (lf 119311441649815) (lf 119311441649815)) (node (lf 25502318652) (lf 7010483400919983849484) (lf 25502318652) (lf 25502318652))) (node (node (lf 121506840682651) (lf 9150404801462079504412) (lf 121506840682651) (lf 121506840682651)) (node (lf 4228341815) (lf 8043735279319965663286) (lf 4228341815) (lf 4228341815)) (node (lf 6510338135) (lf 1130514567211335702) (lf 6510338135) (lf 6510338135)) (node (lf 3227943) (lf 8191291198819703324692) (lf 3227943) (lf 3227943))) (node (node (lf 88859811084653856798556166) (lf 7527091329569755938856) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5973270537) (lf 9150639005135377612858) (lf 5973270537) (lf 5973270537)) (node (lf 8121098343) (lf 1130534359494672422) (lf 8121098343) (lf 8121098343)) (node (lf 3490145) (lf 7969786163542802956324) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 8781587019075087368230) (lf 1597573)) (node (lf 26940786647049) (lf 9150503887250951602216) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410282221763) (lf 1008918473428697164) (lf 120410282221763) (lf 120410282221763)) (node (lf 1630363545429098538) (lf 1130517867491098672) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 3288473613) (lf 1035926877187244043) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 954857685714108460) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 8634112174264247173210) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 7305658325498614562824) (lf 2023651) (lf 2023651))) (node (node (lf 14563860617) (lf 128649974808587) (lf 14563860617) (lf 14563860617)) (node (lf 450601) (lf 8486466143189543338036) (lf 450601) (lf 450601)) (node (lf 123709622509781) (lf 1130488178260787212) (lf 123709622509781) (lf 123709622509781)) (node (lf 3293443) (lf 7969759128750899150860) (lf 3293443) (lf 3293443))) (node (node (lf 6375858207) (lf 8634031075386093895708) (lf 6375858207) (lf 6375858207)) (node (lf 5570601027) (lf 8486511180285328752694) (lf 5570601027) (lf 5570601027)) (node (lf 123709890961617) (lf 1130534358689366042) (lf 123709890961617) (lf 123709890961617)) (node (lf 3309881) (lf 7231844337501482516506) (lf 3309881) (lf 3309881)))) (node (node (node (lf 10000343173) (lf 3408255) (lf 7305793463174249873470) (lf 10000343173)) (node (lf 1400875) (lf 981877084455125032) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 8855401042256591503444) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 15906726061) (lf 1130522266477199422) (lf 15906726061) (lf 15906726061))) (node (node (lf 12013707411) (lf 918836583665713163) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 1008900881242652716) (lf 3691421747) (lf 3691421747)) (node (lf 46734814781461) (lf 1053968763756265572) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007253) (lf 8781650052977196253192) (lf 2007253) (lf 2007253))) (node (node (lf 50031738740763) (lf 8264898035527627112476) (lf 50031738740763) (lf 50031738740763)) (node (lf 11584834534455804051482) (lf 1053941275965554740) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 1558297154224275482) (lf 1130525561656688652) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3211535) (lf 7674755338759085572108) (lf 3211535) (lf 3211535))) (node (node (lf 11476983971) (lf 1035913683048103964) (lf 11476983971) (lf 11476983971)) (node (lf 55531042021443) (lf 8486421110491804434490) (lf 55531042021443) (lf 55531042021443)) (node (lf 15772442787) (lf 1130496975964553252) (lf 15772442787) (lf 15772442787)) (node (lf 3293515) (lf 7674701303260138422298) (lf 3293515) (lf 3293515)))) (node (node (node (lf 9740061023700435124228) (lf 1035913683047514123) (lf 8781650082664010203198) (lf 9740061023700435124228)) (node (lf 128655344099490) (lf 9150666016837537234984) (lf 128655344099490) (lf 128655344099490)) (node (lf 130305886822541) (lf 9150621005030519259220) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943847) (lf 1103512763877933126) (lf 16040943847) (lf 16040943847))) (node (node (lf 12147925139) (lf 1035940071326973963) (lf 12147925139) (lf 12147925139)) (node (lf 1482805) (lf 7896026217641687826484) (lf 1482805) (lf 1482805)) (node (lf 52232775721031) (lf 138002266234954) (lf 52232775721031) (lf 52232775721031)) (node (lf 16577650871) (lf 7453160222693544607756) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143888236565) (lf 7822230220953321111580) (lf 18143888236565) (lf 18143888236565)) (node (lf 499765) (lf 8633913996089433210934) (lf 499765) (lf 499765)) (node (lf 14832853197) (lf 1130488178931875862) (lf 14832853197) (lf 14832853197)) (node (lf 3293467) (lf 8191093040436098662420) (lf 3293467) (lf 3293467))) (node (node (lf 99517145063587) (lf 6715425583125804515368) (lf 99517145063587) (lf 99517145063587)) (node (lf 14430036163) (lf 8855419042361449857082) (lf 14430036163) (lf 14430036163)) (node (lf 131407143297191) (lf 1130500274633703462) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490135) (lf 7969786161343779700768) (lf 3490135) (lf 3490135)))) (node (node (node (lf 112710479093893) (lf 981879282806915083) (lf 112710479093893) (lf 112710479093893)) (node (lf 130303739125901) (lf 8264961094718503436332) (lf 130303739125901) (lf 130303739125901)) (node (lf 1958111) (lf 1053959967663226966) (lf 1958111) (lf 1958111)) (node (lf 974965) (lf 1103512765488545886) (lf 974965) (lf 974965))) (node (node (lf 1237015) (lf 1080981565829988363) (lf 1237015) (lf 1237015)) (node (lf 4228309015) (lf 8265060178308352278580) (lf 4228309015) (lf 4228309015)) (node (lf 8191327264458147414166) (lf 1130500272620437512) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007261) (lf 7674566187574735667212) (lf 2007261) (lf 2007261))) (node (node (lf 88521223348365) (lf 8043618171436002656284) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819316918) (lf 8634031089679745056822) (lf 12819316918) (lf 12819316918)) (node (lf 12913153249393756520478) (lf 1130534358420930582) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3195179) (lf 7231862349700968775702) (lf 3195179) (lf 3195179))) (node (node (lf 127004935774371) (lf 8264961092519480180776) (lf 127004935774371) (lf 127004935774371)) (node (lf 729157) (lf 954875277900152908) (lf 729157) (lf 729157)) (node (lf 843817) (lf 1103489672254357546) (lf 843817) (lf 843817)) (node (lf 3424613) (lf 8191210142822503530532) (lf 3424613) (lf 3424613)))))) (node (node (node (node (node (lf 155653) (lf 3391851) (lf 7969903257133114802212) (lf 155653)) (node (lf 126456052383911) (lf 9150404808059149271080) (lf 126456052383911) (lf 126456052383911)) (node (lf 729097) (lf 8043744298613848326220) (lf 729097) (lf 729097)) (node (lf 8120999977) (lf 1103500667370799146) (lf 8120999977) (lf 8120999977))) (node (node (lf 112161729912964) (lf 1053936877918584843) (lf 112161729912964) (lf 112161729912964)) (node (lf 1062946280693907620) (lf 8043618180232095678508) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192781) (lf 9150639020528540401750) (lf 62128917192781) (lf 62128917192781)) (node (lf 974899) (lf 6272523563778688778248) (lf 974899) (lf 974899))) (node (node (lf 84023517546408279781031942) (lf 1053962166686400519) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015642841255) (lf 7896161325630509187124) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 1130512367248523272) (lf 1777753) (lf 1777753)) (node (lf 7986733119) (lf 7674584201973245181964) (lf 7986733119) (lf 7986733119))) (node (node (lf 990878240020267148) (lf 7896125283639350624284) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 4228358193) (lf 963870382527004726) (lf 4228358193) (lf 4228358193)) (node (lf 123160269373654) (lf 1130496975293464602) (lf 123160269373654) (lf 123160269373654)) (node (lf 3457325) (lf 7969786155846221561878) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1089541) (lf 3187075) (lf 7969849217236121141290) (lf 1089541)) (node (lf 3288670217) (lf 8486457129393218813992) (lf 3288670217) (lf 3288670217)) (node (lf 15772377291) (lf 1053954470105088076) (lf 15772377291) (lf 15772377291)) (node (lf 130307900137643) (lf 1071953476190060592) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 3288604689) (lf 837769590141796363) (lf 3288604689) (lf 3288604689)) (node (lf 3288702993) (lf 8043744281021662281772) (lf 3288702993) (lf 3288702993)) (node (lf 14430150867) (lf 9150666044325327929434) (lf 14430150867) (lf 14430150867)) (node (lf 2056371) (lf 7231979435594699227144) (lf 2056371) (lf 2056371))) (node (node (lf 87970997764232) (lf 1080990361923141643) (lf 87970997764232) (lf 87970997764232)) (node (lf 991273) (lf 981883681524891700) (lf 991273) (lf 991273)) (node (lf 16711885015) (lf 1130496974353940492) (lf 16711885015) (lf 16711885015)) (node (lf 3178761) (lf 7231979437793722482700) (lf 3178761) (lf 3178761))) (node (node (lf 15033704604) (lf 9150548916650155622428) (lf 15033704604) (lf 15033704604)) (node (lf 13624713411) (lf 1053942375477182518) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976714698912) (lf 1130507970812559392) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3506491) (lf 7010528444612839030810) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221601413) (lf 756690501989793803) (lf 8781532989073698357310) (lf 13221601413)) (node (lf 90068884478223274941366282) (lf 8486511172588747358248) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 8634058127770183745620) (lf 114912724082829) (lf 114912724082829)) (node (lf 1957999) (lf 1103492972534120516) (lf 1957999) (lf 1957999))) (node (node (lf 12013756563) (lf 1008908577555300359) (lf 12013756563) (lf 12013756563)) (node (lf 3959840787) (lf 1080958476085919788) (lf 3959840787) (lf 3959840787)) (node (lf 12544308436063486509076) (lf 1117024657037197412) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 8121147447) (lf 6272559594774731063308) (lf 8121147447) (lf 8121147447))) (node (node (lf 85232590957989897410068490) (lf 6862963500321660567580) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911211163) (lf 9150620987438333214772) (lf 105015911211163) (lf 105015911211163)) (node (lf 121510733373595) (lf 1130496974890811412) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195157) (lf 8191291194421656813580) (lf 3195157) (lf 3195157))) (node (node (lf 8338730055520019054755) (lf 9150620974244193681436) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 954865382295502906) (lf 55531042086981) (lf 55531042086981)) (node (lf 13134604253569890156580) (lf 1103489671851704356) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3490125) (lf 7674755346455666966554) (lf 3490125) (lf 3490125)))) (node (node (node (lf 352267) (lf 810740295393411083) (lf 8191291225207982391364) (lf 352267)) (node (lf 26941055082509) (lf 8043591158634331406380) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854107422429315212) (lf 981902373222563926) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856716849) (lf 999910175803162698) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10537312389) (lf 981901273039798283) (lf 10537312389) (lf 10537312389)) (node (lf 4094074901) (lf 8633895980591412068404) (lf 4094074901) (lf 4094074901)) (node (lf 52232641372183) (lf 1130484879457419272) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712122612) (lf 7231817308207136849932) (lf 16712122612) (lf 16712122612))) (node (node (lf 18143888187405) (lf 8633886960198017777692) (lf 18143888187405) (lf 18143888187405)) (node (lf 4094009373) (lf 8043699250522946633782) (lf 4094009373) (lf 4094009373)) (node (lf 14832804045) (lf 1130496975025029142) (lf 14832804045) (lf 14832804045)) (node (lf 3522845) (lf 7969849205141493235732) (lf 3522845) (lf 3522845))) (node (node (lf 99517413499013) (lf 8264952085320225423400) (lf 99517413499013) (lf 99517413499013)) (node (lf 5436399685) (lf 1053944574500438074) (lf 5436399685) (lf 5436399685)) (node (lf 1108012517094375590) (lf 1130512369261789222) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3490139) (lf 8191291205416773091360) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 548875) (lf 3539307) (lf 7969786164642314584102) (lf 548875)) (node (lf 2751782949) (lf 837761896379007016) (lf 2751782949) (lf 2751782949)) (node (lf 58829979607107) (lf 9150548943038434689100) (lf 58829979607107) (lf 58829979607107)) (node (lf 925737) (lf 855780694075883568) (lf 925737) (lf 925737))) (node (node (lf 253969) (lf 819754091852234763) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 8043699245025388494892) (lf 3288719403) (lf 3288719403)) (node (lf 15101206733) (lf 8634085152666482901082) (lf 15101206733) (lf 15101206733)) (node (lf 13651122103079349665842) (lf 7305586267904576503816) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 118209782145171) (lf 123152013983755) (lf 118209782145171) (lf 118209782145171)) (node (lf 1107989974220161174) (lf 8486457135990288580660) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510288983) (lf 1130517864806744072) (lf 6510288983) (lf 6510288983)) (node (lf 210014640521278) (lf 8191102043237306908684) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 4228128799) (lf 8633995046589074866204) (lf 4228128799) (lf 4228128799)) (node (lf 4228259873) (lf 8265123229802647207990) (lf 4228259873) (lf 4228259873)) (node (lf 1585320401457315920) (lf 1130512368456482842) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3211569) (lf 8191210135125922136086) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 8191264189316566958122) (lf 4630585349)) (node (lf 97318121824393) (lf 8265105207707556298792) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535388921925) (lf 9150621000632472748108) (lf 44535388921925) (lf 44535388921925)) (node (lf 9224444023324234498250) (lf 1130511271360757822) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1543675923) (lf 981884780365135883) (lf 1543675923) (lf 1543675923)) (node (lf 132503030833321) (lf 8855401020266358947884) (lf 132503030833321) (lf 132503030833321)) (node (lf 14698602707) (lf 1117015860944076896) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056518695862450) (lf 8781505937789120135176) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 118757994446984) (lf 1117021358502264843) (lf 118757994446984) (lf 118757994446984)) (node (lf 34638710399003) (lf 9150566944242804670516) (lf 34638710399003) (lf 34638710399003)) (node (lf 16711950553) (lf 1103490769752735756) (lf 16711950553) (lf 16711950553)) (node (lf 3293449) (lf 7969849200743446724620) (lf 3293449) (lf 3293449))) (node (node (lf 2886000675) (lf 8634058096983858167836) (lf 2886000675) (lf 2886000675)) (node (lf 14161600707) (lf 8855473083357955145782) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 1130514567882424352) (lf 6913040483) (lf 6913040483)) (node (lf 3522881) (lf 7969759136447480545306) (lf 3522881) (lf 3522881)))) (node (node (node (lf 7231862348606289805445) (lf 837755296490422283) (lf 8781541996272953114686) (lf 7231862348606289805445)) (node (lf 129204227498147) (lf 1035920280117870632) (lf 129204227498147) (lf 129204227498147)) (node (lf 121509793849485) (lf 8634085149367948017748) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584210991) (lf 1103512763743715396) (lf 7584210991) (lf 7584210991))) (node (node (lf 46732801122323) (lf 1053944574500093963) (lf 46732801122323) (lf 46732801122323)) (node (lf 12148170899) (lf 9150620983040286703660) (lf 12148170899) (lf 12148170899)) (node (lf 121510330671253) (lf 137997837049864) (lf 121510330671253) (lf 121510330671253)) (node (lf 7986798679) (lf 7305577262904345001996) (lf 7986798679) (lf 7986798679))) (node (node (lf 120409073868947) (lf 8486276978811053899804) (lf 120409073868947) (lf 120409073868947)) (node (lf 1126004372998013082) (lf 7527109351664846848054) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9224371956933029675210) (lf 1130512368053829652) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3227927) (lf 7231817312605183361044) (lf 3227927) (lf 3227927))) (node (node (lf 55528357437477) (lf 6641602578033813061672) (lf 55528357437477) (lf 55528357437477)) (node (lf 954875284410613892) (lf 8043744288718243676218) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 6912794663) (lf 1103496268921569316) (lf 6912794663) (lf 6912794663)) (node (lf 3391829) (lf 8191291202118238208026) (lf 3391829) (lf 3391829)))) (node (node (node (lf 42334217707533) (lf 1053934678895296523) (lf 8781650087062056714310) (lf 42334217707533)) (node (lf 11068316684945203691532) (lf 8633886968994110799916) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 1827025) (lf 9150566962934502342742) (lf 1827025) (lf 1827025)) (node (lf 132507191877809) (lf 1130522267685158992) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295408773) (lf 1053958868151468039) (lf 14295408773) (lf 14295408773)) (node (lf 134152566751396) (lf 8043618184630142189620) (lf 134152566751396) (lf 134152566751396)) (node (lf 119311441748167) (lf 1130491476527284232) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056411) (lf 8191048000041778364428) (lf 2056411) (lf 2056411))) (node (node (lf 10478020867438799912972) (lf 7822239228152575868956) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 516151) (lf 8633995060882726027318) (lf 516151) (lf 516151)) (node (lf 1826911) (lf 1130507970141470742) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 7674755343157132083220) (lf 3195173) (lf 3195173))) (node (node (lf 810742502000967812) (lf 8855247895680004816936) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 663623) (lf 8855473085556978401338) (lf 663623) (lf 663623)) (node (lf 8121016421) (lf 1130522264866586662) (lf 8121016421) (lf 8121016421)) (node (lf 3375457) (lf 7674611236765148987428) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 8191210143922015158310) (lf 77978150488493595035746308)) (node (lf 2751782921) (lf 7822338313941447966760) (lf 2751782921) (lf 2751782921)) (node (lf 13758980291) (lf 8634058123372137234508) (lf 13758980291) (lf 13758980291)) (node (lf 61030076604459) (lf 1130512369932877872) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 9961448981879765155846) (lf 963869282075574283) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 3154468903) (lf 8633995055385167888428) (lf 3154468903) (lf 3154468903)) (node (lf 131956429430988) (lf 1053962166686482522) (lf 131956429430988) (lf 131956429430988)) (node (lf 2007251) (lf 7453178234893030866952) (lf 2007251) (lf 2007251))) (node (node (lf 14563860629) (lf 1117015860944044039) (lf 14563860629) (lf 14563860629)) (node (lf 450613) (lf 8043744285419708792884) (lf 450613) (lf 450613)) (node (lf 66526963769429) (lf 1130534357481406472) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195139) (lf 7305676342096147333132) (lf 3195139) (lf 3195139))) (node (node (lf 6375596059) (lf 8265096193911231774748) (lf 6375596059) (lf 6375596059)) (node (lf 1441185969645944864) (lf 8855419040162426601526) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 123710025179345) (lf 1103500666297057306) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506485) (lf 7969930271034297679894) (lf 3506485) (lf 3506485)))) (node (node (node (lf 2483200005) (lf 3539325) (lf 7969849220534656024624) (lf 2483200005)) (node (lf 92919873962120) (lf 8855401018067335692328) (lf 92919873962120) (lf 92919873962120)) (node (lf 1495239061920104516) (lf 8265105231896812109908) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 9224444022773874507946) (lf 936853183950094398) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 5570256915) (lf 1080963973643681803) (lf 5570256915) (lf 5570256915)) (node (lf 16107577512) (lf 8634058105779951190060) (lf 16107577512) (lf 16107577512)) (node (lf 14698569875) (lf 8855491120846208843872) (lf 14698569875) (lf 14698569875)) (node (lf 958549) (lf 7674737322161552801800) (lf 958549) (lf 958549))) (node (node (lf 32437539397651) (lf 7822176177757792567324) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638576050203) (lf 8855446060660679245876) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 1130517865075179532) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260685) (lf 7453376395475658784780) (lf 3260685) (lf 3260685))) (node (node (lf 11476967587) (lf 8634085118581622439964) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 9150666024534118629430) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15504007363) (lf 1130525562998865952) (lf 15504007363) (lf 15504007363)) (node (lf 3293511) (lf 8191147086930162090010) (lf 3293511) (lf 3293511)))) (node (node (node (lf 581639) (lf 981870486713761803) (lf 8191291221909447508030) (lf 581639)) (node (lf 128654404575394) (lf 8855473075661373751336) (lf 128654404575394) (lf 128654404575394)) (node (lf 114912724033677) (lf 1053958868151599188) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507192090855) (lf 1130517868967493702) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10182981046450943836164) (lf 981896874993221643) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12550824099) (lf 6863008549512073887796) (lf 12550824099) (lf 12550824099)) (node (lf 9003002017000365523092) (lf 138000118751274) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130743) (lf 8191020978444014092300) (lf 16712130743) (lf 16712130743))) (node (node (lf 981886983818403986) (lf 6715425576528734748700) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 4094124085) (lf 8264979114614571089974) (lf 4094124085) (lf 4094124085)) (node (lf 9224371956382669815962) (lf 1103500665894404116) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3195163) (lf 7231844334202947633172) (lf 3195163) (lf 3195163))) (node (node (lf 88253503491431971867082756) (lf 774711501595705384) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 981886980059775034) (lf 1630279) (lf 1630279)) (node (lf 131407143526599) (lf 1130525563267301412) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359063) (lf 8781397864592202580000) (lf 3359063) (lf 3359063)))) (node (node (node (lf 81000833945388945089052676) (lf 837764092583575563) (lf 8781623070961850581072) (lf 81000833945388945089052676)) (node (lf 130304007577771) (lf 7822239236948668891180) (lf 130304007577771) (lf 130304007577771)) (node (lf 1958091) (lf 8855446079352376918102) (lf 1958091) (lf 1958091)) (node (lf 1085498367919390896) (lf 1103503968992739416) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 117110136348821) (lf 1008923970718318603) (lf 117110136348821) (lf 117110136348821)) (node (lf 1499191) (lf 9150422829054728552500) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 1103475376321282056) (lf 118211661586583) (lf 118211661586583)) (node (lf 2056429) (lf 7231844329804901122060) (lf 2056429) (lf 2056429))) (node (node (lf 86322065875085) (lf 7527109337371195686940) (lf 86322065875085) (lf 86322065875085)) (node (lf 4228341807) (lf 8265096208204882935862) (lf 4228341807) (lf 4228341807)) (node (lf 6510338079) (lf 1130517865746268182) (lf 6510338079) (lf 6510338079)) (node (lf 3260711) (lf 5903651740395191353366) (lf 3260711) (lf 3260711))) (node (node (lf 88859811120685952419553286) (lf 7822239234749645635624) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 581641) (lf 9150666026733141884986) (lf 581641) (lf 581641)) (node (lf 925799) (lf 1130500274902138922) (lf 925799) (lf 925799)) (node (lf 3514795) (lf 7231979450987862016036) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1335443) (lf 3424627) (lf 8781650069469870669862) (lf 1335443)) (node (lf 3288670245) (lf 7896161319033439420456) (lf 3288670245) (lf 3288670245)) (node (lf 129206375243971) (lf 8486511192379956658252) (lf 129206375243971) (lf 129206375243971)) (node (lf 1630363545428901930) (lf 1103500667773452336) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 5435957261) (lf 1053941275965161483) (lf 5435957261) (lf 5435957261)) (node (lf 7449468967) (lf 8486457131592242069548) (lf 7449468967) (lf 7449468967)) (node (lf 5704933443) (lf 8855473103149164445786) (lf 5704933443) (lf 5704933443)) (node (lf 2023635) (lf 7674593206973476683784) (lf 2023635) (lf 2023635))) (node (node (lf 10805747849) (lf 131948912345099) (lf 10805747849) (lf 10805747849)) (node (lf 991287) (lf 8634040095779488186420) (lf 991287) (lf 991287)) (node (lf 136903762043093) (lf 1130491476795719692) (lf 136903762043093) (lf 136903762043093)) (node (lf 3318163) (lf 8191120057635816423436) (lf 3318163) (lf 3318163))) (node (node (lf 1318945) (lf 8855392004271011168284) (lf 1318945) (lf 1318945)) (node (lf 5033746499) (lf 8634085132875273601078) (lf 5033746499) (lf 5033746499)) (node (lf 123709890896033) (lf 1103472079396962336) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359035) (lf 7305631313796454940698) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074084997) (lf 3441023) (lf 7453367415764194721854) (lf 11074084997)) (node (lf 32438747504683) (lf 8486484150990983086120) (lf 32438747504683) (lf 32438747504683)) (node (lf 1495239061920055308) (lf 9150548947436481200212) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 16175177933) (lf 999903578733396030) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161191059) (lf 954865381221548043) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 8634085127377715462188) (lf 3959857203) (lf 3959857203)) (node (lf 48933972254741) (lf 1080990361923141732) (lf 48933972254741) (lf 48933972254741)) (node (lf 2007221) (lf 5534689831825006821388) (lf 2007221) (lf 2007221))) (node (node (lf 50031738707987) (lf 756690506016423964) (lf 50031738707987) (lf 50031738707987)) (node (lf 11584834534455803985946) (lf 1080962874132430900) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1558297154224209946) (lf 1130534357749841932) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3244303) (lf 7969903243938975268876) (lf 3244303) (lf 3244303))) (node (node (lf 12013854883) (lf 1053928081826021404) (lf 12013854883) (lf 12013854883)) (node (lf 5704884293) (lf 8633995063081749282874) (lf 5704884293) (lf 5704884293)) (node (lf 1053968771877191842) (lf 1103478676735262756) (lf 1053968771877191842) (lf 1053968771877191842)) (node (lf 3375437) (lf 7969849208440028119066) (lf 3375437) (lf 3375437)))) (node (node (node (lf 11342520453) (lf 1053928081825431563) (lf 7674737355146901635140) (lf 11342520453)) (node (lf 1417261) (lf 6715425585324827770924) (lf 1417261) (lf 1417261)) (node (lf 8707854109071898132676) (lf 8855491114249139077204) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 131957436268774) (lf 1130534361642156102) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14295408787) (lf 1053954470104891403) (lf 14295408787) (lf 14295408787)) (node (lf 4094074931) (lf 8043600170231632674868) (lf 4094074931) (lf 4094074931)) (node (lf 52232775720983) (lf 138003608412254) (lf 52232775720983) (lf 52232775720983)) (node (lf 1117028512710705334) (lf 8781325796003048243212) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 18143888236557) (lf 8043591149838238384156) (lf 18143888236557) (lf 18143888236557)) (node (lf 499757) (lf 8855274924974350483510) (lf 499757) (lf 499757)) (node (lf 14832853149) (lf 1130491477466808342) (lf 14832853149) (lf 14832853149)) (node (lf 3375389) (lf 7010510426915794632724) (lf 3375389) (lf 3375389))) (node (node (lf 99517413499043) (lf 7527082322370501181480) (lf 99517413499043) (lf 99517413499043)) (node (lf 15503777987) (lf 9150566947541339553850) (lf 15503777987) (lf 15503777987)) (node (lf 135805189808295) (lf 1103486373450989606) (lf 135805189808295) (lf 135805189808295)) (node (lf 3359067) (lf 7231979448788838760480) (lf 3359067) (lf 3359067)))) (node (node (node (lf 112711552835717) (lf 1008900880973791243) (lf 112711552835717) (lf 112711552835717)) (node (lf 97318390243469) (lf 819749696892747820) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978771065159878) (lf 1080981565830103126) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 958563) (lf 1130534363252768862) (lf 958563) (lf 958563))) (node (node (lf 10256632915856606773254) (lf 1117010363385823243) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 3691307031) (lf 918833286741590068) (lf 3691307031) (lf 3691307031)) (node (lf 9076798002144061571222) (lf 855758703843328008) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1941725) (lf 8191075021639542636556) (lf 1941725) (lf 1941725))) (node (node (lf 121506840682637) (lf 8264979100320919928860) (lf 121506840682637) (lf 121506840682637)) (node (lf 1564858) (lf 8855392018564662329398) (lf 1564858) (lf 1564858)) (node (lf 123710025195735) (lf 1130491477735243802) (lf 123710025195735) (lf 123710025195735)) (node (lf 3309867) (lf 7010510428015306260502) (lf 3309867) (lf 3309867))) (node (node (lf 127005875314855) (lf 819747497869492264) (lf 127005875314855) (lf 127005875314855)) (node (lf 5973254153) (lf 8486457149184428113996) (lf 5973254153) (lf 5973254153)) (node (lf 8121098341) (lf 1103490771766001706) (lf 8121098341) (lf 8121098341)) (node (lf 3457381) (lf 7305793448880598712356) (lf 3457381) (lf 3457381)))))) (node (node (node (node (node (lf 286725) (lf 3441003) (lf 7969930278730879074340) (lf 286725)) (node (lf 126456052375714) (lf 7896044225443127574568) (lf 126456052375714) (lf 126456052375714)) (node (lf 1663051) (lf 8265105227498765598796) (lf 1663051) (lf 1663051)) (node (lf 827433) (lf 1130522265135022122) (lf 827433) (lf 827433))) (node (node (lf 112161730035853) (lf 1080958476085461003) (lf 112161730035853) (lf 112161730035853)) (node (lf 1062946280693907596) (lf 8264979109117012951084) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7584096337) (lf 9150666042126304673878) (lf 7584096337) (lf 7584096337)) (node (lf 811091) (lf 5682263782215928414216) (lf 811091) (lf 811091))) (node (node (lf 12282159251) (lf 1053962166686400523) (lf 12282159251) (lf 12282159251)) (node (lf 105015642742935) (lf 8043735278220454035508) (lf 105015642742935) (lf 105015642742935)) (node (lf 53332287348821) (lf 1103492968507588616) (lf 53332287348821) (lf 53332287348821)) (node (lf 7449862207) (lf 7969732107153134878732) (lf 7449862207) (lf 7449862207))) (node (node (lf 990879889489035404) (lf 8265060165114212745244) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 4228358177) (lf 8486466144289054965814) (lf 4228358177) (lf 4228358177)) (node (lf 53332690018337) (lf 1130500273828397082) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506477) (lf 7231979443291280621590) (lf 3506477) (lf 3506477)))) (node (node (node (lf 872488965) (lf 3219847) (lf 8191210146121038413866) (lf 872488965)) (node (lf 335881) (lf 8855392010868080934952) (lf 335881) (lf 335881)) (node (lf 129207314768067) (lf 1080976068271964236) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962027) (lf 1130534360165761072) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5436088337) (lf 918834384642424843) (lf 5436088337) (lf 5436088337)) (node (lf 7583703085) (lf 8265105209906579554348) (lf 7583703085) (lf 7583703085)) (node (lf 14698586323) (lf 1035951066443448416) (lf 14698586323) (lf 14698586323)) (node (lf 1859795) (lf 7305766411889671651336) (lf 1859795) (lf 1859795))) (node (node (lf 972865490509791368) (lf 1117019159478976523) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 1405189058061565992) (lf 8486484157588052852788) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 136904298930389) (lf 1130500272888872972) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211529) (lf 7305766414088694906892) (lf 3211529) (lf 3211529))) (node (node (lf 1335331) (lf 8265123215508996046876) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 1080963973644058678) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976446263456) (lf 1103489671583268896) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3522875) (lf 7231889373497756303386) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11074183301) (lf 774704900767711243) (lf 7674737351848366751806) (lf 11074183301)) (node (lf 90068884532267570048622602) (lf 8634085125178692206632) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121509793849541) (lf 9150566961834990714964) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129856929895) (lf 1103496271069052996) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161240211) (lf 102261292744715) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 1116987273641754668) (lf 12282405043) (lf 12282405043)) (node (lf 119311307530437) (lf 9150639029324633423974) (lf 119311307530437) (lf 119311307530437)) (node (lf 974951) (lf 6493920523659648335884) (lf 974951) (lf 974951))) (node (node (lf 102814874558611) (lf 7527046286976412385308) (lf 102814874558611) (lf 102814874558611)) (node (lf 102816351084699) (lf 8855491096656953032756) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066907) (lf 1103478675661520916) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227925) (lf 8781650055176219508748) (lf 3227925) (lf 3227925))) (node (node (lf 1351717) (lf 8855491083462813499420) (lf 1351717) (lf 1351717)) (node (lf 117111747289283) (lf 8634031091878768312378) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 1103490771363348516) (lf 1892455) (lf 1892455)) (node (lf 3539277) (lf 7969903251635556663322) (lf 3539277) (lf 3539277)))) (node (node (node (lf 614411) (lf 819747494782369803) (lf 8781587035567761784900) (lf 614411)) (node (lf 90671650296583557193433100) (lf 8264952087519248678956) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854109071898083468) (lf 8486484176279750525014) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7583965233) (lf 1130525565817438282) (lf 7583965233) (lf 7583965233))) (node (node (lf 12147990677) (lf 1008922871206674443) (lf 12147990677) (lf 12147990677)) (node (lf 3557072917) (lf 8855256909476329340980) (lf 3557072917) (lf 3557072917)) (node (lf 103367511432038939215151174) (lf 1130485978969063432) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905708437720) (lf 7305604284502109274124) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10478020867438799962132) (lf 8855247889082935050268) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564735) (lf 8265060179407863906358) (lf 1564735) (lf 1564735)) (node (lf 14832803997) (lf 1130500273559961622) (lf 14832803997) (lf 14832803997)) (node (lf 3211553) (lf 8191210134026410508308) (lf 3211553) (lf 3211553))) (node (node (lf 810742502202319010) (lf 810740298614734888) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 581701) (lf 1080966172667314234) (lf 581701) (lf 581701)) (node (lf 1108016365720617126) (lf 1130514568285077542) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3539291) (lf 8781650066171335786528) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 286739) (lf 3285391) (lf 7231979452087373643814) (lf 286739)) (node (lf 22542605918217) (lf 8633913988392851816488) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175256454401242972170) (lf 8265123241897275113548) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 991273) (lf 1130507971886301232) (lf 991273) (lf 991273))) (node (node (lf 90119) (lf 837768490630152203) (lf 90119) (lf 90119)) (node (lf 3288719399) (lf 8265060173910305767468) (lf 3288719399) (lf 3288719399)) (node (lf 16174948557) (lf 8855446081551400173658) (lf 16174948557) (lf 16174948557)) (node (lf 2023669) (lf 7674521149379438624776) (lf 2023669) (lf 2023669))) (node (node (lf 117659959222418) (lf 1035951066443415563) (lf 117659959222418) (lf 117659959222418)) (node (lf 1107986125593821334) (lf 8634031088580233429044) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 66526963769431) (lf 1103500665089097736) (lf 66526963769431) (lf 66526963769431)) (node (lf 210014103650366) (lf 8781397853597086302220) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 6375612447) (lf 8855355975473992138780) (lf 6375612447) (lf 6375612447)) (node (lf 499761) (lf 981884781036519478) (lf 499761) (lf 499761)) (node (lf 1585320401457315872) (lf 909811794976522266) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375413) (lf 8781505945485701529622) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409392645) (lf 3441021) (lf 8191291210914331230250) (lf 1409392645)) (node (lf 97318121808009) (lf 963862685945610280) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388921869) (lf 9150639015030982262860) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224444023324234498218) (lf 1130512370872401982) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 1812111379) (lf 1008906378532012043) (lf 1812111379) (lf 1812111379)) (node (lf 11879678120) (lf 9150548925446248644652) (lf 11879678120) (lf 11879678120)) (node (lf 14430134467) (lf 8634112177562782056544) (lf 14430134467) (lf 14430134467)) (node (lf 2007157) (lf 7305793433487435923464) (lf 2007157) (lf 2007157))) (node (node (lf 118757994430600) (lf 1117024657037197323) (lf 118757994430600) (lf 118757994430600)) (node (lf 33539064422427) (lf 1008905279289163828) (lf 33539064422427) (lf 33539064422427)) (node (lf 1117015867454570708) (lf 1130512367516958732) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3178765) (lf 8191210129628363997196) (lf 3178765) (lf 3178765))) (node (node (lf 3422904355) (lf 8855419025868775440412) (lf 3422904355) (lf 3422904355)) (node (lf 15235342531) (lf 9150620988537844842550) (lf 15235342531) (lf 15235342531)) (node (lf 7181475939) (lf 1103496268653133856) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 8191120065332397817882) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 918820090991050763) (lf 7674755366246876266558) (lf 73735)) (node (lf 129205167038635) (lf 1053934678895788072) (lf 129205167038635) (lf 129205167038635)) (node (lf 130305886871693) (lf 8855446078252865290324) (lf 130305886871693) (lf 130305886871693)) (node (lf 7449960551) (lf 1130534361507938372) (lf 7449960551) (lf 7449960551))) (node (node (lf 29139004465157) (lf 1080966172666970123) (lf 29139004465157) (lf 29139004465157)) (node (lf 12550856883) (lf 8855491092258906521644) (lf 12550856883) (lf 12550856883)) (node (lf 9003002018649834406084) (lf 137998105485324) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 7986667575) (lf 7453151215494289850380) (lf 7986667575) (lf 7986667575))) (node (node (lf 102265051635858) (lf 8633850931400998748188) (lf 102265051635858) (lf 102265051635858)) (node (lf 1126002723126591642) (lf 7822257256844736544822) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 9224371956933029675162) (lf 1130514567077117972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3277079) (lf 7305604288900155785236) (lf 3277079) (lf 3277079))) (node (node (lf 55528894308389) (lf 7895981175048344272936) (lf 55528894308389) (lf 55528894308389)) (node (lf 112163408068740) (lf 8265105217603160948794) (lf 112163408068740) (lf 112163408068740)) (node (lf 61029808365607) (lf 1130517866685792292) (lf 61029808365607) (lf 61029808365607)) (node (lf 3424597) (lf 8781650062872800903194) (lf 3424597) (lf 3424597)))) (node (node (node (lf 42333143932933) (lf 1116985074618007563) (lf 7969930299621600002122) (lf 42333143932933)) (node (lf 11068316686594672459788) (lf 8855247897879028072492) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1958097) (lf 1008923970986836054) (lf 1958097) (lf 1958097)) (node (lf 132507057660081) (lf 1130525566220091472) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14295670933) (lf 1053958868151468043) (lf 14295670933) (lf 14295670933)) (node (lf 134152566751380) (lf 8264979113515059462196) (lf 134152566751380) (lf 134152566751380)) (node (lf 122610110881991) (lf 1103472077786349576) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056379) (lf 8781343810401557757964) (lf 2056379) (lf 2056379))) (node (node (lf 88521223397525) (lf 819740900799725596) (lf 88521223397525) (lf 88521223397525)) (node (lf 516143) (lf 9150503894947532996662) (lf 516143) (lf 516143)) (node (lf 53332690034775) (lf 1103489670912180246) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309861) (lf 8191264177221939052564) (lf 3309861) (lf 3309861))) (node (node (lf 810742502202318980) (lf 9150395800859894513704) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5436399625) (lf 9150620990736868098106) (lf 5436399625) (lf 5436399625)) (node (lf 843877) (lf 1130525563401519142) (lf 843877) (lf 843877)) (node (lf 3408225) (lf 7969759141945038684196) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 7674737338654227218470) (lf 1204357)) (node (lf 335911) (lf 918826689671823400) (lf 335911) (lf 335911)) (node (lf 14698520779) (lf 8855419052257054507084) (lf 14698520779) (lf 14698520779)) (node (lf 58830516477995) (lf 1130514568956166192) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1140957193) (lf 981883680853491723) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 9150503889449974857772) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 1080983764853358682) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 6494001586253917896712) (lf 2007219) (lf 2007219))) (node (node (lf 10805764233) (lf 1117015860944044043) (lf 10805764233) (lf 10805764233)) (node (lf 3691421737) (lf 8265105214304626065460) (lf 3691421737) (lf 3691421737)) (node (lf 8120901717) (lf 1130484879725854732) (lf 8120901717) (lf 8120901717)) (node (lf 3227907) (lf 7453250294686092181516) (lf 3227907) (lf 3227907))) (node (node (lf 4228112407) (lf 954848889621086236) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 9150566945342316298294) (lf 1597507) (lf 1597507)) (node (lf 123710025179297) (lf 999883787524096026) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522869) (lf 6272613645666841002010) (lf 3522869) (lf 3522869)))) (node (node (node (lf 4630683653) (lf 3359103) (lf 7969876242132420296752) (lf 4630683653)) (node (lf 96768366002312) (lf 9150548923247225389096) (lf 96768366002312) (lf 96768366002312)) (node (lf 12248998395249496195084) (lf 963886875201421396) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175177963) (lf 1130517868430622782) (lf 16175177963) (lf 16175177963))) (node (node (lf 10134659219) (lf 1116992771199516683) (lf 10134659219) (lf 10134659219)) (node (lf 131953275011240) (lf 8855419034664868462636) (lf 131953275011240) (lf 131953275011240)) (node (lf 8043744303020015894674) (lf 9150639026026098540640) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 958517) (lf 7969885227341442498568) (lf 958517) (lf 958517))) (node (node (lf 50029725442067) (lf 7895963154052764991516) (lf 50029725442067) (lf 50029725442067)) (node (lf 32439015923739) (lf 9150593965840568942644) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033349713947) (lf 1103500665357533196) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293453) (lf 8191246158425383026700) (lf 3293453) (lf 3293453))) (node (node (lf 12013838499) (lf 8855446047466539712540) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 8043699252721969889338) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 1130534359092019232) (lf 15504007331) (lf 15504007331)) (node (lf 3342663) (lf 7231979445490303877146) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 1008892084880637963) (lf 8191327250706466537534) (lf 1122313)) (node (lf 128655344107691) (lf 9150620980841263448104) (lf 128655344107691) (lf 128655344107691)) (node (lf 130306155323533) (lf 1080980466318475348) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194347) (lf 1103500669249847366) (lf 16175194347) (lf 16175194347))) (node (node (lf 10182981059645083369476) (lf 1008918473160097803) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12550824083) (lf 7527091336166825705524) (lf 12550824083) (lf 12550824083)) (node (lf 9003002018649834291348) (lf 138001460928574) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16577781975) (lf 8781316788803793485836) (lf 16577781975) (lf 16577781975))) (node (node (lf 119859250946194) (lf 6862999529118679597084) (lf 119859250946194) (lf 119859250946194)) (node (lf 4094124077) (lf 837769592960401462) (lf 4094124077) (lf 4094124077)) (node (lf 15101305051) (lf 1103512760522489876) (lf 15101305051) (lf 15101305051)) (node (lf 3244315) (lf 7305631310497920057364) (lf 3244315) (lf 3244315))) (node (node (lf 88255274414891845003001860) (lf 8633850937998068514856) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 6912925767) (lf 8486484160886587736122) (lf 6912925767) (lf 6912925767)) (node (lf 127008828350631) (lf 1130534359360454692) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408215) (lf 7010528447911373914144) (lf 3408215) (lf 3408215)))) (node (node (node (lf 81000834017446539126980612) (lf 918828887084204043) (lf 8781650092559614853200) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 7896026213243641315372) (lf 95119232770189) (lf 95119232770189)) (node (lf 1827015) (lf 9150593984532266614870) (lf 1827015) (lf 1827015)) (node (lf 132507124760752) (lf 1130525566756962392) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 117110136283269) (lf 1035945568885194763) (lf 117110136283269) (lf 117110136283269)) (node (lf 3691405351) (lf 7822338320538517733428) (lf 3691405351) (lf 3691405351)) (node (lf 135804116066455) (lf 1130496974085505032) (lf 135804116066455) (lf 135804116066455)) (node (lf 2056413) (lf 7305631306099873546252) (lf 2056413) (lf 2056413))) (node (node (lf 121506572230805) (lf 7822257242551085383708) (lf 121506572230805) (lf 121506572230805)) (node (lf 4228341791) (lf 954863183272247350) (lf 4228341791) (lf 4228341791)) (node (lf 6376087639) (lf 1103500666028621846) (lf 6376087639) (lf 6376087639)) (node (lf 3309863) (lf 7010456384819777716246) (lf 3309863) (lf 3309863))) (node (node (lf 88859811120685952352403462) (lf 7896026211044618059816) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 663621) (lf 7896161338824648720460) (lf 663621) (lf 663621)) (node (lf 991335) (lf 855777395541000234) (lf 991335) (lf 991335)) (node (lf 3375461) (lf 7674701308757696561188) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1597587) (lf 3506547) (lf 7969786166841337839658) (lf 1597587)) (node (lf 2751766537) (lf 8043735271623384268840) (lf 2751766537) (lf 2751766537)) (node (lf 129207314784459) (lf 8634085144969901506636) (lf 129207314784459) (lf 129207314784459)) (node (lf 1630361895557480490) (lf 1130522265537675312) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731785) (lf 1080962874132037643) (lf 2214731785) (lf 2214731785)) (node (lf 7449600047) (lf 8634031084182186917932) (lf 7449600047) (lf 7449600047)) (node (lf 5704933395) (lf 9150621008329054142554) (lf 5704933395) (lf 5704933395)) (node (lf 2023603) (lf 7453250292487068925960) (lf 2023603) (lf 2023603))) (node (node (lf 14563942549) (lf 136347495727111) (lf 14563942549) (lf 14563942549)) (node (lf 434217) (lf 8855401024664405458996) (lf 434217) (lf 434217)) (node (lf 14564384981) (lf 1103472078054785036) (lf 14564384981) (lf 14564384981)) (node (lf 3416479) (lf 8781415867995595816972) (lf 3416479) (lf 3416479))) (node (node (lf 6509830173) (lf 9150539909450900865052) (lf 6509830173) (lf 6509830173)) (node (lf 5570650179) (lf 8855446061760190873654) (lf 5570650179) (lf 5570650179)) (node (lf 123709622460577) (lf 1130494776672829472) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391803) (lf 7674566195271317061658) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221568645) (lf 3473791) (lf 7674728344649111994430) (lf 13221568645)) (node (lf 58827831877675) (lf 8634058103580927934504) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082885) (lf 8265123246295321624660) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175177901) (lf 1130525565012131902) (lf 16175177901) (lf 16175177901))) (node (node (lf 10403111059) (lf 963872580610506763) (lf 10403111059) (lf 10403111059)) (node (lf 3557187619) (lf 9150593961442522431532) (lf 3557187619) (lf 3557187619)) (node (lf 12544308436063486623812) (lf 1117019159478976612) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023543) (lf 5903624713299868942348) (lf 2023543) (lf 2023543))) (node (node (lf 85231410240267290920763402) (lf 8855193845887406506012) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11584825526706189451290) (lf 1116991671688265780) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1558295504352788506) (lf 1130488178797658132) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260687) (lf 8191264172823892541452) (lf 3260687) (lf 3260687))) (node (node (lf 15235080355) (lf 1080949679992897564) (lf 15235080355) (lf 15235080355)) (node (lf 6778626117) (lf 9150503897146556252218) (lf 6778626117) (lf 6778626117)) (node (lf 6778806341) (lf 1130500274499485732) (lf 6778806341) (lf 6778806341)) (node (lf 3391821) (lf 8191210137324945391642) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11275411588) (lf 1080949679992307723) (lf 7969885260326791331908) (lf 11275411588)) (node (lf 26941055131685) (lf 7527082324569524437036) (lf 26941055131685) (lf 26941055131685)) (node (lf 8117504253868195217548) (lf 9150639019429028773972) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1974385) (lf 1130517869235929162) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626131) (lf 1080976068271767563) (lf 99516339626131) (lf 99516339626131)) (node (lf 3557187621) (lf 8264961099116549947444) (lf 3557187621) (lf 3557187621)) (node (lf 48934106488855) (lf 138004682154094) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 6125012663782550487052) (lf 2039929) (lf 2039929))) (node (node (lf 33537319477275) (lf 8264952078723155656732) (lf 33537319477275) (lf 33537319477275)) (node (lf 499741) (lf 9150422830154240180278) (lf 499741) (lf 499741)) (node (lf 15101305045) (lf 1103472078725873686) (lf 15101305045) (lf 15101305045)) (node (lf 3391773) (lf 7453250299084138692628) (lf 3391773) (lf 3391773))) (node (node (lf 99517413531813) (lf 7822230227550390878248) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023044291) (lf 1008908577824047162) (lf 127008023044291) (lf 127008023044291)) (node (lf 1108016365720846534) (lf 1130507971215212582) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391835) (lf 7969849211738563002400) (lf 3391835) (lf 3391835)))) (node (node (node (lf 112711552966797) (lf 94564711235595) (lf 112711552966797) (lf 112711552966797)) (node (lf 130304007577741) (lf 8633895976193365557292) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 1117010363385938006) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 5460866824533992112136) (lf 958547) (lf 958547))) (node (node (lf 10256777031044682629126) (lf 1008926169741606923) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7986405415) (lf 8486421107193269551156) (lf 7986405415) (lf 7986405415)) (node (lf 9076770979996205891734) (lf 1130507969201946632) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 137455329968348) (lf 6272631652368769122316) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 121506572181645) (lf 837755299309240348) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564854) (lf 9150539923744552026166) (lf 1564854) (lf 1564854)) (node (lf 15101321435) (lf 1130493676758532122) (lf 15101321435) (lf 15101321435)) (node (lf 3375405) (lf 7969741119849947774998) (lf 3375405) (lf 3375405))) (node (node (lf 127005875298467) (lf 8486322021404397453352) (lf 127005875298467) (lf 127005875298467)) (node (lf 565257) (lf 8634031101774372962380) (lf 565257) (lf 565257)) (node (lf 925797) (lf 1130512369530224682) (lf 925797) (lf 925797)) (node (lf 3506533) (lf 7674728330355460833316) (lf 3506533) (lf 3506533)))))) (node (node (node (node (node (lf 155659) (lf 3457387) (lf 8191291207615796346916) (lf 155659)) (node (lf 1384489) (lf 8043618178033072422952) (lf 1384489) (lf 1384489)) (node (lf 50032947060803) (lf 963882477154910284) (lf 50032947060803) (lf 50032947060803)) (node (lf 991345) (lf 1130525563669954602) (lf 991345) (lf 991345))) (node (node (lf 918828892453707908) (lf 1116987273641295879) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1062944631225090188) (lf 8633913990591875072044) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6510223377) (lf 1008926170010091610) (lf 6510223377) (lf 6510223377)) (node (lf 811059) (lf 5903624711100845686792) (lf 811059) (lf 811059))) (node (node (lf 14429642899) (lf 1080983764853276683) (lf 14429642899) (lf 14429642899)) (node (lf 855784546461073558) (lf 8265096207105371308084) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 5973401685) (lf 1130514566271811592) (lf 5973401685) (lf 5973401685)) (node (lf 210014640652382) (lf 7010510422517748121612) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 2214846491) (lf 918820092602056732) (lf 2214846491) (lf 2214846491)) (node (lf 516145) (lf 8634040096878999814198) (lf 516145) (lf 516145)) (node (lf 53332689952801) (lf 1130507970409906202) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522861) (lf 7305766419586253045782) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1409359877) (lf 3375485) (lf 8781505956480817807402) (lf 1409359877)) (node (lf 97318121824421) (lf 9150539916047970631720) (lf 97318121824421) (lf 97318121824421)) (node (lf 1053962173263995074) (lf 1117004865827799116) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 131407411765419) (lf 882809988421550142) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436219409) (lf 954863182198259723) (lf 5436219409) (lf 5436219409)) (node (lf 7583703081) (lf 963864884968865836) (lf 7583703081) (lf 7583703081)) (node (lf 14295916739) (lf 1053965465221365856) (lf 14295916739) (lf 14295916739)) (node (lf 1859763) (lf 7674701293364533772296) (lf 1859763) (lf 1859763))) (node (node (lf 118757994446996) (lf 1080992560946429963) (lf 118757994446996) (lf 118757994446996)) (node (lf 1531963) (lf 8634058110177997701172) (lf 1531963) (lf 1531963)) (node (lf 15101272277) (lf 1130507969470382092) (lf 15101272277) (lf 15101272277)) (node (lf 3227913) (lf 7453340366678639755276) (lf 3227913) (lf 3227913))) (node (node (lf 2617548835) (lf 981870487385358364) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 1116992771199893558) (lf 15235326147) (lf 15235326147)) (node (lf 1013430876934635680) (lf 1103490771094913056) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3350935) (lf 7453250302382673575962) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221666949) (lf 810733698323546123) (lf 7969885257028256448574) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 8855446054063609479208) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 130305886871749) (lf 1008922871475208276) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584211051) (lf 1103500669115629636) (lf 7584211051) (lf 7584211051))) (node (node (lf 7748434236364146507923) (lf 1035930175722176523) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 8634112148975479734316) (lf 12550840499) (lf 12550840499)) (node (lf 117112149942421) (lf 9150666050922397696102) (lf 117112149942421) (lf 117112149942421)) (node (lf 974935) (lf 7010429357724455305228) (lf 974935) (lf 974935))) (node (node (lf 120407060603027) (lf 7822194192156302082076) (lf 120407060603027) (lf 120407060603027)) (node (lf 1126004372998078634) (lf 9150639001836842729524) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610245001371) (lf 1130507970007253012) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162391) (lf 7010438369321756573716) (lf 3162391) (lf 3162391))) (node (node (lf 55528894275619) (lf 9150638988642703196188) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111747289221) (lf 8855392020763685584954) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927751) (lf 1130512369127571492) (lf 7449927751) (lf 7449927751)) (node (lf 3227987) (lf 8191264180520473935898) (lf 3227987) (lf 3227987)))) (node (node (node (lf 1155085) (lf 837761893560287243) (lf 8781650085962545086532) (lf 1155085)) (node (lf 11068316686594672508964) (lf 810742497637990444) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 1712331) (lf 8634058128869695373398) (lf 1712331) (lf 1712331)) (node (lf 1657386792661942320) (lf 1130534361910591562) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14295474325) (lf 116554944118795) (lf 14295474325) (lf 14295474325)) (node (lf 93091568025196665124454420) (lf 9150404814656219037748) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 103367511432038939215151126) (lf 1130488177992351752) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712106200) (lf 7453178237092054122508) (lf 16712106200) (lf 16712106200))) (node (node (lf 10478020867438799962124) (lf 9150395794262824747036) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4228341815) (lf 918834386253217846) (lf 4228341815) (lf 4228341815)) (node (lf 14832738461) (lf 855766400424722454) (lf 14832738461) (lf 14832738461)) (node (lf 3277089) (lf 7674728321559367811092) (lf 3277089) (lf 3277089))) (node (node (lf 774711505958748292) (lf 8486313014205142695976) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 4765294601) (lf 1116994970223149114) (lf 4765294601) (lf 4765294601)) (node (lf 9076870067985174806694) (lf 1103496269055787046) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277151) (lf 7010528450110397169700) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 548883) (lf 3309935) (lf 7305766428382346068006) (lf 548883)) (node (lf 3288670247) (lf 8855274917277769089064) (lf 3288670247) (lf 3288670247)) (node (lf 12175328511995280900106) (lf 981896875664425036) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 1925227) (lf 1103489672657010736) (lf 1925227) (lf 1925227))) (node (node (lf 253963) (lf 918833285130780683) (lf 253963) (lf 253963)) (node (lf 4228259887) (lf 918828888695078956) (lf 4228259887) (lf 4228259887)) (node (lf 16175079633) (lf 9150593986731289870426) (lf 16175079633) (lf 16175079633)) (node (lf 2056437) (lf 5903651732698609958920) (lf 2056437) (lf 2056437))) (node (node (lf 10805764245) (lf 1053965465221333003) (lf 10805764245) (lf 10805764245)) (node (lf 1107989974220062870) (lf 8855392017465150701620) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901719) (lf 1130525561388253192) (lf 8120901719) (lf 8120901719)) (node (lf 3162371) (lf 7010528436916257636364) (lf 3162371) (lf 3162371))) (node (node (lf 2080595991) (lf 9150503880653881835548) (lf 2080595991) (lf 2080595991)) (node (lf 499745) (lf 8486484158687564480566) (lf 499745) (lf 499745)) (node (lf 1585320401457250336) (lf 1130514567479771162) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424565) (lf 7674728322658879438870) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483134469) (lf 3473789) (lf 8781650071668893925418) (lf 2483134469)) (node (lf 792726454291169416) (lf 8486466136592473571368) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 42336231399437) (lf 9150666036628746534988) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023324234301610) (lf 909831586185822270) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1812127763) (lf 100062269456395) (lf 1812127763) (lf 1812127763)) (node (lf 131953275011240) (lf 8265123224305089069100) (lf 131953275011240) (lf 131953275011240)) (node (lf 14430134419) (lf 8855473106447699329120) (lf 14430134419) (lf 14430134419)) (node (lf 991349) (lf 7674728314962298044424) (lf 991349) (lf 991349))) (node (node (lf 1269787) (lf 6641584557038233780252) (lf 1269787) (lf 1269787)) (node (lf 34638576115755) (lf 8486511179185817124916) (lf 34638576115755) (lf 34638576115755)) (node (lf 1794139) (lf 1130514566540247052) (lf 1794139) (lf 1794139)) (node (lf 3195149) (lf 7453367388276404027404) (lf 3195149) (lf 3195149))) (node (node (lf 6644129827) (lf 9150566931048665137180) (lf 6644129827) (lf 6644129827)) (node (lf 14161633475) (lf 8855491097756464660534) (lf 14161633475) (lf 14161633475)) (node (lf 7181492323) (lf 1130517866417356832) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 8781415875692177211418) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 954848888546885643) (lf 8191264200311683235902) (lf 188423)) (node (lf 129205167022243) (lf 1080956277062664232) (lf 129205167022243) (lf 129205167022243)) (node (lf 121510062301381) (lf 9150593983432754987092) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449960495) (lf 1130514570432561222) (lf 7449960495) (lf 7449960495))) (node (node (lf 46732801187861) (lf 1116994970222805003) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388643) (lf 9150638997438796218412) (lf 12282388643) (lf 12282388643)) (node (lf 9003002018649834406036) (lf 137999045009434) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16712130791) (lf 7674512144379207122956) (lf 16712130791) (lf 16712130791))) (node (node (lf 119857237680274) (lf 8855211860285916020764) (lf 119857237680274) (lf 119857237680274)) (node (lf 9224227823600260169882) (lf 7896044233139708969014) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956933029609626) (lf 1103496267847827476) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293463) (lf 7674539170375017906196) (lf 3293463) (lf 3293463))) (node (node (lf 55528894341157) (lf 8043555127638289121320) (lf 55528894341157) (lf 55528894341157)) (node (lf 116561454579844) (lf 9150548933142830039098) (lf 116561454579844) (lf 116561454579844)) (node (lf 65428391780391) (lf 1103500666968145956) (lf 65428391780391) (lf 65428391780391)) (node (lf 3473749) (lf 6272631663363885400096) (lf 3473749) (lf 3473749)))) (node (node (node (lf 42334217805837) (lf 810742494416699403) (lf 8191291228506517274698) (lf 42334217805837)) (node (lf 97318390292645) (lf 9150395803058917769260) (lf 97318390292645) (lf 97318390292645)) (node (lf 1663175) (lf 8486511197877514797142) (lf 1663175) (lf 1663175)) (node (lf 132507124990160) (lf 1103512764549021776) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 99516339626117) (lf 1117009263874179083) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098977826827436180) (lf 837768493448773684) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 135804250415303) (lf 1130493675550572552) (lf 135804250415303) (lf 135804250415303)) (node (lf 958525) (lf 6272613637970259607564) (lf 958525) (lf 958525))) (node (node (lf 88521223397517) (lf 8633895967397272535068) (lf 88521223397517) (lf 88521223397517)) (node (lf 516127) (lf 7896161326730020814902) (lf 516127) (lf 516127)) (node (lf 6510338139) (lf 1130512368188047382) (lf 6510338139) (lf 6510338139)) (node (lf 3162407) (lf 7969930269934786052116) (lf 3162407) (lf 3162407))) (node (node (lf 88858040197222780681601030) (lf 6863008542915004121128) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 729159) (lf 8855491099955487916090) (lf 729159) (lf 729159)) (node (lf 6913040425) (lf 1103512761730449446) (lf 6913040425) (lf 6913040425)) (node (lf 3440993) (lf 8191120070829955956772) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 8191246172719034187814) (lf 1335429)) (node (lf 3288670245) (lf 8855355982071061905448) (lf 3288670245) (lf 3288670245)) (node (lf 15772262603) (lf 9150566957436944203852) (lf 15772262603) (lf 15772262603)) (node (lf 1630363545429098570) (lf 1103496269726875696) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 2214731789) (lf 98962757812235) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 8265096202707324796972) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 1117012562409193562) (lf 5839167571) (lf 5839167571)) (node (lf 2056439) (lf 7010510420318724866056) (lf 2056439) (lf 2056439))) (node (node (lf 14563942551) (lf 126450683117579) (lf 14563942551) (lf 14563942551)) (node (lf 8120623157) (lf 963869283015376948) (lf 8120623157) (lf 8120623157)) (node (lf 8120967257) (lf 1130485979237498892) (lf 8120967257) (lf 8120967257)) (node (lf 3252619) (lf 7674611223571009454092) (lf 3252619) (lf 3252619))) (node (node (lf 6375596055) (lf 8486457122796149047324) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 1008906378800791606) (lf 4765294659) (lf 4765294659)) (node (lf 123710025113761) (lf 1130525562596212762) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277113) (lf 7010483408616565243930) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 7969930285327948841008) (lf 9463472261)) (node (lf 96768365985928) (lf 8265123222106065813544) (lf 96768365985928) (lf 96768365985928)) (node (lf 1495239061920104460) (lf 8634040113371674230868) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 15906726093) (lf 972881980969123902) (lf 15906726093) (lf 15906726093))) (node (node (lf 10403094675) (lf 918836583665713159) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 9150566939844758159404) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 9150666047623862812768) (lf 1744981) (lf 1744981)) (node (lf 2040053) (lf 7969930263337716285448) (lf 2040053) (lf 2040053))) (node (node (lf 50031738724379) (lf 8043537106642709839900) (lf 50031738724379) (lf 50031738724379)) (node (lf 11584834534455804051498) (lf 1035926877187637300) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1558297154224275530) (lf 1130522263121756172) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3162383) (lf 8781541968785162420236) (lf 3162383) (lf 3162383))) (node (node (lf 15235063971) (lf 9150593952646429409308) (lf 15235063971) (lf 15235063971)) (node (lf 5704818755) (lf 918836585276473402) (lf 5704818755) (lf 5704818755)) (node (lf 15772442819) (lf 1130494776941264932) (lf 15772442819) (lf 15772442819)) (node (lf 3195211) (lf 7453340374375221149722) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2751602697) (lf 85768618082315) (lf 8781623061066245931070) (lf 2751602697)) (node (lf 1053944578930204834) (lf 9150638995239772962856) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 121509793800333) (lf 1117009263874310228) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194343) (lf 1130525565549002822) (lf 16175194343) (lf 16175194343))) (node (node (lf 10537312403) (lf 112156897542155) (lf 10537312403) (lf 10537312403)) (node (lf 6863008549520194945170) (lf 7822239241346715402292) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 138001997799494) (lf 1761367) (lf 1761367)) (node (lf 16577781943) (lf 7010438364923710062604) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 7527082315773431414812) (lf 1286173) (lf 1286173)) (node (lf 4094124061) (lf 8486340043499488362550) (lf 4094124061) (lf 4094124061)) (node (lf 14832853205) (lf 1130534358286712852) (lf 14832853205) (lf 14832853205)) (node (lf 3277083) (lf 7674566191972782178324) (lf 3277083) (lf 3277083))) (node (node (lf 95119098552483) (lf 9150359772062875484200) (lf 95119098552483) (lf 95119098552483)) (node (lf 12027736550504384708614) (lf 8634058113476532584506) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 135805726941383) (lf 1130496976098770982) (lf 135805726941383) (lf 135805726941383)) (node (lf 3424599) (lf 7453250305681208459296) (lf 3424599) (lf 3424599)))) (node (node (node (lf 95118293049477) (lf 954857684640038923) (lf 95118293049477) (lf 95118293049477)) (node (lf 130303739125925) (lf 8043600165833586163756) (lf 130303739125925) (lf 130303739125925)) (node (lf 1958087) (lf 1035945568885309526) (lf 1958087) (lf 1958087)) (node (lf 132506990543024) (lf 1103512765085892696) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 7822230220957683957892) (lf 1053959967663112203) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228309031) (lf 8043699249423435006004) (lf 4228309031) (lf 4228309031)) (node (lf 9076798002144061571270) (lf 1103478674856214536) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007277) (lf 7453205258689818394636) (lf 2007277) (lf 2007277))) (node (node (lf 121506572230797) (lf 7896044218846057807900) (lf 121506572230797) (lf 121506572230797)) (node (lf 12819316918) (lf 8486457137089800208438) (lf 12819316918) (lf 12819316918)) (node (lf 6376054815) (lf 1130525562327777302) (lf 6376054815) (lf 6376054815)) (node (lf 3326247) (lf 7010483406417541988374) (lf 3326247) (lf 3326247))) (node (node (lf 100616656707747) (lf 8043600163634562908200) (lf 100616656707747) (lf 100616656707747)) (node (lf 5436383241) (lf 8265096220299510841420) (lf 5436383241) (lf 5436383241)) (node (lf 8121016361) (lf 1130507971483648042) (lf 8121016361) (lf 8121016361)) (node (lf 3391845) (lf 7969849213937586257956) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 1597603) (lf 3252619) (lf 7231979454286396899370) (lf 1597603)) (node (lf 335909) (lf 8265096200508301541416) (lf 335909) (lf 335909)) (node (lf 14698504387) (lf 9150593979034708475980) (lf 14698504387) (lf 14698504387)) (node (lf 131407546245323) (lf 999895882152001584) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 3288473609) (lf 1116991671687872519) (lf 3288473609) (lf 3288473609)) (node (lf 1450033) (lf 8855392013067104190508) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 8855491117547673960538) (lf 6107619411) (lf 6107619411)) (node (lf 2056419) (lf 7969786148149640167432) (lf 2056419) (lf 2056419))) (node (node (lf 14563844233) (lf 136347495727115) (lf 14563844233) (lf 14563844233)) (node (lf 991285) (lf 9150548929844295155764) (lf 991285) (lf 991285)) (node (lf 136904298930391) (lf 1130493675819008012) (lf 136904298930391) (lf 136904298930391)) (node (lf 3482023) (lf 7453277316283856453644) (lf 3482023) (lf 3482023))) (node (node (lf 10625756950164884652048) (lf 8043744272225569259548) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 6644392003) (lf 9150593966940080570422) (lf 6644392003) (lf 6644392003)) (node (lf 1013431976714764496) (lf 1130496975696117792) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3440955) (lf 6272631660065350516762) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000375941) (lf 3506559) (lf 7969876249829001691198) (lf 10000375941)) (node (lf 58827831894059) (lf 9150566937645734903848) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510062301387) (lf 981901273710936148) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906480301) (lf 1130534361105285182) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 981886979388424199) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 1035922479141126188) (lf 3557187603) (lf 3557187603)) (node (lf 12544308436063486623764) (lf 1080992560946430052) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 991351) (lf 6051198665889813790732) (lf 991351) (lf 991351))) (node (node (lf 85232590831888008332066826) (lf 9150341751067296202780) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276715) (lf 8634112153373526245428) (lf 105015911276715) (lf 105015911276715)) (node (lf 12765570287405265141786) (lf 1103469879568367636) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3293455) (lf 8781559983183671934988) (lf 3293455) (lf 3293455))) (node (node (lf 12013887651) (lf 1116978477548732444) (lf 12013887651) (lf 12013887651)) (node (lf 6778691653) (lf 7896161328929044070458) (lf 6778691653) (lf 6778691653)) (node (lf 6778806309) (lf 1103486373316771876) (lf 6778806309) (lf 6778806309)) (node (lf 3440973) (lf 7453367395972985421850) (lf 3440973) (lf 3440973)))) (node (node (node (lf 106507) (lf 1116978477548142603) (lf 7969903274725300846660) (lf 106507)) (node (lf 26941055131661) (lf 7822230229749414133804) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707800064226900869260) (lf 9150666041026793046100) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211025) (lf 1103500669518282826) (lf 7584211025) (lf 7584211025))) (node (node (lf 117108525670547) (lf 1117004865827602443) (lf 117108525670547) (lf 117108525670547)) (node (lf 3557187605) (lf 819754094939258932) (lf 3557187605) (lf 3557187605)) (node (lf 52232641470535) (lf 1103458883646619656) (lf 52232641470535) (lf 52232641470535)) (node (lf 991351) (lf 6272586616372495335436) (lf 991351) (lf 991351))) (node (node (lf 15944730714125) (lf 810733701544968220) (lf 15944730714125) (lf 15944730714125)) (node (lf 4094074925) (lf 7822338321638029361206) (lf 4094074925) (lf 4094074925)) (node (lf 15101305037) (lf 1103473178237517846) (lf 15101305037) (lf 15101305037)) (node (lf 3473693) (lf 8191120062033862934548) (lf 3473693) (lf 3473693))) (node (node (lf 95119098552453) (lf 7896017203845363302440) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503909063) (lf 9150593969139103825978) (lf 15503909063) (lf 15503909063)) (node (lf 1108016365720846502) (lf 1103489671985922086) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440987) (lf 8191210140623480274976) (lf 3440987) (lf 3440987)))) (node (node (node (lf 94568470126724) (lf 1035922479140667399) (lf 94568470126724) (lf 94568470126724)) (node (lf 130303739076749) (lf 8855256905078282829868) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223437) (lf 8634112172065223917654) (lf 6510223437) (lf 6510223437)) (node (lf 974947) (lf 5682227753418909384712) (lf 974947) (lf 974947))) (node (node (lf 10256777044238822162438) (lf 119853479051275) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638307680295) (lf 8633995059783214399540) (lf 34638307680295) (lf 34638307680295)) (node (lf 9076798002144061472918) (lf 1103489669972656136) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 7986864223) (lf 7231862344203410636812) (lf 7986864223) (lf 7986864223))) (node (node (lf 990879889489084564) (lf 8633913981795782049820) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12819316918) (lf 8043744286519220420662) (lf 12819316918) (lf 12819316918)) (node (lf 15101321431) (lf 1130494776270176282) (lf 15101321431) (lf 15101321431)) (node (lf 3391789) (lf 8191102048734865047574) (lf 3391789) (lf 3391789))) (node (node (lf 100066833784994) (lf 8633895973994342301736) (lf 100066833784994) (lf 100066833784994)) (node (lf 729169) (lf 8855392030659290234956) (lf 729169) (lf 729169)) (node (lf 7584129065) (lf 1130514568553513002) (lf 7584129065) (lf 7584129065)) (node (lf 3539301) (lf 7969876235535350530084) (lf 3539301) (lf 3539301)))))))
set_option maxRecDepth 524288 in
private def p41323 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x349c1c891631b45478634786a30dd2089c6e082eb15c6073c5d1474386d247a43a182f3224a44e417d8d6a8e8744e417991251ad6013c12d86e90dda37748f68dc1045206c41138cfd04ae38348ef8df7013e097c02c8d270e4a47744128d470e8602ac18991e0a3db44ac351868f038a0bac17991250d2e1ba405b8d4705ca0c6c8f5c6e3168d47a617983690dda0dfc6c342c386d20b0a8f3c0b702a91dbe17b8d7e85870d5419c833b05860b0415d823b0edd479689c830a8edf1dbc891825b1b0e33f48f18d27227235ac8d0816f1b4606248ee8d47009e03ec3a3874d104620343a0877323c244dc0198ddd045237028f1c26104be37041168e0c8edf448c6c391e31b46458c69380950edd478e04e876fa3be013402c87230e4a208c412876f0e8644dc6ee91e11a4e098412f8dc1044e38328f0c6eb0dda47746a380d102ae05428eec6eb0dda47728efc6eb0dda00940138d271a8e477605b817302a5476e1608371067147663d287ad0fca14e23cdc3390e431c843cd51d78e86209439251d59b06184c6c750b1a162339a8e9c1150469474605b912a9a2b47448e98d1502b234628e9c16302b634f28e8cd411af6057c68d51c58486024c8aa8778a38347148e08d22a39f37fc2378dfca39b06ac2e881f4a397207c3b851c981f6358a8e3c09f013233828e2c26304be36e2393c81f0e4d4586028821122c1040e027809322ee040a053c0a70125470e41b879a8f170bec5d442a98ef21e2c15451c184ba347a8dfc6e9175e19245d451bd9bca174472751bb904a1cba388c7110551429634586f1214a205a8dcc8350e1546de3579117106b1bc48528834a36b394c23a8e6c905b20b437851b3808201fa8d8c1151a0d45d68ba8770a35f01448c951ad88d239728d5c46b1b2d46a639b88230e59469e22991a58086020a8d1c09904c60aa28d0c03700fd467e4a58961039e26e28cec6ed0dd2191c5f451538dea04548a9519b8dea00dc01c81829c0b38041f481191c092b263238ac8a333207c3d8519780a2014c6f15195834a09628c9c1ab03e1464637686a30d2e0c341bc518f8736138c1eb518da256462e00d8258a313458c6d051879c2a11bc7094789804a02543c4518588de395a8c1c059000603ea8c0c03b00b945fe027915aa2fb1cbc3c5c8250f1545ee1c88da8a2f30e446d951778e9645d640f873aa2e701840318d82a2e3208c3a3478980b2024c3c487228eaf20343ab516f8dda1ba48b5516d850645ae0dc8258a2d3081c0ff82f301f5459e0888d56a2cb063c07d516382de45328b0c02700b1457e114805ca2bb208c3b7515b81f61c5e3a5871722b31cec04951578ea645564128738a2a704440bf51518456453e01b805ca29b1bb43758150a2971d344068772a29303ec02c91478e8e208c39151458eca450e4128742a283013c07d513f88ea396a38dc71b0ee944f641c88039056200a89dc77501261c6c39f51398dda1bac89a41ed8dda1ba412a41e583ca005c0f65137835607ba89ac0bd02a91e2641187368e231e243888737012544ce0ab815902b6355c69d89d1807e01fa4e7ce5b08de399a4e6c6eb0d421a5c4e785750ade27344e8852109f544c60d881fe902706c4100471f8e3e204a897c56f0b1544b601e805ca2571bb43758154a2531a5c34786e4a24f1a7c34b85dea24b1bb41bf51238dda0dea890c67108da19da88fc6b90a361b920dec1bb037a1aaa88ec52921d5446e35c86fca233042418651178d7e1c2a88ac0e510531aec41451138da6444635b86e28e431c84413c8270de1443e884858aa1ef1b2c1ea84e490530b14176458f8de2163c87b8828a21b1b4c875510b8b1a44263f6871d8e3a20a43785107a1f21632882d0c70041440e29186e4a2031b2438550ff81ca43f635b82c705d943ee2c590f98f9643de41587eca1eb039c0bf50f38d72128c28e856501ce133a878c47d0cdd43be35c82c701da0bb2876c6d10a4643ae35b86e49037206c34547cd90421f32874c6b70d9e1b8a873c7e30fe61e8a872c7c90fb720dc3ed50e389ca1f243e9c8370fa54386376834906960b4c129478f90421e3a86fc69f0d2242b286ec6b30a0e125c25e50db9e62098c81a50d9808e0f420dac1b503660d3286bc34d21ab06cc12950d38d760baa868d0d121a617a42fd8c2aa1a730bc2f58c28a1a3309c61285f11841433e8678eb707d63ad2867c3ff07de3aca1a6c6ed06994336406874ca1970b1c17550c98de21fe4410882ca18f06d40db86aa89f311bc27c50c58da2160a861c4790cdd430605d84b4a17f157c23050bd8d321a9427d50bb8ade163a85cc55f08c942de31f86fc8dcf1adc37350b5845a0172859c0d903b6008227fc4ff0d3613e22cdc59b0df942c668385331a1d42be23484f8a15b159c37e50ab881242a629b90a78de21f6c852c837104d428e0dc82508fef20ac3fb50a184ce427e3788783102a20ba84ec6a10d2618fc84dc55f0df94266354869b03f60c3284bc4090a79425641b8834a1271a6c349852b0dc94246062814ea11f423c626850918e5423e2868513187142361ad8a9e929f0d6c4a7508b894e12a4010508985820d9c843c351066d421682c90490ba2404a841c1b9040942062b6907f893e14da83ec50f0a2e2e0283dc31b0646280283cc2a504cd41de2408485183d) (q (ReplayFast.packedGroup 6 0x4a46946928f88ea37f2946c3ed08d6380289fc2ff08f244fc1f6846b1ce14a2e39b88230e4638248b78df1246648c2944c21106024522943c28f05323762940c0af0602040a936c64d17dd0bfe93682ff24e711bc72b83ed08ce39b217fd27324da39ec34f86970dd21bb473282ff013e02540508e211a7239b48918e3d2456381c309833308d2395c2ee85c717d149be6f68e7b0d3e1a5c37486ed1cae49562f383838ba22fa217fd26d1cca0bfc8918e3c85ff49cc9368e7b00c201340c8829d01261ce441287530ef20bfc8b78e070c260ccc92a8247001a04f217fd27324da39ec0308191009a0a740498739104a1de46f682ff1c0e184c19981ab048d0bfe9368ded24e639ec0308191009a0a74049853524de388410882ff0cc60e0c73645cf8c2242921c1ce210422013437486ed04b20694234913b0ba2395a17fc29d01261cec40f877119b61ba437687110706096c12b81a5227607bc2e785cd05fd49be39c88250e261cdc411872d24da018402686e90dda48ac12a82591a72096c0d28025080f4a0c0388407026b04d4009526da4e64a04937912324c20fb49365285a44235ca937c70508de396c1f6926e9c7f448c71f5185a30a396a941c02500e94a0693985331cce448c3828e30a4ff173c2e690a4a4fb0bdc6f2527388da49cc736847707da395a93dc09f012a349293cc3ed1c6949de108913aa4eb11b473652738a6649cc23984771c9d49ce236853308e60fb472e52719cf6138c6bc526f88ce39c2934d2691ccd49b671e8e350a664902935cdb51c7e44cc199825b0286003412052698e0a399292ac3330c2614cc29a8245048e336c380836324a9499e6bb85331ae1499673d8533139d498e72d87051cad1c5640f8714a4bf460c92f52619c5a38f423785331c61497e6fb82971c7d497627180fca4b704747355259a496382292bcd9f02b2350a92ac1af035a4292929d20b24a347546cc524f9a5e34ec29984118c261042926c7051ccd492e3828e06a3070a548c1524986c64292923c2950666003c00881430816091a922c7051c41490e2718102a483119c718523f87e638b291ed22f051e37da91dd23b05360a746ee523b9be20a6471f518587ce3932270d1851cc9137e27084df214948e63828df68dff0fb4716439d865a0cd437f839c85ff0bfc85252378c262f5a89dd13b03e10e761ce839f2149206641588190d151cd603887350ee948d61b489eea45b0dac9165233809a08340148058a46338243da8dd4a39f1bd434b86a100c601946cf8dff239e11bc23384e30a02168c700858711e548be14a828b1c19460e14e8e08a2eb0be46fb5149809a45d43f4877503de00340029148a2eb0134395874f230507ce8ba81f2a45b1bac376836916a1489612d82aca2ab004c04991550e251dee3f4877a8f6b06cc91247a78f4e1ed2915c6e90dda09c412a51a9a352024a914c825244f1ce404951578666024c8ab813ca3af475c06852258dd21bb41378256a4471a7c34b91e88e4f1c9c3985221815e03ea90fc3330481487624f856d0a71486e0318240a42f195c34f86970de6485a90cd12b016e061290bc5dd242b11a433752138de61ba4376920f84b20a1a902c8390f3b20ac3ce42c3a40a34f41618207241e484601c805ca41f482c673520d8d461a5c184520b844a0b0a904c77b0e6b1fa439a520585860c74902520784f646ca902c0c90d461a3c17686e9058648143068b46a40b1bac3748b270d1e1a5c37285230a562c6c2c185751b2d480e34786a305d91c663bd80130fd21c62900cd9107da362a8ffc015006e06140a951efa3e247ba8fec53923ef20e43eec82b0fb947ce32185dea3df0b0c37683790d1e1bac34b86e906460c645d88b910dca148c2958b870b0615d471e4a0d8e7e024a4ffcd87227235aa161c6e90dda0b0c506836913fd440e3ec87f3107d1f2e41587ca93ff448c4ff4a3186a60aec19c49ff9b0e44e437486ed05862834351869706a228c48ed830b13fd28c637486eb147a1a3c35186970f4a1eb4420830b13fe440418d857514ae440c51842c385862ebc89191ef23e647dc8fdcda3072238328fcc6e90dda09628fbd1390dd61ba4376815522c6006c05b82590d1e1a8c34b86f30dd20a1418582ed14fa0c4c53551f584b237da8f9d1390d461a5c18591f18dd21bb41b491f4a3df47bc5d7c2c3224647c45d783691b0d47ae0fd8308975f44e43518697061647c43748baf055629f41b491eb1ad52ebe8f883690d461a5c185868f0dd235ac8f586e317462ec42fd8baea3d71a3c35186970dd20bec189831b1bba089c17591eaa3e31a3c35186970dd21bb489191f322720c2c5ac836b1ad60bec1898ddd15e2089c17551e98bbe11dc2f142c38dda0dec8f482c323e247ca8fac36b16b147ce6c3868f0d461a5c37486ed06d62d64184822705d61b8c578831f17e147c634786a30d2e1ba4376913906162d6418d86e317e147a6161912323de096c0f691390d461a5c37486ed06162d641b58e0d23d237da8f7d12323db361c1c38d84a3c3124433942c38dda0dec16147438d8e15c438542c386d2361c89583690e86361c89c8d6b009e096c0f68df7047647846ee91370eea1fa43a782c30f4a1eb442080a901f603fc0cb86c70e15478612d81ed1bee44e435186970616478470691e984be) (ReplayFast.packedGroup 6 0x10042038061009a4a9c058821922de48f40498739104a1de43a98db7230a11b471a5185880204d403083330286050400680ad02ae090412d825f04ba11b46a88d331b9a011403f4db7a2de11b47004219843236dc09a840104724a326dbc21908024a3c10c9249230a37c46db92a2a30b100420392492476461410c9249026a3824948929ea30b4a9c37486ed25090866200840700c20134924923b01261cec40f87710e7220943bc8753254e0f4c10c91850666377471f82110ba2464a8c2c6970d3e179c09a80610dd61ba43768bd7028605045ea800d015a055c32682411aae461412d825f008e01fc69d42198d2e492434f83d30bce48ec2008407254e04d4030804d0dd61ba437682191bba37dc71f82110ba2326489d81a50c8e491612b825b0e2108662009249080e0184026923b01264a9c92282191bad491609a80b108024924922840700c2013491d80930e7220943db92a70dd21bb423592ab250b4a1412c52ab9c1248e466b52458d2e1a7c1e985e70dd61bcc3748de90ce639c42e892451935492620083f32491101e0c88406a553172c8c95285834a4a12953d12301624a9c2008bd99c3211ac5ec52a7816210042368e18a54b0ccc1808b50a5471c146f6528580c20134049873b103e1dc409a821103de0bcc91652458c8e32628cec66306092f6670692451c4910463238bd8860b1bac3748c9f0c9a326a058c0b1060a06448918407a33a4a2a182c0b1080e45bc37683f325460dfc179830500c201349399275052e024c39d881f0e964a142348410a50b013494252a387e602c4203916f026a4a36946924924ea4a3c94fc7051c994a3e71a84691c5949d69248e7108d2396a939ce0108d237f2924c46d08ee394a91bc47924e9393637586e90dda395c7038e7b08de0ccc91b8e6499af04d40308e7b1c0e49cc2068e6481631bb41bd80b0882348846b7440d873610421cec6eb0dda2f442b88bca81630fb40588191251611d471640b187da101c8b780b124be04d4030804d0dd61ba437680930e7220943db8cd719aa37dc7168e3f08de11d47188e3d0c2610341ce8bd699af101c8b780b124be0184026809307da11f409a86eb0de61ba43768e4d0e0a02cc1998bd70c8e19bc5ec40b3a51e381a058c40722de04d4030804d0dd61ba4376847908e611dc94583ed1c5a335c6fe8e571c9e0ccc14a8bd7012618543818739104a1d4c3bc81410286003405980b124920902945c191032638f211fc47d0dea066c2c385a3047d48fe6d182951b3d08fe37586e90dda2f44645823f06e637da203d123080d07ce0f980929cd70a4c89b4cdda52e38f2203c401080e38d4234923e880f100466e81350dd61a7c34b86ed08d611d423c8407251a37a42f385d106d22f5266ec4011cd648ec66e926308d2465673687051ce1337634f869707a6179c94f819100c20134049873b103e1dc409a86eb0dd21bb466e85d117aa0ccc1b887051c0e46540fa4cdd8322018402680930e7220943bc8753026a1bac37486ed1cf63374738928b08ce493419981ab17ae05040a18241248f185438180b301624922735c191080204d4030804d08e611b423b8e5d1cda37a4729839b0532024c39c873b104a207c3a987b10b96463c1eb8d7307e2135c9238e6aa54320943db440d882210346fb842d2456349a923c11724ad393639c88250ef21d4c0c88061139e4a2c9238e4ca53f37b43828df09c9b1ce441287b70ea6064409a8061139e4a2c2068333085210ac21681411c9a34ec0ab929d80860202690cdd72456348294dcd27245637da92bc6a30d2e495c184810ca4af064403086e90dda006c05480b504b2050c09f833324ad4a66049917701f94a5e2358e34a52b14842d3519d88d6467217fc65d0c922eea09ac2ff08ea4a5409a91231c594a561f682ff08d604d48ced1231c692fae5dd864917dd2eee376919d17d52ee637a86f300ce10b423086e90dda2eec3268bb8826b0bfc09a80a125270fcc946c46b08ea394a89fce5d1ce2184c89f528188d6386293fc46b24ef34cc9158e00a4ab38249158d3a848b1d4c3bc87b7048944fe1e9869f0d2e1ba437692551bd104d617f84710269371e2488676826b04d414a819105fe018402680930e7220943a987790f6e0fcc89f82451b8d33460c880612501333623a84791cb5091619982950322018429a92470c26103c1238245085200340d481af035a096c380813d02ae0d8c03790a5199a334468fc041010d101e23584791ce104d617f847105fe04d48b7928f22de4a3209ad13f053a064417f9291026a101c68f8dc788ea393a68fc2ff032201846db85351a3d36de23a8de29a3f0a7402680930dd21bb412a825904b606940d984750e76207c3b8873710461da414e804d19ae384c6e382110052074c0f881ef05720d6493f4407853a0644030804d0126101c6ec82198e6e208c391804d0dd21bb412c81b31b6e00a410c8058880f013437486ed0ba20fb423582591c32069493b413580c2013404982ff0dd21bb43da922b04aa096412d81a5026a11d47278739104a1c4c39b88230e5a01840268dc71a5a00a4203413580c201340498739104a1c4c39b88230e5a347c0148dc91bca34841cd81349b9301342e8820d2275347e39c88250e261cdc411872d00c201346e48d1f0736009409ac13500e1))) (q (ReplayFast.packedGroup 6 0x378c04f91391b9907ce011847307da119c2389194805711c4208402380ae482c205802322de34cc89c91930816008c8b78d330dd61bb40aa80b70152006c1b98bcb2272460c026802b1ae235346ff802700c60666049804d0e6e1cec411881f0e461d2c6ea402b8816008c8b78d330dd61bb40aa80b70152006c1b98bcb2272015c905917723060134032809300ae482c8b7804d0e6e1cec411881f0e461d2c01586131a86472401382f300b2081c0ff402b8e6e208c391804d1aae009c111805880470dd4205837300ae48ec01191390056065405884751add00ae205923b06e60dd40cc802380ae36646998d851b1e362c6bf8065004611d405840238422027c02b920b009a1ba437680930e6e1cec411881f0e461dc40118d59060207cc0f78645034a4912011c211013e015c01180b522c234f2011c057009a48cc02c8d7d004600ac0d98021074236221bac40b06e6015c905837522de34cc89c8bcb2326460c8b48d330dd61bb40aa80a92272015c905804d23120194049873b103e1d2c8c291ad0c2649c407e51ad809a49747035185a30a35e28c4c04d1bfe35c4732806309c64a628bbce151be6184c712437580ae0dd4058916987da4a4a1bac373081648ec1ba81998dd61bb40aa80a9003644e45e586e90dda09640cc437587a61a5c34f85e700ae1bcc6cc8d8f1afe17448b480b108d619cc1ba8bbaa2d3174403280571b0a084404f804d05ee07ca6e6d2891add352e29890a49797027404f918924f5102e1b98057009a1bac37486ed08da11e423b840b01622f2c89c8155003602a405b82591b920fcc7098e4f1ade352c032802701261cdc39d8823103e1c8c3a5916100b203ec6e68de29b9348bc91e8df29797015c236847724010dce02b920b06e62f2c71f8dc90c2638c42378e2d08ce49e26e4cbcb19ad101e23a84069a67015c9294bcb80ae482c2008bcb22de34cc93a92730c2645dc8d68e4e9a670dcc8b78dc922721bac3768155003634cc34f869707a617726e4c057241636446cc846723a92f2e02b8401252602c41b9920b0dd61ba4376923b179649d46e4913902aa006c054825924e6184c8b4917788de119c72951698332102c2348e4e9b9336442348d8a97970dcc2008bcb08ce46525e5c05701620dcc91d920b0dd61ba43768dc92272055400d80a904b2066404e809524b22f2c3098dab22c634ba6e4c05724161ba43768d991afe363c8ea80650f6a48ac12c8d7d1a32069404a8dc889c31c14270419980ae482c026819900c6024c39d881f0e9645dc3098de522d235c28bbc04d1af245a46f84199809a06646eb8d6300ca0c0404991772391464e0ca8d791ae246163098d62a2d30c0407d4bcb9b6a458c69d46ff9c1217446eb441180ae3664203c7051b2d0dce23686ff080e11b420580570dd61a5c37686a108e611e423b80b108220fb46c892371cba44e40aa80651ae6140405484e317960dcc8c2441180ae11e4058847708da102c02686eb0dda10446c58063052a44e40aa80931ade02a439b873b1046207c391874b01f645a41808de2a30b0dc40814d338d461a5c185820497a70a646eb440788da101c37fce3508ee1bfa203c46d080e102e02b809d012a02846d78d3322c63642203c05708f202c423b8407052a018c236804d0dd61bb404987370e76208c40f87230e96102c8b483ed1b2248dc89c815517a635ca8b4c057009a1bac3768d8b227205546b7801b015202dc6a580271bab45a402c4dcd840e0bcc0ff4bd381524972205c40700c60a5402b8479016201340498739104a1c4c23b847308da102c1f68de917a63972205c06300ae482c02686eb0dda362c6f18e4f02aa06ac20580a9016e004c0138d4a9b6f0c04921440788da101c8b78e0108ee0fb42084cd780ae1bac37486ed1b0e04d46fb440799ae015c239847908ee101c208819901620a645e94cd7812a028493b4bd380ca015c02680930e76207c3d883ed1b2248dc2e59139231e35ca208c0570dd61ba43768d8b026a37f2203c0570dd61ba43768d7f026a375a0ccc0570dd61ba43768d8f1bfe04d68c58154816306540cc8d772272365a02bd123082204d4058809f012a028402b84070dd61a7c34b86e908ce2f4c71f8e3108d24a3c30985dd0b8e32625e9c411066604d4058809f012a028402b84070dda1bac234868f0d3e1a5c2ee86e317a62f542f58bda97b3377471f86eb0d3e1a5c37485e71c5a174464c44118162027c050805717b202c404a929b01620254050927f026a02c404f80950142015c203846907e6498a203c6eb0dd21bb470c8e351ce249dc199870517ae39b430984711cb9015e23680b10142025404f809d026a1a3c37586a30d2e1bb470c8e351b5e49dc199840700ae281c1138dcd05d61b8c5758bdb05ca1b8492d8d5080af015c05844079c6a1bac35186970dda37a418482f716a10866906922c8163448c2008135043245bc94691851b6e10042038061009a4a9c058821922de48f40498739104a1edc09a84111c6a38fc2069240882346146db8401080e018402692a7016208648b7923d01261ce441287b70ef21d4c09a833302860504007800d015a055c120825b04be0974208806108d6119c66b924f0e0a01fc6ab80451ba9104637686eb0dd22f5c3798673082239c28c2d2a7043245bc1c38df69b6f) (q (ReplayFast.packedGroup 6 0x1ba4376802b016605040c8928b1c6237746fb8e3f08ea184c2f38e2d17b2174409c8be8816702cc6c38479016102ce23c928a80571a8c34b802b062202cc0a08241048e0cbc7188ddd1c7e35ac30982fb08f5121e0118cfd07a61bac374926100ba00e401b919b1a2a26aa23dc3d30dd61ba45c8847524c10cbe1978e670e0a11d4732432f8d461a5c18883d3065e0e7617b8328870714cc93383011bd90cbe19986eb0dd21bb45a88b590a66184c6668e7a848f090405986a30d2e00ac188869f0dd2179c1238e311bba38b471f8d6b0ba2184c3c542478d2e02cc34f85e704820504351802b06221bb419982471bca35c473391bd06022d5a123c24101660504351869700560c4412342c386d625a2123c333048e1a5c34f85e705860ca617c8d6085871ba437683011ade35e48c28382848f1a5c34f85e70dd21bb45ac8b570c2637c42e58e5a848302cc0a086a30d2e00ac1888df71bfe375c6b18e090602090423a924a83df36e40d381ee8483382466986eb0d3e1a5c37486ed1bfa179c37f8b57171e2ea4198832b0a6a1c042e740b38d461a5c01583110166361c6c78d8308ee35fc6ac83010586185466786eb0d2e1bb435084791b1614046cb84e3169e2dfc3818329065e352a059c02b016611dc3518697062207cc8b986eb0d4211e42808241048e38c46ee8e2d1c7a35ac271853305f62dfa123c6a10d2e11e4280846d0dda0ccc123922d24ce0e746f28e4f1cca0c042718b4e873b1a8434b85010dda499c2998ded1cae0c045a784dd024239d2123c6a10d2e14048cb86f50b460e749338247015e37947278e650ede36da1cec6eb0dda2d441ce8ded060235da123c53324ce37b46d99237015e0c04052915a84831a8c34b831100461bac3768cf119ca33f485892a481671a8c34b83111bee37fc6eb8d63060211dc6b186eb0d2e1a8423c8dfd0a02381c271853316fd00ae01580b30281084671e8da30dea1bac37485a31c6a161c64541999cf61bd42d1847b1ce1050692882c2816700ac0598199022a02cc01581f322e6084423a846b232e05047188de51c9e1dbc73380930e76207c3b8927d2399050634b802b0d3e45cc0598199042211d42f3846b0ad607cc37486ed028237747168e3f0ba2184c5ec8be9026e454c4e04141a32e1bac37486ed0666091c1208bd70c2636d405280930e7220943a9877924d60502123d13f2369090619986970d3e179c8cb86e90dda0904309824517d2209439c8093014a36742e88da8848337c46da81ab014a024c39c88250ea61de4120825b226604f40569166842308441e98469048e1bd42d181f3090e38f46f68e7b1b6639b47268051014a48a412244878dd61ba4299928d08f6368c71f85870c26322a23dc6eb0dda0ccc3828bd10b0e36d2108c47b08fa0844123d2691c6108461088e3d1cf60ccc309926e84231a5c34f85e70a664a341088bd90c2638fa108c6eb0dda0ccc3828bd50b9637c20ccc0230dd61a7c34b86e90dda33c467e8d071a260ccc3098bd7216211d42f383831a0500ae015802303320454673419988f200ac0118211033204546874211804646c20ccc477232e00ac05981f322e60664412873901260454299847908da008c37a86eb0dda33f46858333090e2f4408b859e833311e408a87790ea614cc0118cf119fa332c0d58333048e06640a19247028100ae23681f3005636441088d7a805711b405981f308f211dc01584110ede1cbc6d980a5246d1dbe72e80a51b551cbe199840b0dea168c34b86a10a660e74322c11909ed104671a80a51b45102e0118ceb014a342a059c40b1c12008c67a92391c0e02cc2358e048817008c67a811508da38040f98d9f0423029401541f383e60a541498ddc83e72f4c6fb402b88ee465c23c846d22e6024c01581f304221dbc6c3421188ee465c049873b103e1dc423c8211040e0dd46ee92a91c590dd6179922d24fa14cc17b8dec842311dc8cb80930e7220943bc875308f211b4156825b03320ccc71a83eb1c5907ce23b919701261cec40f8771042235fc0f98d8a842311dc8cb80930e76207c3b88739104a1de43a984790d461a5c1848211040e44dc6ee8de51bda0dce299922c842311dc8cb8479055a096c0cc83331bba38b40f9c1ab0b9607d20ccc241001a06ac0a18de50a6637b202bd2230cb500ae39e880d0fce1ce441287531bee37fc6c18e011c0e367c29985870af2135c92b4023a246015c02686eb0dd21bb41b980231b0e27fc89c81551796006c054802b1c6211bc716847308ce11c466b825924be38f403181970816024a015c057004627fc6c386eb0dda0554054801b06e62f2c8ef920b00ca00ac6ee916f1bee37243098e3f0332065c23c8e3c833301340cc402b80ca015c01189ff1b0e1bac3768155016e351c8a6815706e62f2c8ef8e0d22c21c94412872f0056065c0c48e3d1b464a5c8b18d27085a01ca015c3730046383402b8d870dd61bb40aa80b71a8e2f2c8b0872310461cdc1468065009a024a011c37300ae008c0f9916f1b9211cc10884050056273c23884e080571bac02686ed06ea00ac0aa8bcb0152119c238840b0126018c02f8d631c0e348c8b191ce8817013439d881f0e960fb46b9925d1cd90dd689c802a83e7008c02b81f3042311c405841f386e64a1c011846f080a015c0f991871b16) (ReplayFast.packedGroup 6 0x344c67a861306662f5c4648245104a1ce4049846b0815086623c80a7805645bc8b980230dd61ba494580a719fa38c46fb8da31c7a08ac29982191c7e497c3098903090e38b420687b7104a1ce40498097229e349a10cce3d004633f46d1916f08da11dc71a84111c5a08fc2c3805301261cf440687e70af2138c26c8d6b023238e2053c02b22de029c7328dff066649340118d071cca36ac37a86eb0d2e1bb4350846d08ee168c72e858717a215d45e684f702321402053c0a70287050c1c48db282871c141c48db4814f4a2c015916f22e61a3c37586970dda11b405384770432091c11582ad04b61b8c1828143014a367c6d983330a662f6c1918a06860b0e246d7414381261ce441287790ea6050c1f58e56828714cc0a183eb1bf9050e199921f001a050a123c295247e381c7008533047d086637a85a30dda014c6fe8e571ca636a419985871185029e0118cf50666091a015c0a7005647b2053c02b00461bcc030821919fa38c46ee8e0d00a20a343da8b4b060a11ac94b8673169e2a0c0534b4f9c7e377434f869708ea179c716919d0ba204e45dd4305860a2d2e23c8e3d0d461a5c18485331bba008c67e868f0dd6048471c86e50dc22e5417d81151ad52a0e39d881f0e9604546b580af05f603ea3dac219005647ea3b7c6c921490c1671e85331c7e383434f86970de619c42ef8661060908663b7802b04322a0c1c386f308d619cc35186970dda376418482f723e20da43da40b386d202ca541c3871c4911ee37486ed08f60dc49368bba88f711ec5d545358a6a42924e7c4750bcd08663b79269005608621b9c02306e51ed63238b5a8f5f45dc8f8478b9c2a0e2c6d5476f80561914015847904330e1c10c472f8dea1bac3768da11c4214cc23685a31c32161c1b48bd08c8b0e1c70a421984323882270c6f50de60a140c083830666138432285330e030e2c6d946458dd61bb4541838b04be346a270c6eb0dda36846928e2102b614cc4bc4407804633e41c58cea843314cc10c43839be60e2c6cf43759c6a38c437a86f30dd2349c2308181085a056c4c54331802e0172197c6f30cde39c469d842d21a10666299870503310ca62d38582848f1bd42d180230dd61bb48588d0f1a1633ac2c38bd081671bac37486ed16b22d442048b4a805702cc1238d871b32101c0158247016636646bf8d8f1b0e48ac37a86a30d3e1a5c37985e71b16174419483111ab20c0438084610e0a46aa194c69701661a7c2f382471b3235fc6c78d87005648ac37a86a30de61cbc235830908c20bdc3c5424781661bcc1238e3f06520f4c23a8469224e4984947866f0cbe0c12194c02b0472091c94d87b51b8200bc6ee8051016638fc718806124761bb43748259034a38b41cd85d1065235ac057818f00261c4c41287390f5e024c8c7809b19b90ca66ee80b31c7e38b42e886970d3e179c0118cfd005608e494d8e310dda1ba412c922b0dea1bcc197846b08c238d40888115085a060c68a8988848f018405986ed00561ba412a825b24561ed411c86a30d2e064419483d308ea11a412383310622449c1ba84e11ccd0dd6379866f0dea118432283750ede0e0c18083050cbe37a23b7c70108f719348df43759be20c043758e7124aa49942168b62848f008c1238d06866300ac194847524561bd435186970612044408a81831a2a0dd43b74247804633c402882468653064403080b324761bb401586e924561bd437586a30d3e1a5c37985e708f60c44198856b08d611841948cd91bca35c473391bd1cba34bc1808b8f17522d5c5b4809b0656334437fc49f21550ca637986f52456118437486ed04aa096c12c86970d3e179c8cb81a504721bfc3c58329060235cc68b837117711e2e91582390dd21c044e78d210f1637a2380c6eb0dd21c045c749cf8dd217447298d2d0f1710b43268b6a8e032ea42048b688dff01846bc8e7124aa48c472d80af0dfd0cc60599269016601840c8869708f61a8c1888331070648b2198c6970d3e179c37583311be2378c6f685330b8e2e3a198c6a10d2e14043758331171e2dfc2e492711cb50cc637486ed0a6614d473d8cdb0b922ea45ab861106620cac38090a488f71a5c8cb86ed00561ba412c801b04aa096c91587b504721bd435186f30e5e11ac230847b061204340888119022a15fc0c18d150ede0bdc6908deb1bd236742c48985085a49f23b7c6ed06d225a2397c0b30dda00ac3748259065e008c68983738e0a343a059c6ed00561ba412c922b00461bd435186970de61a84236846108f211dc0598d971b16361c6c78ce71afe364468c832f085a0c446ac85010602138c5b040b3805611dc23c86f30dea48ac23684610dda1ba412c823900461bac34b86a1016633f47188e35253638f4716832f085a14cc6b5850109c6300a059c061016611b4374802b0dda095412d825924561ed48cb847908f60cbc1b98de51ae2393c72e8d2f1cca0a6418080af0e2b138c04d810286e711e434b86a30622465c030922b08da1bb43748259034a095412d87b50c8a02bc1b98e6d1cae374c69c86ff873600bc216809b00ea004c38a87308c8b1bcc37a84610dd61bb49338d731a2e10b45da837116c511ee01182471a0d0cbe00d86a30d2e1a8418486450219091e0118cf11a1633bc6708299005e10b404d8241a35201d2015c69f0d2e)))) (q (q (ReplayFast.packedGroup 6 0x50c3098d12806700ac89c812f00461a3c37586a30d2e1bb4188803322c645340aa816d003647e40f98141012627fc67e8ddd1a4e351c6fb822d23c60bb46e0921305f60662049c6eb0dda055400d91f9015245340b69163025e47bc89c86f50d1e1bcc3508093073a02c4080846b0242133c0d28463042249a20d2c01d002a0f3a080c39d020106661728a5a828300ac0199163025e44e43518697062247bc37a86f3028227fc7188ddd1a4e37dc3098e3f08da0bec71a8461085a08544f841418dd61bb40aa801522c604bc8f7913900ba024a080c1990dea1bcc23082111bfe35c472e8d2f00c6065407d809b0e2d02c637586ed02aa02a409791390dea1bcc236846108f211dc05880b31bfe35c472e8d2f1cca393c03187148127008c37a86f319e2341c6728cf50602184c0598d1300af11b42304033805600cc71886e90dda46340328da3025e27fc0c48ddd227206643518697062247bc0f98df70c2638fc236841101261cec40f874b05f6050407d403380561ba4376918d0d1e00ac89c86a30d2e0c4401982ff0dc6015c11682072476069410c91d1024e085c89c8199025e47bc37a868f0d424614108819505f20bac248914d030a114c269852d09ae04043a6880d0ee644dc0f742198d3e1a5c2ef812f23de0c1410c8e66860b474489c812f23de1bd4108914d030a01f415842ff805644e43518697062200cc02e80390dea1bac37691fe8433191c23d4211a30a02cc1808dd70c2637c202bc46d0422081c02b82ab03da069601591390d461a5c18881f3034a085e1c48daa834b44e40cc86f50de6019410b81a5032a0be4059846123ba0bac89b87750fd20862175c3891b39086639f874f012603ec0558d41014a354202bc6e900ad085e1c48d9e842300ac37486ed231a00ac89c86a30d2e0c4401986f304220dcc1564211805644e43518697062200cc0fac03b216906961c48d5a8333013c0288d60828302a48954033825e47bc89c80230dd21bb46788d0719d6339414c818b060200cc6898613231a33d2051c01b225500ce032805100461ba4376846d0816024c39d881f0ee200cc0fa81a50356096467a4033804611dc2e58d02805700cc015916f028211dc6c5846d07d63642019c02b22de008c34786eb0d461a5c37980a3006633f47188df70422383410b82290dc6370414182eb04ba08642998e3d08f238fc30981988433298c18f8ab6842f00cc01580a3042238348b78df71c62008c67e86a30d2e1bcc37481150616086471f861305fe3704141825d042e275217fc023230233f210cce0d22de37dc37981ff03623704141847904ba085c4e68e3c8423008c17f8cfc806700ac8b7868f0d2e1bcc019821906660c1419682290dc61914108846b0cee11e41c386e90dda45dc71292810cbe2fba108c6a30d1e0bac19983871c4214cc108430584320ccc01980a3005645bc3518697065a045418583050d461a5c185922d08f2191437685330652388411089ee865b00cc011838719f10866015916f00660e1c6f940338056028c196916f032200cc19a822b04321bcc1978373a29e0a1a197c22b065e0aba19ac33300461a7c34b86f30dd21bb46838d1306e6184c23584750cde17745f54033814600ac8b780230d1e1bac35186970dda33d410c8db9022a358c08d804f015e45d491082eb0616350c3a3803305ca208c5698adb0e8204dc068432f84561a8c34b81150616485c101432d8056028c0a182ffa2a20bfa194c2f924cd0bfe115916f0de6086414382af05fe005c90b820085ff08ac02e421984561a8c34b9131022a0c2a108c6eb0dda2f6c18f8aea828711dc0118d0308da0fac68540a781ca480a051c02b22de45cc01186f30dd2029c0a18cfd1c6238346fb80a31c7e184c0cc805d007200ec01b919b0506470468a894c833338fc8b78df71c1a008c67e86f30dd208a43388dc10506198412e8acc814711b46d181871c1a028c8b78dc908ee38b402980930e7a20343f38df719aa1bd437586ed1c6a11e42d18e3d0a66161c1088bd10af21854196833509bd050e053878b043206642358142848f044427e423f8362079a0ccc2190056029c203819122de3724379819907060ccc11f837504520a0c17f82470dea1bcc04191a108b605fc1d080e7079d091e015916f014e0e0c19986f50dd61bcc37486ed08c2091c45f88c9081222da123c02b22de029c203837504521a3c34b86e3040e08641c18333032237248b9824703f60c161c387ae85ff1a3c37982830d2e1b8c10391730d3e1774182824723421bd40bf86eb0d2e1a848a9811f09fa0ca2123c6f30dea118419782ff048d0dd601580a7080e45bc1c18333047e01720ccc38303321c04710421988da0862123c24706ea368404c8d1a86eb028c04b8d24860b014c8bd8e12848f024c39b88230e5a091c6d08dbd1a4a056c017826100e1091e8e08710847f1bd437586f30dd21bb401c8037233600f468a846312f225fc2048972843300ac053840722de1bcc374847909c21cbc01b82190cee196a10cc05d03f648b42999178814f029c235823f1c6200ac8b78df7043238fc309802319fa08ac6d1914f06e908fe053846b047e008c683802b0432091a11fc0a708d600ac8b79173014e086411f82478de619bc122c22b056508fe0c8916f24be008c37586e90dda) (q (ReplayFast.packedGroup 6 0x339e2ad8cda99cb15443dd4ce38f9615c4670c7ed0b15337636c81090a3a13ea66dc14907393366300891699af15bc29d4bcb80c2019424a84a51795335624c8cd38fbe33463e684be999f1a2c2694ccd83ba1f1a665c85901ca22625f7c0f106612fae2a8882697d311f42c54bd98a2612fc25e80c9076a2f560c28465033611f42c84bd3894a0d3a418c83108712f4634686fc979b1a4c37e4bcb8a7a24025ddc0f305dd2ee60738406976b0a941344baf82821e825c7c0cf02d12da63e28b5b8d1e09aa5acc06500be120421b4b5180c201942aa855d120220844744b4f849a102a5a5c6330a792a0e41382bb23860cf2538c24d05fd27fe23f843693df09344eac2c705fd273615d833c92e718dc4a7c9211192245a481c06500be22fa464c06500c620aa461c0f305e122fe2418436916f018402f883786ba20ce0ce816690630f0c48b482f80ca018c31a8917124220ae2d6861c904b073c44c4823910218e437e4821893214f23d9c5790ebd002602887b323321c6c8ac800903e1207e2ac8372903b063c0c981911f15024e016804f012e207404991710e5920760b18070903716c419448178ac2061240acf3f0ba23cca407c037010120362c084ab069d201e05e814c88c718fc23148018a8a42423fdc0c3058e05323fcc4ab0aaa15ec1a747f3816e05b40a645d783ca079c16482ec82a305340a880c5069d090e12e81a9048506662dc81988ba7174c2eb86aa8fe3158c88d47e98aca1bf23f3c3ad07561aaa14ac063052a455a3f1c3fb1f7d1f66246866e8faf1cd43ef85368fa3430c2cf47c7858a434a3cdc2c10f351f0e0bd86fc8f8318dc1c1466d8cda1bf23dec29722b11ede2b186fc8f5f1ebc15847b586f61ec61be82cd06991ebe31d86fc8f5b02d408647ab80920f2a3d2c02700b11d960cf807323761d923ccc751079d0ee6390833683ab0ee40ea473180e2034438087308f2f18d41c1479585760cda3c5c43100e51e1e2b184068f07172c79945898b12067a3bfc01f07991de686381e68eeb1adc37e47718976034a3b6d20900e11dae86381ea85531bc4269424385160aa41214767a192170a208c2fb0822452c05747638c6213323b0c3a107991d761d083ce8ea718e414240fb810203ec0d14751874e0e94355427f84fe1bf23a7c4b106e51d3641a87068e9719142c54747886618b4268430f89320eec25e4307860e1a7418740b1803202c2120c05f04811d16028913a8e8303a4859473f80c6487a39ec56b239d024e0c480928e77017c9414059809a01622e1c6b10b8504f6030813c80eb017c03a424380c6090a09fc061027d01c602f8070881f019420743d780a60f5a0f8c05103e103f602780fc81ff013c07f407380be01ca173c6b505cd130e35984c289831acc26044bf8d6612fa25ec6b309791ce61ae894e8e6f0d6c83c47359042206a397c8210fad1c5e41087f88e2b20ac3de471390561dfa387c82b0eb9121e40f84868e03207c3a2447b904611ea378c7ad0f551b963d687a48dc71eb43ca468f8f5a1e1a345c7ad0ec519163f987f08c671fcc3f146318fe61f62317c7f30fa118b63f987c28c571fcc3b0459b902a201a2bcc8150f81154e40a87fa894320dc2504551906e20022a7c7e9101d15363f487988a971fa43b644e1901a1e5a26fc80d0ecd004e412801289ab20943b544d390661bc2268c8310de1133e41786f0899b207434544a1902e1a2a243c7c70941004e389801288f71c3c009441180a239aa057c0af009e4592206c6d1223d0bbe35d82ee88171ba431643498dda0d22203c6b9099d0e76375854c87071ba431843758dd6153a1b9c6eb0aa10d3e375854a86971ae426a43478d72134219ac6b909990cc635c84d2865f1ba4317432d8dd218ca194c6e90c550bb635d82ec85e31aec17843058dda0d3a180c6ed06950bfe376834685d71bac2a942198d9e43aa10bc6bb2195008e0118d128423008c68741f38046339a0f7c02319f906662db8020828718dc37e4141902a1e0a080c09f22c103ee22a859a816718fc22d40b1803e07aa054c18f05f6452202bc571154500ce39688230ea100ae019802b0c8a38c2015c02b025e1a8c34b9139061647bc01986eb0dda01940589163229a05540ab816d0036015c4ff8e0d1a4e351c0278099005a02a48b78df70c26097c71f807108ee1cc41028e2d103e11e42e287b1231e38f2054c02b0162458c02b8d27229a05b46a3802d025e27fc02780331c1a1bac37681550036055c03286e91bba0bec10791f5051a026489b825f0e69015e058802b22c61a8c34b9139061600cc37980a9020245bc14280fb00ae02cc11491c105f21bb41b48a70816700ac01980b101521bac3768155002a017202bc02b227200cc0589163025e1a8c34b830b23de04048b780fb0dea1bcc8bb82f900ae02ca080c02b0d461a5c89c830b006602c4054914d22c61bd434786f30d420e74059846108d6048437284fb034203ec1c38e211c3a136c83e8b8881f70e1c6b240b1806647ec019838707123682054c065229a05b40ab91632272008c67c8ce5238e3384671828f009e065401680a9235201c2054c02304b6097c0f68cf4812702ac07d4033805604bc01980a9040e2ebc1158092815300cc0159139025e1a8c34b830b23de07fc1988093806645bc0118d0719ea) (ReplayFast.packedGroup 6 0x253e2b889258e86248e2c689218c8a20fa48bc5050e8612fc3e6883a921b14ac2b085a09203039417648f58aca2ee2474c69d11b303b417648c78d3a0bb244cc55d0df922062ae833490b312ac1ce4831816e0532265c6470e110f4626583d11011132e26583d187a21914318862f19b224942818859121a14a4291883111d1216666c852b124920c647a8571092e4374418858a89972364265885909a1132e265894e90b31ac448b44cb899621641b1836106ae220444c88c7058e093417690d3069a01140ed80b70042053c2db8425070523662658859122e1ac4464892109a218e41b188808997132c1e848318a0620c2265c4cb1202336449288d90a56243246cc50319b2249403080650ade335c3ef87dd0f9a1cbc3f6858b0a52148c47488f509324374418c6c707c61392265ccd9124a1adc375855b09961bf23a7c59b19e1132e48b84cb12460194031874f0c7218fc49088d919e220243168b58905f129419a474f905e156c440883106be0d5444c88c701ba03bc0a482c7042e0d340d990d70c461d3c01048318d62427c44084cb1a9a248a265c82f0ab61bac265482f8ab61bac66c89250d6e20c449186fd0c7a20bc44089170b3634f435884ce9063156c3758cd9124a1adc37e8b5110622434481891711b21ac44b9483196a23364492806500be2f2c47486b312e620c446c4bcb8a4a35825a8c06500c61eec2bc855119e2248448b86390d623624440482586a23542265ccd9124a1adc032805f0dfa18f4417863b1102245c405880911b21a2c347862d1a6e356221ac6350df90f46030806500be10d448683d116a223a42b1855711b235cc48043d1899633644928d4b086a24341e888810996336449286b71a16144448086eb0dfa18fc31e88d90926245c49183bd090241821e8c82519960f4221ac43511020d6c5e54d5b8b4e1e0623585a0886b245c6ad8cd9124a1adc032805f0f021bf431f863d0c7223644918921077a10d25e5cd5b104b132c66c8925122e1ac441288e9077e35f2412c05f00c60cd43548bcb0fc205046bb882504d535e635984ce9ab715745a888e89a9723a419a88238d3643aa3c0ccd922522492265c8231a9623a41e884cb0f02220431f8cd9124a1adc89486fc9a97208c3c088810c7e2d4466c89250d6e352c685c06100ca35e4410478187a203241da88230f0223a46ad889906be342c48686b31b3e437426088f5093236744804d5b87a2208c3c088e91ab60d8c07288589afb367c6c24d5b876a33644928d5b0a0e35f26adc3d10192341e3598d069a171acc2888d079b3e130a3c0c047076a032426583c51ab6245c3c0889901c200841648d770efa342c2a886e91a0d35de02f806304d634560e290d29a17336449286b70efa1544685478180be018c0e7826b0f021e3c38b82e70d0e170a21ac4810869208e1e888d91a2a132c1da8cd9124a1adc032805f08721eec3e285510d161a3c48b88c912421ba44118d378192018402f80631ab605a41358859039e34da6b7c0470799356e1b1835f10b234de07988989a2b43641e8cd6f1ab635dc68a863f07930f2400c83d09a2b35dc6b788e91b0e24342888b5119b2249435b805f1a2a365c69b4d159ade23a46c3890d0a222d4468a4d779ade23a46bb8d6f11d2361c4868d5b0a222d4466c89250d6e017c0318e491e6240a413c86fc9b43110c2494d5b9ade23a46c3890d0a222d4466c89250d6e019402f8063122e0efc6ad8e4920be3cc481486fd00ca017c226862311b2248423f8435886a33944644d5b9ade23a46c3890d0a22019402f8d5b1b4201241e8844708b23cea6adc9171ade23a46c3890d110214446d481cf1ab536a6032805f1e0a365c8014da390161a3c39b4da19ade23a46c3890d0a222d4466c89250d6e017c0248da11a2a112469bcd370df9345666c89250d6e019468a4da19ade23a46c3890d0a22019402f83cb0746020c79d4d97808611241d183ca9b0f35bc4748b5119b2249435b806100ca361c41089010dd6365c37e4d9f8c5e13426cec4150ff1365e6b788e916a201940308d8710422404359805f12e623641dd84390f7e1f3486e88f50af61fe46c8c4670b3d25ce31f89731102166c6c4cd3d099d361e6b788e91af335dc3ef87cd19b236144924b5199b224946bc890d16a2157c3ef88d90f9a0eec6c24d7999b22494030806500be35e441089010ab2236423f83bb086a1efc3e68d85a1ba35f647a8d7b8da243aa6bcc06500be1f842bc8d791202156446c847f077610d26bcc7df0f9a144424c84bd1aef0efc48b4d6f80c2019402f8d61120235bc2b1855d11b224346b9c47f19ae1f846b8c579086d35be203869b19b243ac4924d6b8af210e26b2c56f0b1935862ab84a5080d356e17888989ab323a41e184388a7f15d429f4d57894a0cc26a8c3690675353602f80631769352e4808d478dd61bf26a1c6e90df9350616382ee97ab01f45ea4d3d86be0d5444c88c71a770b1c1764d398292060a30dc8270aa2186a699c1091a5b1b642804d27858a340a692c6d90615348625183469a37427c1354d19899e345e2cd861c9a2b398437e4d138946101a687c5510ef9342e4b986fc9a0f23244904d038db204241854ccb86c60d7c6654cfd8d761bf267cc2c719eb09341a64cf18c8e186a677c6950df933ae2ac841d069d))) (q (ReplayFast.packedGroup 6 0x17442f383d0a4971ad49019247249210a432052498c7a246c5f588c8a48f0d7c4419201a406019402f9245240221f2922d20300ca017c31e9243a402246a441c9270c7a220a920c4830b1548fe1e188769ae335c444d47b392061ecc45b4d71a4061ad4032805f06b2133c6b88481240548f6293859ea477019447b9081120948e635a8353099d48de1a9835f10e548ce34e82fea463017c03188c5245a21ca422c36106be2112917c35f245b073c135522b86be48a60e7826b23fe1e12911c06100ca1254252853d11f948860a491bca43f1ad45f5521b9ae2133a905d09f04d1480e90186b511ae18fc31d863710fa246c48c835f17d601940318cf0a407017c03185fd2406482c31d8637124e2214906c8c9039e0d7c5ad880aa417480c02f806311ba21d431a81cf06be236c1358d0f1191480e31e863f11b947e616683089137019402f91f9113a18d431d889b111e225c900c8c9101247fe31691fb877a10e28fcc8970bd217ec1e890e9114147d600d801503d147c605a8015003a0f3c7cd83cca3db1a9c2f151e38d520c328efc2c7069147761139130a3af1eb409651d5878636e28e8c36106c629ba718ce311f75473e2ae8406a39b1b6436b83e08dff15d437f51c98bfa17cc3038cbca2eb09ec15850cfa19e0fcc8ba51c78c16181c52851c198b20f0c6154db5804a36d209ec0c5027946fe0d981e6a37b12941ce51b58d561d448d8c5b5004136d604a8db500b146be062854902a9027604e8058a35b18dc2db841b065146ae156863d056545e62b09178a35306c4102519d808601fa8cdc359057242920f8c5d103e146662b38184a32f158c19851958d261a342805193893212f23b2c02d0ec919460d38650a21344242c8518f8b321bf20cbc05f00ca3c2207ec19709c603f28b9c3fd0802416a759c3fd1c811d560b187548357018c0d580128eab025c03947018aca344a069c02d02be034a01ac7010ea900ce01a80328ecb058c3b24eada2e63ab41fa8eb2a2e70fac8b9518984c601d28c3c23d21114616324836b1b91460e1f783f91d5945ee1fe840320b90a4e14991ae9bdb1b646f651798c7a1bf2328c2090ca145de0a48192a2eb10042019068a2e70f9475751718d4a1a6427e51698d7642b22f2c5e50d3217827cdc5631a253bd68b48f9b02be3bd28b4c16302b23b92747c6890d061392743c6bf0e0d3a1620e83289d0318fc03e84649cff39fc7438e7d02b63a1273fce7f1d02057c7474e7f82c6056473f50f7892e43da80dc55919f9405e36391b89b6f125c25e47b986ca0c423bdc77b202e171c80d477b8b961724835474b8e161d2c41f47638ab605240bf475984de0ab23abc55b0df91cfe365876321ed1cce00b81fe8ca30a343a2454f8d4a1aa40e1454584b2064e16683488067026c0c9815f0a661e2c019813e8667069c0f8c29b03e10a2e32c85b10bb904fe056815f027d04f62a28154801b06f40ff4005881e19442a787b880070ccc12f8005027a000c006828a800b1d643ab877b0e661cfc002807085170a2c6db516782de01fa8b2c4ad22c30ec4355515b84e2455e0dc8252a2a70304279810ca2a3156420a880c9cc3398432850b78d7642da8a5c4cf0b36185a89fc59b0fc144ee37686fca26f128c36c86aaa267129c1e6512982121b64894512b8ac2168a894c4ab069e11bc280511f8ade447c3428681224f185c89e8706a23f15bc6bb90b489731a1425c85c2a1b30d8c86c511b807e020a883c62d0ff9436603790d1899e15e421d50cb8db213da85ac56f0a6d42ce1ad81cb054209b2858c5271ac13e361b1871c9f033e3417b8f80a0fb1acc778c2c11de141e67c582fb202540a626886451f7f11fc2c54f7d8a5643aa7a8c51f1af53d2684a87089ab30dc46ac4ef186e23792266c4cd0c5e12f2763c62f099939ee2b384609ce3190c3844e6d877e12f2735c3571c4b04dc71284d28f23154c3c84e678192060a732c55d0a32344a730c54f14193976269868b02d1396e20485369caf126425f4e5388121872727c02500b1393636491b89c93166c3d04e3d8b36186271ccbeb0c3138d641a87089bcb0d546f24dfd899e1c7c3334df79bee37f2718cf6302be3caa6fbcdf71ea2057c7784dfd9bfa3e5a712c6e523b5388604a91d700b138762b785389c333eec7ee815b1e5538560d081809c27058c0ac8ee89c1b1cd441d4e0989323816668882c9c03367c25e4dfd9e92058c7704df782b2056c7634df3837208026f8c1b1044e0802509ca21077a284a6f6c109094637ae27d847509f937a6326871d107237226f2c23d0771378e0df81c10d55377635581c106993766840850d0ada375e3ee87ed0b19375602881a708f5374e2ac8858841b08340d381d29b9b03a41784dc98d8a1c22223c55f088e1bf26e0c26f1b7b06cc1284cdb8956336a6dcc5ad0b8536de12f80712412486a6dac72700e11dc601a87709b6718dc2054daf818605526d5c049004136a60d48261243536762d986d70d55362605e810c9b0f0d0c1bb4d858c3235f61b2823905fd35de319883f0fc2166c32386171ae719fc38347b586f60d043da4d59847a191c8134d4d8ace01f40c24d4b871e25ca69ec5290dcd34de2b890f69a170be47be4cd9892e141425f4ccb8a561b9a48bc497122d2d4624b85050ae2441c25f49738a0a) (q (ReplayFast.packedGroup 6 0x3c5c9398b270d664afe853929ea57b0adc1a4506b8aea41aa95dcb31168a2c345938b3f0ade4a7c8fb92b98d8a192438352b7960a4a8e5878d71160d49ee59785ed1659418e5918b250bd22ca24c9c9ad192a26f494f84990a2249ea4c8d26506c226444c949ad8d6a16b472e861d06c2202495189ac935726ac4dd856f090a0efc83152aba45249cc359925506ba4aaa95ac5fd19654ace36785dca5630d64932506b87aa41aa957c9c5019e316a956c31d06262802955c95b1ae225924c8c9911ae2266a954c6470c9a32ba953c56f0ae230c2952c6470c9a2d02951c633253f126485a50858aea421294dc4bd09ca0f8c2c5529986d6245a94bc4af0d551f6623987d8a52712648728820a5232c9c5988b470932144c85a90e5a1ca12f2637c57518dd34b6257810b1a594a3e2b7819d077e3f82946c049079d4a2e9458cb496f30c4c5bc528b8ade3282842c36b21094a2634e8348a50f425443b52858ade4a0e0ce910aa5030c4c5c4527f863a0c7c52b527d92be180c497527b819e334a93cc96724ef18044af5275877e391a6ecc959160e2c44581819d1bb149ce8158fe89a2f16b468b87e0a3af475c0954d51961a2bc435983510e423542938c35905530aa41c9526f8d6a45bc5e1526d863e315a935c36917cd495672e92550c3524962b8850506d206744925269877e43721dcc97f05760ee2933ce5d051e330a932ce5d051e3152931ce5d051e31ea930c5ad1031497e35a80cf1c0949761898ba6a4b70c4c5d85257861a0df292ac647167549363a18b1aa49733c432392498b3620f4384524786362b7a922c31f19852eae1898baa95071ad454152439392033c62f4a8395062f1291fc6af0d662c4291bc6491b9148c61ac874f9cba133c3a78ca8a4570c7c65a5229965a257459892218d6216b41ae8d1892f70d4c1b0897aa43f0c5c5cb521b996a0c5c5cd52038a0643aa900c19d2211462659c8601168d45ee1a9836112fd366626984cf0dca166c6cc516f86b2397289bc3bf1b71447e1ae895ea0570d641ae89589fd32c245868fd78d6239727aec95f0bfa259278bc35d12c53bf60ce81649ddf0c6c5714ae595ca0c6c5a44edd877e170a761c5fd13913a761b891db1d034814384497586a60d844ba4ae9961225645748b0d0d6216b41ab8d189cbb16b468c4ded8d660d840678e5c9b33187434385ad067a2bba6a8cd5115e1363e2898505163d25561ae835112a92fae578835712c50a3e5f58cf080070a3c001429583220a52054c21301511d9604b87649b1714746f640d3815a034a6c1c02f231106ae02881aa9aff0fcc8bd4d718c8e447a66dc6b9226d24360d0890c841b00a4106478b81361e2a29fc49f0a7d1cf607c873c96b7156c7ae48e58aae48823aac02d0ea9220e2b38e8090ef0dac88047838ab6336a39dc0950e75178603080651b1e11bc6c580631b0645bc6bf84731b321a7c34b924c8a930d4c90044df8c46113413c9252832f18f431a863b24a602140418feb0032109a000c0010c6a35c448d889b2406017c03280630c7248ac44240019ae2226c441800100be0194921920280030004030805f00ca137c77380631e2a178479e863d22ae065c12a83431e4e1524032805f0cae11dc3c183d08a931c1479f44df913635c4901842916b6190444d8d710bc22d6c000920308521bec02f806309be1524233847308de3c5c78988e51dfa21dc1f68e8291cb017c0318f1700c23b7c78d82e51d8605b477785a30b0e21ec0e7890a908b0f8c78b454980c2017c8ab847308de094c12a801f0382109c0a4839d1dba3bb4772869b2499137e44d8d7116b6211444d92030d6a019402f84df0a9211f490d45499136000402f80631e2e15242378f1307da3a0c01d80391dfa0b9476145498002017c0318f17113635c45ad80611dbe480c21486fb08e611bc78983ed1d0621dc77e82e51d8602dc08f814f01ee152420f83cd066921de0f2822d0ce9137e44d8d7116b6220c8ab847308de019403185e507a2487c0cfc5af0c39000644d8d710bc2239400040598d0a14f2000c883248a480c2148083007e02148d286fb00c20194000835f246e21f47ae88c910f22024319853d104212541988876800310a40418041006e02140ab86b501120004047806100ca017c031925520563e9c7f48e9d02de48c47eb80590e52137c0cf858724353d760a4837491cb226c6b885e1240610a437d8b5b234a02140418017003201047ae842708ce094c7f5923711c93fae37d8fcf82923e7e1ce86a90699239690186fb00c2018c914923f1f3e3fbc7f5816f0b463f3c2c3890b0786239291fd23f0776239a91fc1cf247d48c60e681c910f948a6030806500be018c21c8fa50f761f140a491c30d1e48049184b5ba48a220e901806500be018c441835f16b54806030806313993d7600c803f1aae109a2f0cd711136480c032805f00c6491c2f0888316b748a448c45e1913635c492386b500be018c23885e11eba07142698b5b24013d7603180651fd2017c78a86b524064924214924b010e00fc7ae524b80ca018c0308fa700be3c540b98f5d85ca3d722f0c89b0d6a35c4923924908e2492c92b925900be01948ab81970cd23cfc12985c903820f4423a85e0a4b311e42358674a4af480c92ac42924a7020c928c01704a5493e2d78d18a49b) (ReplayFast.packedGroup 6 0x327e1ac882697d7043c27f4bd7895a0082574c5670eea32824bdc4c3097a0b9425c4975882a05841dc823912f62ba418f85670dda1dd435a840512ea45bc62b49758dda10144bb882b0ace1dd42028bd712ea32aa5ebc4990ade4a7c3ef87dd0f9a1fb42888bd695d308e418f85670dda1dd435a8405132745bc64b497b882a05842b386ed0eea0ee4574897b063e31724bdc07d0ace11bc202849912f6124420988830b3e0ed428184bd079e1f2402387db030604bc410497b8ace1bb43ba807d080a264c4bd922a932712642b386ed0eea101465a856f216a1f7c31987dd0f9a20fc3f688771762264c5ebc58d097e066c0648d4c9327140c282899319052ba62b386ed0eea2ba41dc497d92f62cca4b2cb491b3e2cd21dcc6ed047210141dc897d17ae2f645f1897712c92f8e30e85ad19e22cea5eccb23165617ec5944bd78ace1dd24bbc49900fa159c202880510121f34319897697ab1b241b5870892fb1bb42b38b39168a1dd42fd8b468e072c44377c31b15ad151618d8ada87730ee437782490dda159c2378239080a1dd4381847312fa2c245828b110b5a1874404859b0c6620f42a289b5160d15162b78cd7222e21dc09783650a8a2b5a4bec97d136b1244337497d8ace1bb43ba807d080a25f424c89b50d7e25ec59685ad0c3a201440487cd0e6a18cc15b88210a6e04bc2ba818306922c5406484bf06fa140c4c949b5967a335459a497d8ace1bb43ba8b231656180c18d89e10bd62b6c59281fb0bc91c0e593870316190ee611c840507723fa24bdc4990ace4a7c3ef87dd0f9a1fb45ec43b9880a08e435983b9093201f42b38979905a209c3e687db12ef208409781830192130423383b511051c0e3768567080a1dd43818975892206842d14703968e159c59892910a264a7c66983b50fba03243f68bd487732c9c72e8b2282c310542378239080a05841dc870312aa25d41b0835312f225dc2d6897c92ef12641a983610dde187440288090c6614dc94f857512f625dc84e851f13021afc39a92310572140c865896892df157c3ba4703a2f62faa1dcc41502c208e420289b5163a0ee44b78702938b1b5427b496f8d6a39741478c55137a327c5f247038d6a08e42028e5d051e32521dcc161136a11cc8b5846f047210145eb89c5133212644bf82bb0d6a26ec1dc8371104e25bc3ed85370aea1c0c4d090a50db216a42d585e71381271611c84051389147e28f89cd8da213da4e2c9cd0d6a2f144e28be295070efc26049cd826e27343d1863310422a0a5ebc41502c226d411c8bd70d6a366641391c31a2f0da43ca4cd1a1ce208264fc1371042439c4e64b1d88e62bc6233866e95df18bc3fe4ae9863e32824dac161082a26d202cc0590cf619f430e913f0a7901664138d190fb601624dac239080a26d45744ae38dae0c224dac6b3104e1f6c4da8e5d1b322bbc591813712bd26d65788b2712c604dc41049b3960a4a8c58649ad8932144c94f92310fbd26ae1ae89609327042427f40bd817a053a4c8c36b15c51f6634484be84830c6c56e416184821f6420a846f080a11cc0b042db86ba259a0b0c23905b6157c376909d0dfa1ab434a868d0d2205844c88993135649941b0899d0bf626524d5c68d0d5a26ac4d6828f0a2a48a424c927319e126b61b080cf136634644d6882c93571a34356926706c226bc3238e790aea268c4cdc52109ed264e11c8993135649941b0899a935708e44d58361019e39744d98c95093212fc3e7859b033e177465d49b38a06142427b9262932727241b092669323382484e899113263f8c2af8361019e3f8424c882d0f9a12fc281848b0b3d264e65089c709320d84067882d104e1f343ed84bf0a6e140c2ba84f71905264618f8cc882c30b6c4d9925502c225965878b110bf62c220b0d09d12ca05844b385fb12bd058684e8161132233c432386bf1012166c319883d1042264c38449918bf62c8a0b0cb2b093233c440288090f9a18cc410853702c215d425f8489163d25965948965167612642d6861d100a20243e68633104214dc0b08575097e2c74244c50309ed0b6e68b86b5193e264435a84890e9e0d844db89b1136a269467886bf0b5a126440282db0e6912262448cd11fca35c49145273900a48c63e682e3097d48a62fd89a69fcb35c44d74cd18d6a0d8406792671a3220b428989ad8d0a3342244c489135a26f2244c6b506c2033c9338e5d0a26122464a4c9f993e382662d8c5d0bf6314a64fcc9f196a329c2fd8cb2993f327c70489c71fc717ec4dd4e098d6a0d840678efb0a2638247f0c5fb19253bee95f8ca0993f327c9578cc919a74a7c24c851319a5345e4d992b71a2e2cb459a85fb1665345e68b8d9f0bf635c45914d9f9ae22caa68bcb291676335668b929e93672d1c59c85fb168926ae35a916f1379264e1b288eb825e0d22222c19d02d509062398467082a1adc3ec86ed080a10a437e855f08961114120448999aa4a7a120c23904824aac35a848920564992244d2ab09121ad41ac828f1325122635a92308483068c11c825b24521ad44d58c5b1896310c4cc88eb0ade06747f18fe51fc23bec244864b0cc600c4120836f24e126ae11c922906b21ad40d189ab194e26cc64589c5877e033c24c8d9f098126ae1ac86b5138a26ac0ce8511090a44224e2c9c5197e4a3c64f5229a452))))) (q (q (q (ReplayFast.packedGroup 6 0x2c7431e860114cd4c968748a6ea64718f453385ed14d14c862b887069fd71bec9298feaa63f11bc31e85e503f6119c1568674a63b0c7c4b8531b839e4c0298cc5ed16854c5e1f28e8e95372a649318a9aa62b11f488453138a2e311a988c3f91b714c3e28b8a96a50b190c268864509a61bc42c8910b08fa1c149428674a5371914318862f0d8e4a6a986c57123714a6e24b857125354c2e16693098dae0c32700c6b31c014c1e59a8743163d4c1635984cf0aa644da981c36523714c062d68db9076a1194337867700ce190c14f86171a1e09b23ecc7d905cd4bfe18b8ba2a5fb12442d152fb839e44da97cc4910b3d4bde3268b42a5eb1b5c88851f9a2ae47e2979c64d165d441e21c91070b854bc603792baa5df0c4c53d51ffa3fe1342976c3630f894bae8748c50938310dc136847d053e19d24d0c35f039e0f0c4d089c70d661344416862f0e2e170c34285ab097a2704281821893431acc268882d0c5e1c5c2f585c313821a144d084bca5d30ae43b752e78d3a4442972c3c30d6613444168e5d0c5a1c5c21c826123a93f3e2ad8fcea5771acc1e192baa2c30ebc8b052e38d662a4c5608acf0786134431784c30982140c24a8497139a2aa2865c0cf06c21acc5498ac10786134418b862f14fa130c26085030a1212548658aa8a5c34b5456552df98561f16267859b25a91efe067836108721efc3e287cd0d1613045c78495025e0e7296ec6d70bb94b6e61390e918414b66284851318d94b5e0e792c985ce1a249644a8d833a2a3296ac5af0c9a185a969c06f08714b46268862d077610e2962c83924af39c43375253a58a494492991570292060420f8021073a060c87081bf0d36043c92b52cf8e2e4752966c2b905cd4b2e36b91f8a593145425f52c394d60d8c96152c78aaa1dd268dc06f1a354b0e35992c2a58b006c12952c394d62ce457f83c3258301bc95dc4d10c5a10e295bc6ef1dd73bac58846ef863e1bba958cb110c022c223c8c79105cd4abe3fe87ff0dc618bc947d28f05cd38fe18f8e3ea5570c4c5cf4ee5863e3b92919c37d24654a960208080a5471a2c378819d06ba0d3417f812f06ca20cc1c98067053e0a12947c68909814a1614f8392a1e3190c878527d8c5e130a939c439038a49be0338286a4cf1b5c0848500a4cb2bec57e92638c9a354292ac31316d948c61559229846e203c14451f5863a28628f7c32313b5462e259814b073926862818509134212ac4e2517b855619da8b7c4971c09452e29184f6a1bf11fc884509d878636da835c6d50bb9418e2338676a0571bb41668d9c9fd306747f2c57122153f8e35483489fc32cf416d8fd7168d3c5e0a4839d0d2644ea776c313063e2df2775c31316f93b9618e8a489c7f0c4c4b84e1586262e524aec9ed06322b9a34fc023082a25742258285050e0aac8fa869f0f63053c3d8469f85fe0c04169869f03d125764ae849119a9376624b8c6292bb008c4ae834d0d2a44ea696c6bf0d8a32f24aec6ed0eea008c20a846f080a04bc34f814f05aa0bfc1b2837d1a5a25748158dd91c2a30f46278c330aea46da70ac6b5063e311461d856f202d37666ec8b0492bb11cc246801b0046257470a8675055607a41438067063e37b44db4e1580461234239895d00360d6433a829f055607a414380671c2a0c7c4bec31d127d25763598e3f12ba2cd45908b1506ba1afc4be4e3f8d66006c6c78675053e0aac0f4828700ce38fc16d835d24f938fe71f86bf1c2a256c73cc56f237138560ce88331c2a0e4a71fc967250a2caa70ac70f0f5135462d6914a9a2f3b8477687051dd533867728ee907c63b8a66ac4730cdd2fbe30685f514952f8e36a85e697b31ae489d4bc58aea14da5a2c7171b7126ce363897d8aea46e24bbc31f24b925961ac8f168e9f15c4631469f802a053a195c3a306550ee62b183c717dd0cae294833482c31abc3588b3c804710542378239080a05842b3807d07722c748c58155030606040d0811d021e13fc011832b0d3e1ad4932835324dd1a7e20289b2865708e42028b0d178a312c6218359186e42043f286e51a2d008e237807d0ace462c0aa81830302043c08e84ff03420cac011807d0ace462c0aa8183019208e420286b30d3e0d64147469f86b21acc72e874f24c62f941b4891680470c7c23983590d6608e40118d9917e1008e8b5807d0ace1dd434b86a3004604bc89c91ef06f60c42011c1830302046c891821100461c140f7451f8fba3382195c239080a0cac28f869f12ca25dc5f149658dba2f6234fc07d0ace33546a8451f88e60cac8b5856708de08e428f846f080a2f8c4bb85671656418c3ba86cf0d3e179a28fcb45164e2d1c3ba86a10d2e1a7c28f85e716362cfc324906a86570cac36e847322d601f423784051c2a2f644be8d710bf62cb2195c6b308e645ac2378239080a38544b2925517c6202431985670eea437c34b85e7254a38fc8318821253e0cac5764e158bca4aea574c32313b925d63268c908773058420a897515d20ee2704c31b174925e6303860119290ee64bc83b90d6a08e42028e092561264e35a89929c1325e411c86ed0ace1dd42028e0912ee18742d68cf11985382637685670eea325c6cfc5fd194525e64bc8ae9863e0ee24bcc3b90dda159c57489790eea317266ac12f1c2925e624c86b500fa159c202835912f1) (q (ReplayFast.packedGroup 6 0x154c98d8aa0958f1ad42378405084e11cc1d88e5d1aa208e43268c590cde177498f923295270c7c38140238c76008a4d6c1d10e0601b435a846f080a0d6418f8c45189e15bc4b184d1104e31643199095210242d443b8c3b092a499c5be4999859a0c124cbc2ab051126260e8926d0e07074458484670e0618ec66a470383a201b4588846f084e11cc1d885eb16164b743814963a5aa44f44c54957996a320c8408ca0900b15844024941893221fe24b8c6a900b053c1a647bf87764a4a3d8c3af229516161ae835b128107460368b1d0c7a18ec213801f04a6119c37d81d10b4600740d081c683a32c7431e806d0c76109c00f801903d60e8c1d8847308ce11bc20287b1256607445fe85850f7e0f0c40285ed158d20160e78ffb07d63ff23dfc6b3152630744b18c128b0b1acc6498ac112c6329a0e8c06d163a18ec21383b108e611bc3d892b30c7a007c12983a3003a119c20287bf10fe0c9c0e3815712ae07442c286b3100a258c60d49578d6626b40e8c95703a121fe4cb89890932161455f8ca506be0eec2888e008f7f1acc4cc858514d22cdc9928afc8f6301b458e863b0c7a10143df87b115fe21fc5928cb495ff2ce494883c315fd1efe0368b1d0c7a18ec23984270dee007c12983b1075e11bc3df902b06fa0bfc607c69d0bb92ff659c8b3f8bda2cfa597cc930bda3262592c601194d2bd638390f10b151ec63598ab3164e324c6508c8b06be073c35f85130f621344267862f0aa60b7c4bd84b9153716f4852487f8d6621fc567835f1df52a361e18e0095170c7c59c49bb8a2239b24a2c6ed215920165458a910b0b126435985af0c9a1b1496a8585100a20e439a89450e1126b6608835924c5262664389891921265e6078c19184215bc36285851072262a34fc1a12255008e011869f110601f41d1928d050d1efe20287bf0d6626b44dd8a8d132e32c2546c6b3253e18cc4e0c35909a126ee4cb8c9c935b101418f87be8b0b16bc24c86b30fba200c40c88210b0a067a4cbc3590f891efe3598999132e4a7c2b787bf0c662d0c41f898a932f29944cb8b2e93430e242c6499994c62c944cbc35b0f89262e32686c50e0d262632683bb08fe41924c3c4991c01261618b8a78930707ec965496386be4afa4acc2df214921fe359887e92af0d7c972494b86b613423dfc6b3253e15bc319883f0f7e13424a3c31d147d25161b282b705fd21fe4d692be8f7f0e0488b47b18d661ec40e7882d0f1e1f3496447b19566334c55d4585847216123b6c12f0601194634686910bb9193e2af92f88b0b04bc134c2b70699071e0a787b1060101b60368b1d0c7618f437d84051fd6071c1348bfd13322a740378c53039e0d7c35a84cf09a205042bc862b04d610dc11c847d1f3e04bc0b3819b0b4620cc6254269838e2c7431e863b1fd601b413489950c7a251c1af8405063e267435a8d51222219343678996893705042bc859b04da10dc30b829f08fa190c33a42698936071c1b086b5163a01b420285850c9e073c13483610c76300435a8d51222219343678bfa8c9f0d8435a863d080a2a848748a9a8b0b0d8435a8c57104e154496a92ea89370c7c0e3426980de133c6a881410af2190c4e041c7963a18f431d8feb00da297c57a895906c601bc58486b10c762bd420291fe832f08e4415406d963a18ec237863d080a3fac03681971376258c4a689a11315065e31d863d0df61acc0cb92c3019e0d840e381cf04d21344416862f0f1e0b9c34484bf0a061b843738c2c84d30d8497841c786c2033c86592e2832f1acc6118b39158201bc06783611bda133c268812f0af218ac3178859086e05ac63c847d033633642d18ca680db10144ab806d06be071c9728b1d0c7a18ec7f5819712ae01b41af86b3080a133c2cd92d513720c7c87489be832f071c4ab806d163a18f431d8feb032e000437d806f019e0d7c359918b080a133c2688ded028215e4315812f086e05ac7cf8187014a08e48ab9251249e09a413580f70ca23b020e3c06d12ae2c7431e863b1fd6071c31d898706be1acc202849b063e263c10c85230a0614ac4c189852536134224dc6b324c626220e3c95700da2c7431d86fb080a071c0e780cf06be1acc72e84d1105a08e4315862f0f1e3e7c96b82e7025e1a2415b868302ca12fc17f819b0a060d9437385a12372161460f41c786be1acc20284cf0b364b5418f92da80db255c03681c70936193a38cd27d0ff9193e202832703a30d641e186b31aa2133c72e864f0aa615e48ea8439086607446d4809b0ed9126e03681c712ae1014067836107861acc26784d10af218bc21983ff0985071e0368b1d0c7a18ec7f589570df625141b080cf0d66101472e84d1047218ac7cf812f02ca066c546831f0b4214ac54a406d963a18f431d8feb12ae01b497786d7063e4444562406d800218f4202926525a201b42f6894a80db0f0c31e86fb064e101406783610f7e01b41e186b31aa2133c72e84d10c9e19342a9862f10fe475426081c71b52126c24e8718a5a31acc31d863d1522251432683611aa14996359863d12922afc1b087c492af2c7431e863b1fd610149919265264a10144ab863b0c0243a4580526595f6257c1b1806f0d664b424abc957264a4bb24abc6b30c76255c1b19264a5db1acc59b92ed12bd4c961ad92e4a6472c7431e9323264a) (ReplayFast.packedGroup 6 0x11dc2ef525186262dc28fcc36518353bee41387db099e166c2b78cd7216a04bc34286810c3a46e411c8efaa36b15d4383511f973a2e2c3238cf11cce185c11c83650d0a0c04097853c9ff733c4733823906ca1db47fd4bc5893e2f12842c2cd23f1416e32386c70e113fee1b58b8b0a7e2e02415c5291055399e32386170cfe1c226d4c6b5105a133c3c7814105ce09ac656c0671ccd3266291821898ff0d940c94c1b859a1b4c8fc4bfd8dda008416991b4965f33242fe8cc093231a6c88e49658746109a4abc4e50e5e1f7a381c6070c0232fa066c0231b521c0c23780751836109c23983b1019a255c03a8c1b019a1c0c5988b27084e0e8c1d883af00461abc20286bf1ff615bc376882723721f6c4c89081059a336c58d4957968e4acc5fe40cd8e06306c21383b1075e007c239846f00ea008c37684050d6a326431e831f195a255c06692b30eea15944b28b2f18fe429c84049578d6a109c1d8840506b2209c3ed89570656496a656cc8b196a03349598a9318e232b41be8b9b040a42127fdd0cb12c931fe63c85ed18fd326660d870324a120ae073834a8e07008c2ab8c9900461c0c41587030046155c3768cd38c761dd2381c0750e0646225ecc63d22751c0e35a8075004623944b28c1b0aae12941ce812f063e30b44e38cb509a218ac77e80c91ac2140c23f920086571bb482d407588ce11cc8a58703004601d46088427075e0caa57ec35f139b073c57e474f8ade1d3a381c02300ea1c0c415c529052d1c0e011855717b107461b58742819b146c4e64075804636a403a8c1b084e0ec41d7847303a211bc01186b9080a03345958b350ade258c5a1902b0bba2cf4573869d0daa2c7c84087e10c66166c41f882b1afa4402066c023019a1c0c31e89938d72159489d470380ea306c35a8427003a074420281c704720d647eb8993184e32ac7fd856f19a5033603a8c1b0046033421383af0746432a066c075183607449338427003a053c00f83b108e611bc20290e1181e0d9438180cd223d499e1b0849b86be2542066c6b50e3a133c96f80cd1072166c970849b138615bc4c5526586d62e528fcd1f905fd498e2b78876a23f2bc464e4703992e32ac3818cbca1e31b5c2da86aa93570df487044898aea15bc63a41d1804636a418f80751836109c1d183af00461ae424490cb0b5a109c1d883af003a11cc357846f080a053c7fd81d121e226aa244c0751836109c1d183af0046432c03a831f08de101488f8488a4a3109c1d183af003a007c01182532196071a7fec6a50d363ff2927c6af1646299c5968adf0ade1afc1ad923386d646e2904c35b14c9303e607918b84a60d32244c6af104e1f6c591895f165a15bc85a9081248e067424a8b170db21224885514b8df619ba878d02b06fa4a242ee50cb8aca039c19850658d1220ca82dc2cd19b53ff60fe85e69ff7071c11c8d1897b318ec5ec4feb825e3bee1b283009b53157464c4cd38d0a42aa60dc02318231ae431d856322752c761ff83f907de416a586c57518d92bfe35382fe8e8f11fc3a34afd905a20ce3c7871705ce30442e1449b86c2133c2d6806f039e126a14bc557094a334a066c7c5196101d601188e5163a12942ab839d15fa3bec1ac86b5080a2bfc58680751aa217b43028643138624fc18980cd12e101d62028557094a0e7460d842906b204bc19380750d6a10146a886430bda18141898cb114922e7c066c1fb013711bc2f240758d6a20b42688d511fae1c5c315829710663bf406480cd080e0cc428183b5240236e404d81cf1b52482403a4b0d95fe008c4728b1d094a155c1ce8afd1df60d6435a8b0d131e25440e7882d0e2e3f861de8db8961b008c252855711ca0e7464c8aff0b5a2c7457e8efb080a2c3455e8c1f039e01bc1de9106961b12942ab839d025e2c327cfc31315012bfe01188e5163a12942ab839d15fa3bec1ac86b5158a3e7c60d88e5137e1ad42528557073a04bc65584d1033a18ac77e80c9080e2bfc2818fe49f3f26fc0978c99184e39b46554efb825e10140b08a6f0b0a3bec60d8967167a058459a882d09a23f840ce87170c5605940b380c904c20cc41da8db89df7259c0978c9916022cd4736c06f09a218ac4194cd58daa1aaa57ec31f15f9334e19a8d6116f30e8c6b74afd8046239493b8b1d004623942c284a50aae0e745bc855715fa18045968c1b892248f257ec6af09a218ac2528557073a04bc8c586b9080a067477e80c9080e0cc428183c706362bf49428d5095fb1bb456f85f5059a2bf459b4b798b0a1abc097840519321344315862d183606744198efd16f203246a884070a064a1264cc4672479306e5328af900de10e40b48c11876a03241984b7995f601bc5334b1d8c7a008c2ab8bd8961b1ad41ac84d10c8a18ac4168717033a3bf406484070662140c1da858d0ae22bfc1728db895ff147463e4afd8dae46d24d6c557094a0124022833083a30e045784023935a008a036c31f1619008e03681d10046109c1d883af161a0c7c62e8a9316f1008e4d6802295e3193496a913d1b91008e0368023084e0ebc1d88a9306fa007c578825325ce0bfa578c47308ce2b1e31e866e95271adc37682cd0da61aaa4d6c4730c762bc24c4c63b0cdd1c0e2b789628047262403689ad08ce0744381835915262b1c2af863b0d6a074420284cf0046))) (q (ReplayFast.packedGroup 6 0x1d0a553cc0916d629f68fc87428edb15bc359871d0eda20e46b94269a1da09a23b6c56f0e3a209c41c87db0aa21c3470e861906ca1db2530c405054a0d6c35884d30d1e09b40338737099e154c6dc8613076a4e246fe426984d204bc376856719a64e6c530874f14fa325463d86c7243a18cc41f88770e1647e45d24a7d94c24e6c376856719a609a4097874f21fe2ac45c98a7d154d2e4e558874f06b62e4c63c8b170c8e1ad470f871d183620e49264b938d8e4874319883f09a21c1c35a864716712ac63a78ab11926318c591835b0c8e1b1c35a874c956b0d9460d8ba294c309a409786ed0ace334c9cd86b121fe29843d78ab5172618cc268835925c12e4e90e8e1d0a7230e424a93a2956b1ebc87f86b1156a2ca4634835b0d8e0c4c5368b9294eb0ed42e14a61a1fe1ac47f7805721c229f45548a610c8e0d6441a8a74a1c3015c3588aa31566298c363864706b21d327f7c6b10ace0d6c7f7856f0e3a209c41c87db243a387429c84950d024e8c3838647186d3fbe87f835b0d62159c38e88391fde21dc8708c6716fe191c60d924d86ca1c32870c6c70e861c1c1b2864718362e427f7c6b106b6133c0a08553054a15c49768c67039e191c1368db91aa237f453fc067076a10149c44a7590ee1c348fc8a7494fb1b1c90e8633107e21dc3a1870706ca191c60d8a7c94db4c0c60d47af8ade15c4634426984d243fc9cd85830dda159c66986b70e9e1ebc35a835914fe2b045618a6d154d29fe9cd86ed0ace334c13486b70b0643fc3a787af0d6a0d647f78a7f1c3e46e41b58ba29fdf1bb42b38cd30d6a0d643a786b7059a1b4c60d834d096a0d9411c80e70306019c8dc93910d8e31ea70fc6b50e9e29fc38e91b910720dac3838647174929fe36386c9170529b636393528f5f159c5338b1716762ce41ad86c7054a191c38388390e3a1ebc70f4269a7361adc536939b04d21ac42b386ed19a63fbc1b2834906020adc11c835906d6133c2cd8da914fa29fc80bc647273d3fbe9cd858304d21ac41ac924d1fde43841899017170d49369cd805723721b1c3648a7480af15bc02b4fef84d2159c1ac86b1272643fc0e7935905a607ac8708ff9067e3fbc189924d1df61c74309934ea49b1ac480b8b7ea1c315bc2b8831316fd09a635b826914db0b34369911d096909a6134836521c109a687f8a6d25da1ac4376856719a64934134835b237129b636386c915b109a62d686b114c6296c5368a610d9221dc323849f1072200c40c8269273d36a60e78da8a747039c2948406a7431b1c1af91b8a49349249cfc5ad0c31493692692eb10692b263268ac8a7374e6c9ce45818b021e0a9cec55b02924e6434d86a923160d3400b9157267e4d64041830d021e06026eec6ed1bba462a9cdc55b02924e3434d86a9069a455c9ac8823061a045c089817ea4a7156c0a4925306e94e662ad814919ce4e5e2388372a72b1b1c986539381c601e40c1539186b60a94905538f82924d629c6c149082a207a9c5c3bf130d4e2623e845c9c7b133c2d68e3ca70f15ac673538582924da29c1c41506e94e06281858ca6ff102421952cf877e4c8c4c35293877e0d7c4c347cfa59e20b20cbc4090786464c94987cf025e166c0cb834ca63f2c8c5898af7263e4df61e1932aa6f70c4c5b753798d9a42929b1c3c3130d4c8e1ac9322896b1bb48c5834d0036007c25a8de2897b1acc1e191d50ffa154c31784cf097a125c9b1505f8776418482f842d1e614dde24084329ad735ac3f0536b82924daa9bac23913a94dce16389009bfb0a941ad8dfc95eb1fb441c8af4a6e312b435553618ade1264163851326c21f7c41d8e1d222e04bc1b291dea6c31f349b0536f8d7e0d6c885936d871246e29b0d361097d4d9e1ad9366a6d70b1c9b4d0d7042d4d9e32382a51bf94d068539340a6cb1f6c29c50dd8a22338e67190dca6c70d6c551536181920bb287dc3bb08fe144487d919295eb1b1c2b88af4a6bf010c0c1535d877638029adc64717a94d661be8348a6af098421c53558c8e1b2438353538c8e1d329a8c71d269f20e4386534d877643729a5c0c9267d4d261c4910aa68f0b3436c834d22ae4462134c23904d142d621686668a3f15bc28f90b4a68b126420493438a220eec23f84bd086615e43e75341893214e299fc08303054cf624c90969c3b126470e533b86b20d6c53749d986360c8c4ec53398d921c2299bc2d305fd4cd62888b9e97c70f7c5f150af821e42ba999d333166a144458853338a2e145458353318a2a2dca997c31f25970c4c965532b892e3802994d32b0a22145c994532da5a20bfa995d32d0a2a4caa996cc330a1e313a995c50718e94ca62858c3a9323159407385291322101a993c56f164d4c962b280e7234a060a991c35b14b94c7e1ad8a62a6370d6c53052f9858e4bc607982eca5df102494452ed8ae215bc58952eb86b629aa971c4091df5272e1ad89caa5c30d6c53652dfa5a20d2296ed2d100424b6e0a2918aa5ab2adc90e8aaca5a30b4c16a8020a5970c7450152c9904e1f6c84b52c3881235c2415c56510554afe8798c6a9b0b16bc3268d851b914a46367911c8edb08e43b6528988fe41ba8f5c6d723d54a161898b8aa4fb1b4c88e428f88120a3c26788270472166c84a82ff06ca399a28dc4a30a360cd293bc31f255549b60fe91e8a4cf) (q (ReplayFast.packedGroup 6 0x305c615876d1c3a2e4c36b8643025e455c2ef81c123153b1e02b8c4b26e6298c1ad86b1104e133c2a987db1d8e04bc70e92fb16553b1e02b937314c60d348c591571d8d3fbe35892e30f9e073c5954fe186b62d9470f8b809d8f16b4358835b104e15441a682390c32190c38e883906920d943a181c11b0a159c763856f23721af43418da9260e398c97b4ec7993a2f8c6354e6387be179a531c05726e61ac40a4855b19660d241a68a6306ca08e45378acf06b2397438e840510720dcc3a184ab155932ce354939894c7015c358937306b61c7441c814906920d341b2915714c62d1c18987431762320c645c6d92231298e0a4834d2316070400b915704720d241b280570d62312c1ad882d0f9a156c6459253267e15ac0648a631356245c321864d19660f0c8dc8681098132ce6058c2b0db2177a645c05726e605241a4834d0472462c1b286b1271e10548a8881f16b615ac23c847514c63ff432692f727423202638c4ad0b66335238cc3c30e324752634c4ad1b3931362b78e1d23ee4402625c05718ba16b45508c4f0d620d6c6258b1118d2311477d894b0626313429a863316fa30ec16686d9172604248ab8343062131a602b8c4f18962c440a48c4d95420d6c62e86b10e3a209c18988390aa22df4166834d2316361411c9157038231649cf86d723e5312e550835b0d624dac622856f0e3a20e443b911516f9307618f8b2c981b0c7c5844b33973a0c5c5994ba9a5562cd22a2c31f0a892e6e7cf8a6e9723496c5a34b81a4aa2c025b2ce1516552bbe1e187cf18d2130a388c2910e212aee22d840526012abe0e78aac8f9f1ac43e74aa58c76251228dcaef23a912d62a98db886572bbc6dc4057a2260cac02b8b970656015c87f831316590cae02b84b5157643fc59881cf06be1ac45528aaf183a133c2a9831317362d9462585651702146c19583b5170f16a42e14b8180ae12d455d90ff16620d7c55286b119160c4c5cd8c7118360d944d94b6586be322c1898b9b0da612641e192031c012abe02b84b50dda159c66992b4954b4e7402b84b50b0231c42ad8149157643fc59881cf06be1bb46698cb3054a4e3436386a9069a0d2411c836504ce1df484a870b0ad64e0a54bc36514c929fe76384c0896b43b425a4a618d6229846a84a658d8e127c2ba91fd0e1512d65c8805721fe29fc25a8a6518360d9435884cf0aa62a5c4d98aa5162a30140e78fe0952f2c8455781cf181a36e2532c0570d622e4487f8a7f096a29948fc882706261f6c5b28b8108122f12532cb2115ba2c54415c36b136512d602b90ff1722159c25a8a6518360d944154a6d80364b6a415c5670dda334c53f86b1104e133c53690950aa62a5c4d98aa5039e20ac6dc4a97962a416c5994a7f86b24822536cb21155e323489e8359039e0a94323871294cb1bb46698a648e2716b441c883d0fee1c4c401871f1b7209b430b8a7f0ccd29962d686b1152e29945578aa514da29e254bc6b106b63fbc4a588270c6642542a890e11ff529b6363849f233512d6376856719a643fc5c885ad0d62015c536835b096a0adc1668fef1296209c5d48633212a15440e78a610626447a536c05714ca2abc54b8aa506b215d473186c714d912d602b8b9121fe1bb42b38cd30d6e2e1c3698c1b096a0d94097835b0d62252c4138633212a44f46268499104214e42ba8b1518e6073c5304c4d9866416c626513d98c2416c6464b878d621bb4669835b170e3fbc4a588270c6642542a891f9249a04bc89e524d8d6e12d41a686cf04724aa49cf51f9a50a2c8289ec82121c329840e7935b15b942762ba853f23ee21da606c3bd18193fbe5ce83131665398e5328aaf14f22a941ac849916c220b25c3cb87160d35ce03c919897532c8456e8b1524122c1c24c93789723156c0a480570dda4e649ce86a919a60d241a6918b06ca08e44d5841516b615ac23c84751ffa4aa45314b8786262dca419c49510652d8615c86cd0e692bee2b591b8956b19248044ab38ad6248e491870a9563140c1fa858a954f141484e4a7d8ace334a53bcb2706be2aca531d39f227a1c3202bd0ed00ad09a66b9861880af4e6c13480570b06298c53b90ff0e9e29f455386b5167210249618e6300ea2cea553c71d25c620e463c8877156a1d0a53ecc0715f61b1c35a91b906ca0dac60d8b6694ef318c3a786c721fe2c8c35a91b906ca0dac60d8b8c94c7015c1ac90ff12c70d6c533405784d243fc02b90ed0d62298c2b7896325c61c7441c887714ee444c5c34a778d62209c3ed871d107215bc36387431562420490e870706ca455c29a812f0c86306c2d485ab06922ea434e85de92c715bc1ac835b25d64c6c2048963210229a431987dd043220fc3f685030e860e142c64a638d624c8c38e88390ade21dc55385ad1df614d48898b608a6b209c3ed871d10721b1c3a1921d0a6a0d9409792bc80af43b487f86b104d24e6c53e80571546298c363835923720d941b58c1b14ed29f67f786b106b61c7426788390aa6438443b91f918ce29f45c851f98d62133c2a9871d107249344c891f8a49b47540e78b130a0a4c7a8fccc3114fa2dc2870c57125da319c0e791d51b7230c4415c3b510553fbe57b831322262d8a7f5c3bf1c01387e20492e498d303240e282ee972715bc17f834d06ca04bc8dc8b6b8d0214e2558d21d1fd6) (ReplayFast.packedGroup 6 0x15f45ad44a198ba30b41ad8a8c862f31ac9be8c1686234c7c58242698932127c61d4057894209a402b8cab06220b1c166921f16590c46250826900ae32ac4808c1c84d3015c250826919820c5c59c8311059a4bfa188c4a104d20c442e790f318f1173e250826915820c5c59c835f06223fec649805719821abc2b692bc862f4be4188c057094209a46608c5306221604649936115150c4602b84a104d2330462986af158231e42b88317059a173c649936106222ce22e7c317059a09a4250805719824e14545431780ae12841348cc118a62e8c2e78c9326c20c5a2e7c26909422e8c02b8cc127321aa49c28317862e2ce2188c35f257909a613484a10b9e1b7c87986df04d212842c086c3130a1b643578a670a262a6461f8b0906be252c35f856f021218cc8dc8b9306ca0c42533c6af063e299c591856f26dd261618f924e8d87445436146df84d2128436f831f15f2143458b46dfa5e2261413484a10dbe445418f8af98d5e299c58b857126dd261613484a10a6a4bc44c249cd86d629924c2c4a104d214d42508269270a1b0e18d86c28dbf4b642868c348d872dd49b08b8c8b9f0b341638535863e491a134c4a100ae2b1429a8b3d06be1ad42e782690d520b345d39399192e15bc971871d184e20e46089355198509a62508057158a14d459e835f0d6a173c7fd8c970ade4b8c38e84cf104e309c41c859b0fb630445c98cc30472191c1344535858e4542266c56f0d9221dc1b5883923721f7433e85388943015c29a82c7059a2734250921b1661128636184cd094215944e68535059a0adc354905b13091b0e26689cd0a6a0b341638240899b015c4e68535058e2cd435484a10aca2af415b905a89434ad42e789cd0a6a0b3415b84cd130a16b435881cf06be0c5c26884cf104e20b45b986df0c5e154c250878f09724b5a266c5cf0b5a273429a82cd058e1a5415b86b115ba2c1c3618bb9164212642fd84cd16660f0c5528af89773173c4e68535058e0b3456e86c30b5a0b4c35386a90292156c67383730ad610148938643181e4bca4e6c5350d523bbc2b289cd0a062ee24e6d1f3063e47cc7778565139a14d416682b70d521ac402b8bb1159e0d7c3648cb3194215bc8dc8afd105a0be4342872f09ce3fba8f9c9cd0a6a0b1c3588057168e29ac659932726dd32ce65985349ddf3bbc18f85ce9ddf14d416389cd0b9e0b347774791839e0d7c3c88db8939b18044e6505b8b5a2bf63588afc939b173c879805720b614d41668f9f20b60d642e785650b5a14d415b86a90d62273282dc535058e1aa402b905b27322caa8d8c57525791db62fe8cb68a6b47cc29a80572456180494290f30ed93f8636a86ab0fef16cc8d8476d8a6a015c9428ffb191e47cc55e81cf0aca31d495584890d8e1fdc28180e7080e0d2c34d83b51b721fd484a876d0e151fde02b8535250a3fec64791f318ea127c55e92ab09121b1c0e787f70e16262c1b28fe119611fde41c883b0fee1cbc8708db8a57f191c15287130e0d4af624f84d1136618cc1b288eb0a714ad637085cea55316d40fc85e2a50b18042e7524da1e200823dcc7d3212a127c2ba84e70e1603e43dc520982920d228f9c60123e547e61e28330a3e714d402b91511669475602483cd003e079a8dbd10309cd454697885cea27b1a2429c511f86ca340a832c23910064e7a6d4d0f3163520ce8db9117107e19141c7858c8a6b18042e790f3106614bc2e7856500ae2404358853506b220b441387db0ade2e4c11c8da9025e4b5429c81cf092a1a148324da98d621c7441c834906ca26cc3858aad0d0636a229ac6b1168e29bc58f85ad06b6252c31985352101416e2e786b900ae1ac45a38a6f163e0d6c2b6849f21562c045528ffd8bfa2d22419c5cf0d72015c7fe883309ae128c36c8ddd02924afa419cffd0b9e159402b890120b605245958ab71942398c63581cf0b5a15c436380e7223e20e441d88330fee1cbc6dc83b50696140c98b511f99421c2c4c583651fc23272419c6b1107220ec4198818a1c30f94272505b8b9e015c35883491ff60d94731939518d53ff6480805726b205245b24ffb894a4e62188d15706213fbe8798c829df70d6c5564e6386b62ada625c1d903c20082531c31b13ed1db61b290848b9f015c5318cab158a315c66086b318961aa415b86a7058e0b4c1668b3d174e0d7c364871d1072398c64b84991df6173c3b64e63974e1b2466081490ab6339c1b9856b13161c1c65e8643181f11bc6074c4b80ae298c6558c570d663304562835b12961c744138633107215446c28cbd1896325c2b78efb0eda2e4c70e88770c2214d43219157025e2e9c63e918b0dae398a625c14906920d943a1858118f9298e02b8a63157a4dcc59a81cf06be32d49828c4a9fc31b5c8424ec785721b2439a4a6398964dcc02b86b114c63b1c5378acf156e15bc1ac85ad0e3a209c77d876d0a6a20e43ed86430c9a2ab443b8e1d15961b54540812f059a0d348c591571cc707047314ec794c6015c62593731d8e0adc1668b9116ca1ac41ad88270fb6387409784990b5a3f8485285671df61db436486131b522b9a763c0570d62312c9b9835b104e1f6c38e883914c63b1c5a38ca1062638745d8812f06924d1c1b2874319053b1e358805718964dcc1ad88270aa21f6c38e883914c636147f78ec71fc2)))) (q (q (ReplayFast.packedGroup 6 0x140c88686ee8f7311c485f46ef832e140c02b85610dde18ec2488aa50b4e167c34a935902de11c423046ef832e1ee43774a6b8a1e36a23dcc0570a061ee2377d37314d6065c28a86ee95774dec5814ab58a2a143c61b4a6ba6e629ac7fe83130bfa2eca536c6b123622aea220c4410df929ae02b81a11591208e6c48124832f18040cb47b98ac243cc07381a1181236240bf428f82920dca0cbc057032e2b340d0828e862f2c9c8d88b1a851f015c2b084bc832f2b3453581970d72015c2b086ed10464cec18b82cd14da1ee473284a315561b6466d80f1066a37743a88bfd0b7605b43b5865b1bc62a2c213828f159e2d1c6648cc5039e2ad2147c6b115de303c56081cf156e0a3c56847b98f72065c32086b90dda015c608c5610df91ee641187b911cb17f466447b9832e0c5c16688e510462b3402b85610e26039c0d091cf0696061434d84a7076a0f1c22992dd0b4a11d415890cf00ba07dc11881c50f7236e2472c8e500ad303e5a48b2b051e2c0218bc197159a43cc02b8561062e43d46c48c0981ce049a411cacd16422b348868057032e15843768775159a19049ac848b0b4e05b441191ce98070d6497548e58afa23925dccacb039e2d0a5c9cca12362320a5b1d27f168d07360e781cd13ad1ee62fe87f50f723212598c1a10b4d2c8634e90ea95df3fb4801861320112b3602b8527032d2b0654a81cf16012aa61d083e094d74be40cb49ab8bda331a3dcc6c70f7126162048c0a8edf1afc96241978c02065a2c0c31f14d5128618f8b0e8657312c8694197832e16042508695154a0b3416386b126762614775876f24b616b44d5849906564ba454049ab956e2b0460b476fa6761dba195c1cf06560f0c92a44a1832e1604250476f96022d1c5378e1f1655128616682c7056e015c2508aab0ede3ff44d58acf252632824d5c05715562aa23b7c6b1154231745888b7d18be31141af85ad0ede191c358871d1aa220e4298935489430b3416382b7094226144d585ad24b526ae99d86b11c2a09a459990a489431ac45888b4716922c7c57385ad0c8e125c36384a0930b0b340a489aa8b03015c34e8f7c894338345ea431186262dea0cbc057062216044c28aab159a065c5678ca1093212820cbc3110b0226140cb8acc9583073c3e7419780ae2aac577819715822a5257cc6410df92bbe3588e63156e305c41687cf0f9a073c5778b2a959b0c442c0898500ae2a846008c5d1556311420485ad0d620d6c1de84cf1a32154c2bc93571b712aae2bd87828b030c444c285809553367c1df85fd06562a7656881cf169116062c08a77153a2b3c5608ca0953b160453b8a9d00ae124431d86ed22d22c84554933b27150cae19591929553019c99d8ab71656073c1df8db90ffe1a3c136829f0ced2a762c08a77153a2a8e2fe8ad0953b0d6c9c58d9e94ef015c53b8491152f17f462f4a779542317402b85610dda29dc2fe8c5f0c762a942d3859f22d215ac5888b2102de2b3253bc52100ad29ce2008cec94c3436c7ff49859ea2015a18bc1a100ad0c464c2831114c229cc18b82690d6229dc0cb84a1159d29de54a8af918150c5e731831694e7015c0a4834d0afa494a530c6b118762a841ad8a6123623112530cc5d18761b1c02b856102920d248c5834d06ca005c11c9157267e49243268c5926d22c4492981a1062611ac2d38b7d02264c2225ec48f0b4d0c463588a61025e052418890ff097a2a745398aa918120d6c9b14a7389321ac42ba85390fbe1f348c983c314e512f66098c67188629dc9be431194c2052487f8311097a2a5c0cb92ce952f2c0c189911316dd12f6530812f093e15d455584bc94e74c8c8d844bd897a2a5c60d44bd8aea127c35885390c6620fc43b894b14e50c461888c311546300c58981cf09790c462d68b312226125c36386b10622466c5b1835915192cc6582911324a1298602b918b069a4d640e09093152526164c28a60957717f46424a67a6ca209a530c6b114c22b3c641835b2362173c6504a6180ae1bb4530863b22d2299c55d8b20959b073c86b90c31ba12aee376863b22d24cec2488acd04d215845988b1f18762ab40e78aba96634cec56686b123612b3603385611cc62adc6358b2b0d8e2b340b790c30b452b360e78349069a0d9411c826b0efa425492b4abb8c761ac470084cf076a154c55d4a678c762b3402b4a618d62015c2b08b310b9e1c4c1348a6115a22be46424a618c8e29843638a6694c32ab477d8a608e27015c2b08e63156e31ac65182a50d8e191c5c98b2b039e1c4c384836505fe08e46d1939e972731ac3638ab71cc6015c2b08b93222a49925c9c647054a1c2468a871294c329842e08e0096671b1c3648b889663015c2b08c3b1542317c363835b0b9e31142ba92bf038a073c8698b10964318ec24890bf08e201d2566c5610afa3c5a564c5610a562a2e24585a6930b261454586b10dda015c2b08cd3153a2b042fe8acc953b2a7457c8c3695570efc872853895171bb402b856119a6261454585fd22221af43678ac115562b245334af986b646c2560c35b27152a2e37680570ac2334c35885fd211a46c461c4a678aea299c383812f107241941a64a678d8e15d424f91fd0e0d261637680570ac2334c2e789850d9e17f42f68c9a930b3df402b46df892e3faa361c36b106a48da2e7c057082a) (q (ReplayFast.packedGroup 6 0x7260e481cb167917c62fb8609149e17c452546098bd617ec52945f78bee180c3048cbaa7374e6c52885fd14b14e6e30586051985226635c889880e3009403853959bc609420a8c34302a14e46297814ea71f0e9c1e6538d83163dd20f9d14d03e50306060810ca717157429385a6a70700549c1538985820ce29c2c06300c23b7a9c1c01d07994dee00f801d05ae1d424dec9bd0c022722807c2fb201d4de631c8ac08b1302942c441b9837207fa9b8cca518a2144c65e4745858a01141764011801600443a2536f883a207a6c8c57d1b220d3a56ac31b063e2b529b5c56d0b194da69aa8d1519154d9e02481eaa6c7195c2ef4a91a69e2a5454791110d9e17b454852e7a5ce434a9abcda30042036417653558b660f742f1523f858a48fc82d534f8c022a3a9a3c6a5266b4e5c1ce4e0d9c1a1c2a998c6eb0ab61dd291ac6bb24694c9e07682f0a4cf1b5c933908ca64716c42ef531f884a0d3a98dd0830461406e375901aa62f012487a4e3d8d6238f2983cbad06262d0a0e0c25504a2070419451bd8aae46f23dbc63b0f6d4c062d88b4e9fc705247f152ff880a0ca297dc13724394be624b84e4a01f0be480752f78aae1bf2979c79d066d3dfe17c82f71efd130e06784c2a5e31a9c34c830ca5db08e49cf52eb969e093457f4b4f8c722d3a100c5d904014ba641481e89dfb0d7477e42db86b20b6a80ec6352039118e03e8462851f156c1474f7d8aca4e8a2c2c3590b0925561ac89549b0702646c145818ab61602417c557105d058635a816088bf1b4c7be445d88be1bec22e52e38d621c72970c1dd21a54b7607692da8797011c1e552db8a4e473a96cc35b054a0e4a96bc3570e394b560ee8216a59f06742c652cb8ade4402962c40b2146179a75acd7f1d6a3ac2085c10b1bd5377668a8ddca57f041418652bd84520c32835c3df0cae41aa083d2d10042035c0a284af020d4ad636b81fb23d14aae0908184977f2efc81983911fb9090693b8240a54f0da48dc52978ab62032949c1f703854a1624c84c0a11b1b5c2f140dfa5a2037a5fed08d17f9037e2b2908b01be008293fc2d102a932ce2448cb3191d496e010814525bd495e25683b2820f041c0635255859a322a929c6d926e1494623f924f8ae2443a924cde51905491e0b69358a3eb47d4580523f8362322a91ac2c51b39487e11e8266a43710245785219855a418a902c6ed1821480e07390b0a03b194c2054ff18daa4a5a7f6d0a30135097612e901d1e4209847f8425d9fda09741318f189fdb3c1412f8feca3fb0da419c51f388d60dd28d8c69b23d116060a38580a3371bf490c8180a2a308f419b478b80621e2a893c1b304ad26166358985190543ee3ed8cd6a1eb0e8c01050e588ee14023cac3530f29436e70a8a6ea1271aa4176508d8a2e4cc25e0c70b22022f02843c1770df94216321840aa0cb1ad491f505b8402322a804c35523b5400e20c845a9d6b0f9475a4fef88d211dc33a487f8ab612cc0a393970ab60e740a3802084d309a443f8c448eaf1bac3ab40df987a037c0a280c7022e05fa7f5c46d0ce13f66513851114913c5e524847f14313bee36b8d150d553bbe1d080209dd70e846d14ee586d648d274ac2bb1bc939ee18e8a3495d30c7c5744e6386d22f2270acaf3047a2d1a6eec6d9252d374612883829b5303740104da385920b2c0104d15859e34526cfcabd0a222a826a1c4ab14d53456168802099b705bc0b9812c99a711fc2c84cb38ae231aa599d2a71665326e1b483510e16481419d4c6797e219345f649d99dca2762621c5110a162c0a61ec5652116008406f8406987305540c14c378e1a372464e856f196130ce03e8e7a986304241834c1b81ca0bc2607c6a9061130261b483511d020cea601d333063e0c4c5fed33516f92f063628bac977f0e1c1c48fd897270da48434b33986615d461e4b318ae215bc5144b278dd218e43ab4b1b944e0c745884aef86d60da45ae4acd977e15d45e04ac9844a088410a8e94958315843ba40b9817202ec3554a8b8d7e2cca53bc181023a060a536ca270a0e28d2231c56708c529ae2ad834e93b32cd419189e292bb0da491b471388fe1c4a472c56f21f51606259839c894312842c047138776144483046ef86d631322e7c6391a851606965895c89430c7c4ec43178c721ba4608406d832e140c02b856100da1244598406d832e1bbc03684a10b020c5c18f8a6a8b03065c28186ef0942443447244a18c02015c0cb850300da1ae437782cd0ac21c4c73284a30db237740b68a8a862f0b34978406d832e1bbc18b86d9094201b42e791150b01173e28190eb159d01b60cb86ef0942173c28a911500d9173e0cb85030dde128418b86d90b9e43ac66445cf80ae065c28186ef062e1b64250911518060b343588561054a173c5a381cf099e050439b823905fe0d94938819b1515173e901819689431bbc0cb85cf0a2a445425045cf8dde0c5c0cb85cf15461b6490145cf8b9e065c37791150b5a0c5c36c85030d62480c99d84cf0aa629b45a481cf1db929b635884d30de21b6402b8561054a29b484283650726066c2d34a6d88fa4d9a2e7c1970dde0c5c36c8503059a43ac53b43178dde173c16686b1222a29b46018ac117260c7c18b4a6d832e1b8438944a18bf61282389c6ef15824454166933b0b9e29b43894ac1832e) (ReplayFast.packedGroup 6 0x10542be834e8ec70934393c081050d1ab60ee8282871f085c69d8045276903fe8a5859e8047008c18f80fe8453179c237832881ff008c07f80c90df21adc18e838f0d5a1d8c0678727030a08a451a81090f4b453c091422981fe0324011831d071e1ab43b180cf0e4e08a41728d9b071236fc2cb8d5f0d6e31f46e786f90d221ae437b852d077e168c6e1847908e20dec1e483291866065a114c6ad01fe032437c8023063a0e3c3b180cf0e4e061435b86b90dee08a40fa812d0a5a168c86191748ec71adc35c86bb1876357c58d472781921adc9e78d5f127d1ab61c78023063a0b9407f87d10d5a165c57480c90df21adc35c8229187631f49e78a35030a0efc02087630e4e0fb43d283911b4a1d746d347a58d72383c3ae8e108ec71a3434a8119257908a6346869522320424091822927b11ab66dd83911b350e3e011831305ca0b8c07f80c90df21adc35c86f70d762e2495b925d09421d8c0678b9f12e20614033838f0fa2121433b8bb2871f1adc356829f0bfa2ecc1558a8106ef427c136402381fe165c06486b70d761e9458f8ce90ec62cd4011838f071235746af83768ec71be494a43778d721adc35d8b11167a0efc37c819d12ce06144c38b2b252e1d8c6cb83771c51357e34686952232042411581229abb1be435b86bb0942042409381230a42453c59a8185033a259a011cce90d721adc35d8b11167a36c46d68521166a11fc24283bf16022d2401182ab168f18144f640238d721adc35d8b110df21ab43498a6f2676442c4c38e010ad62cac342834f083a10145a380231c2a3462674c6b70d761bdc3e88ae90a422cd4242867716912ba670d83911b611e9657480ff0f4a032437b86bb0c020c6c3e88adf0212049c33b85211676121459647d19b5a0e4470b47a581fe032435d831b0f4a048c57481090fa12ba635d8e7a8f4b0c8c18d87a50d1a1a5435d822b15d2446473d4ae986361aec3e8c60115bd1e9606486b70d721aec4ef84a115d227940848123229e0174156803d077e096c6b68da5012634a2185c11906151cee13891a08e4f33a41c88cf685f31c9c39d40ff8f4a03fc34686950d6e1bdc35d86770fa2321458f8c7d1bb60c4c5c485e905f23202686d3dd16211f4607f87a50b2e1bdc33b87d105ca1a3435b8693278e343409081151cd2386c27e8dcf0cca00ec66193cb24e9343617286f70cee34342008dcb07fa10041f98e4527ae3942686d3c70d6e342467b8ced0cca330c1df83eb19fe4f5c68047d18d6e1aec9f147a58c0e0c7c07f86f70d7619dc3008b3a86171a34349847921c90be60fd91d3061903fe2cb87d11a1a0b9407f811705e60df46af91dd1aba0be46df40ffa782165c18587d11a1a0b943468695022e048407f87a5061a4f0a3d2c6910d1a1a4c8ee93e51be234cc23c85dc81ff33b46e58d5d044a02843d280ab228e03fa9e1c6b7174e17b42fe8bad27862eca9f2c3df1be14f0618f87d09a1b0b947348dcf03ea100468647d18fa21bdc35d93e50c02181c9e08b3aa7cb1aec30085f5166d1f4635b86bb0fa24f8e5a486b70d7617f459e47d186161f4418586f70cde11e43468693022e43929f0c60113c90c2e18586bb0d6e4f7e58f8e7b8c022c5a185c29f0336165c35b86ad05ca376c18f831317120c2c1b2927086171a3434a830b0612045c1138dce9bb71adc6b4c31f1cf5357e6af8ddb05f635a29eec3c31601357e17c82f71abd4f6e35b86bb09414f6635d803b03d206cc0f286f7229e07d414253d780924f2a9eac45307914f4e229929ca7a3033c580525d8d6e1aec92e8b3ca79f1adc35d8b1f0d6e1ae461d80cf13454f2635d86b70d724ccc6cf81cf278b315c2888caaa627145498945978b2e4f123e8c6f70cde1a3434990c308ee13da2cbd3c907de0ffc20183f9279e140c2cb87d0a79f1ae47228d091ca24f3601e875c8fa311a43e853cb8d721d723e8c5030d1a1adc35c86bb0d2613f40848c028b2f1be437b87d10d1a1ae43498491079233fc9e581150b2e13ea9e5c6f90f014f269e493c70a061be435b86bb0a224f3459e8cab019e4f2c4df53cda78e1be435b86bb0bfa2d2465b80cf13924f2e0d0857f0b414f1e35b86b9278d4f2635c85150c02181c62a53c7952e315a9e2c6b70d721aec3708b1f1876033c4d186b70a061be435c93290342356a9e1c6f72783195c33753bf8d6e1ae49df86050c1a315a9dfc6b70d724ef65108601144d0cf615d823d06794eee364837106ae38d29dcc639276f16c420553b5849a093c0f353b3880a206a3f4c6b90fd14ec689881ff83fe06ec86940b98172008290fc355243d4ebe124834c8eff005c3bf4ddd9bba00825adc41d16b54eb625193ab8db2042427e52f78d721bac97b51b7892e1b1c3a185710a0a46da9d4c52706954e9e2aa8561029d4e9637d8284806f00dc04153a38082020a66ec4a319b94e86732855d0a324e7e0238334a1c736dc24b90e2a73b0dc416083369cb7127c72d511b8c8e186280ec5b12039110e221911a981f159419848358ca6206a33cc69b181d185e33c859b0c2e399c33d88348cf320f426786790e113e660fd823096d715bc84a87db16d61c1a7a6c56306953bce359871c9dc714948754a5394a6057c0ac8ef294a73b8c0b18f988c133b2c7aa815b1e9917c62f8939a8bef29444f681cf13ad))) (q (q (ReplayFast.packedGroup 6 0x18ec97b54018d6638129ffc0e702594ff629388f4a7f704dc53353f986d226ca9fbc46717a54fc631f913aa5fb0d744164cc78a4e16825b1c55f25f92916522832319690596067816493d32d8c18f832313d12b965728313063e2eca3c4c789198e193466447898c8e1924662404d80be01343c447458e8a4d5a1bbc36300de0dda9f7c5b10b6a09629f6c5630669471603191c4a15f167c85785a0a7d7093c0e153e985760d4c1734b219642434a9f3c63712894f962558ceaa7af48fc3e3423f90521f1c074823e92f714441df897aa7ab16a433f8e7108154f3e641851d18b94f1e1df8d06a71f0ed40648790a28b0da43a1479783321e5a5ffc3bf077a2ffa334c6690df944f61558670a09b142c2b6910e9fcf445c50ac8390f3a1f7489e833892870d6c1a8894294273f9c50a83bb14253f9e1df8a128ee31dc4548826304be3f9a3b8c431085e4132215c42b221d16262c491450ee14d060c0803f02fd2f5e0228041030502ee05d8bd6a5d315fc2d2846909fd4b062ae80ed080e1aa425384a918960bba93fc6191c920cda926c2c5246a4932916c0b7029d472e01f8080a2331f9c1f04ba98daa07ec88c81090d5237aa120c2411751375e2b78dd70a713056242847f182947262f985fd149545668e489ab0c0217d465d49aba39226ac6614e858c6e3a124d5d1c91355426e00f82509dab0d0c09e4ed3803600540f34ed18c7209341434ecf8762109a649c63b213525d64ba8c92932f18f40ef8996886b1ba421a4ecd8ca64c02765c3c7232d1d163a287c69d930b1407482ee9d7f04242908ebd03f607f43e38ebf095a0f7427e4ebf9d823afa762c5b307ba1772760c045007604a275fc02101b24ba275ec2c519153aee31f828898cb31942b88c88991b1ebc6464e7d859a49fa6bbc4091aee14ea68dc635271e0ca219ec2bb06c2073c19e823d245a057c1734d138a3a344a619c36325811e9e1b18d1a8e570d6c971454b8c7209341c143e9883a1f021ebc1e301ea0bba199c02121160f14607422d8d664d020f8c63f186506363538699061103f6239838280a3105c008c6371035003e2a5872a8017002c73e83f307d23b2a005c00f1d96002c89693e4801f002c2348ecf225a0fd4764400b801e4fc47678469040e0044762822d1d7e08ac00793f11d9e11b40058ed4801f0044762822b1d8203f400781f11da9003e0088ec504563b04028822d1d7e081c9e78ebd0b920ccc8e583d722b20634769846b27d611d4767800f1da10f5e76085c90c8601941e8809b1d9900469e793d68013002400883d68eef030c062871a8ee70d2412c471b8baa176c35543e988024f1a0f8c46d08ee3b3c1f58eca81fb0a6c76a84771d964fb414d93ee80173b040d38ecb03e21dcc3bb871b219a1e9c00593e91d823b2c0d381f10ee643348e5829b00a24f3c75e846b1d9e4fc40078ed102324fac75d915905f64f9a007c3e91d95002e14d85d100a24f3c75e83d70016003c07e8ed308d63b3c9f883e9141a4fac76840fd81fa4f5475d53f3a7e6169a9f8c0a1014a4fc2137c1b304de094a9facde304b14fce37d8676a7e33af49e78e7c81f3066c07c8122a7df11b476a53ed87d63b3a9f3c00722814f3e9f38ecb02424f3a9f3c4691d9e0ffc9f34dab8ea236aa9f5c18902323aea9f4ced309c6136475d81191da14f9e0908ed0a7cb0f9476453e384561cce399805ca7bb11c406653d787223af29eac119279f0fbc76853c788d23b3a61bc7090d7e30da356c63d05561ab25abc36b06d22d52277c36b06d22d5a275c4ef09d61aaa9e1cd151a494f0636c84faa57b159c22d4f6ba57a3dac2178ecea57b10c42158ecca3831aec0d881e8a2ff470465e4e59815645fa6f7c31f13c9378635c93d481ef011c07b46039902180c517421f843e17242e58e58843f37bc2e38de084030aac10f8201257a4f047228e5107e644b468453c18556080495e93db0d221a3434a863d0cd617749e18e4107de0fcc7238cff229e04649e0830ca7871ae424683c8a78337cc6f88286a57b11a431e84770cdd2936526860114ad08061fe86b70d760aac25083f907ca087c348868d0d2a0aac31e82011ca2340472a866b27b2453c08c85dd061a37cc1434201843e08042348d088403087c155805d007a08042348e4484030aac10f805d0c7a005c34686950d6e1aec1fc84690cde39a41008119061a128210fc3f50556087c8a79295252e100467f529780864f2a94ac3eb0802340210fc63d08fa19bc37c86b90556087c1e4847308c1087e37c86bb1a5210041ff8cff1c8e4f6402e81211b8600e46d2821f030a35241728163125d49d61d183cea4030d7490050798ca64c8a7bfcf7f20f129e656e8a79039e2e5a92ec0c3029947b635a90d8a3bb1954337506987ea41a28e9c52b0a46160a8d5c01722eb007c1e74cd589463352669c19d19a545ce24b935ca28f0d7c03780cf02d54396268862b02c9369e0e28da685530d441544d518d623542856c63f2159427e873853c9deb1a7435385dc9c5307ec11a4ddb87e645ca6dfc49f0a71182677a86089b771a748f64dad8dce047c463c8c72221369e15582809b3719d46b6d1ab0cdd357e0fd85e30d4e0c22001c15b0005357625582ea94eb12543428a75181d33a60ee8c1a95d318f43ba481f803a12c40a6881e8fa3) (ReplayFast.packedGroup 6 0x25542c285eb12c3152c2398b4e8bd716c4889896105b617ac4af4195a11e32dc642850518bd06267b9818f031206547cb4f739ee6061c0c88f769ee74e347b94753849a1d4a7f3c1dd05e1031e25980c686830d0492e4bfb97f60efc6104fdf8b6e16e4a0f4c07819a2f4a05ccc07217900e601c80b89f8f12ac27d4f718b6e10941964f6da0e6198481b4f5f8aaa15f41ba4731815a057c3984efd80c6017c7894ecb8abe12447274eb9999e3bf2743c4d909b63e1a730c69d0d4e177a727c461233a116a6c1c24b0b724a4a654c41d00211cfe285849f0ada1cfa63cc6c50ade1c2a636d0e719ad305e6c1917d234530562518d130a3a4eb4a0f83a106692c962b78b24982710141974c0788ea45c25edc13709322e068ec9388964b04dc7f34953a63a254a569caef058604dc56942c386d20b0a569c36b063e2b4a56ac1d703be0082563c0951c9d29de2518880931b0da441391b91313470c34191fc930b06740b249798c023ff22c8cef30fda1acc1dd847f0a22341c2c8816321a124a6528831d1679207618f91ee90334b3c490898a8fbb32c44c58cb489f31fe42bd84f88fab2b545c047b7996e06744e444f98956216440384f8898743e426146c1a48a2cea30ac3691461139634e869509c9184634e84e58d461aa49fa439f829a0dca0ddc6fb0651030e0618152800b1a9c34e851d07c200140dd91e8868b127c30843038ae23efa0aec371220100d61a9871c800b147423783e108ee14a429385030d4e1a7435186a90d720f4ca0f8035000a0ca441a863900220cb437d8f5f272a0d141988a77058e0b341da816102ba0c0c65b8abd183e26dc83b90d886070c0c24f8a8b0ada13943ea872f0e3a1fbc8e8858b08fe263a181cc85155a302c4d1848521b105760ae8607073d05760b0815d060518462ba84e48607181c3008ca882bb127c360856d0c0e13943ea872f0fba1c743f7921d26d63efc0ae898c800b00d4293851d0a52507c18186150a06001415b83d3093e1b04357857509ca1f5431887dd103220fc743861120fd185628180050c2a1804636461588ea11a4237856f0c0e4bbc1cf881d0d46151635c87b6873f180463d4005873e0f842e282b707a60014592430387c2171428184b707a60c0c49593cf125232d424f856d0d8e13943ea86310e5e1f7441f87ef243a1d0c9908d650b160a740c880a5090a3982181c46f08ea2f4c2348503056e0f4c2a2849f060632cc36384e50faa32ac3589260860711bc23484750a8a11dc28186c707a615b418186a90c2a1ac40b08c2712af3b2c6d146158ada127c15b86a907a60c0c30a84e504b21f5496888191d9616b4613454597a61aa463a854519663b2c63e92d11a2a368c3588bcf17122a2c58f8353280d185624f856d09ca1f543ee88192102184430a902e903b1804603439f8c0231e2002c6af0d82127c2b684e50faa18c439787dd103220fc3f790810b160e7c3859321053a197c23f80048a8b26146058cb325110c0e24f89571cb500d6237847517a614a42938035191e2f4c3008c86806b1474294846908ee0f8423a941f283a1a9c34e8979006a41d41fa840120ce3ae42ef8675045644b201ac51d08de11d4281852908d211dca0f941d07c225e441a8bdb13122f4c41a941f0d4e1a7435484b7182a09646098daf182e15145638fc7006a207418191e8958f2b1c7af454597a620d460986b9182a36bc60b86a70d3a1a8c35484b706fe207401a8fc71ebe1514356800d23d120760c88187103a045c7ef4f5fa34a432c0424c139ee23d7c6098f6c9f8f3cf47a18c131e35305e7d68fc71f96304e309847f1825305616382cd0a892f6e5e986a9194231ac3638c1517b63b2c60b847f0e9641bc309902d04b20b349324bdb99424b4468a942104b22f6c5ca8371209e184c8124c158d5241d423f8c171d964b4468a942117b62e541b8905892f311bc23a8bd307c211dc2348c1512f2328465184850c8e41d24bcc46f08ea2f4c4bc4c1597a61a9c34e86a30d521ae425b83290c72004419686fb182a4e541988f71067e0d148d290531f963d0c0c88034a83b1474237847517a614a4a0e5421a5a234541bf541f81b603ac010541d8a4e50742b88c6b0c02318aa0ecc870c0232ca9fbc55727ed05961b08164a3134f9c8c4529b8a0e4a6a990c6c72641335635c8cd4903f106440f4d918aaa364243fc01b10fd46c635291b0a03718fc80d4ec58daa3b128fcc56323f11f462aa87d0a6f31ba49bc41b7836e4d9a9d6c51d27594d5636a935497a7155c5e948358c6a20d29c2c05f27094e8625193a09c5b38b4237802a8e8f1acc3a352718d6a49c25e0d1171781506e31a8dd0a83318f490747b187521ec243fc01510fd3b1e35a8ec696c31ad45b048058aaa20125c7c361171d47f61a891fca007156480153938ace4e4a878c2cf21e101d6307807497df18045f7541787420eac1984b6588de11a4230413f88ee0ca2069c54516c900d609f803501a544160229104a82b157c2d3407184be01c2a09c04503d5112602183a308920f328f1c69b23c550462ae85250b3d14de0768d128857126426889870c6610ac29b52bd8b1614dc23e84052579503e2b8874aa81b18f43f4518980ae2cfe31f894496732ce48c490e9167d502e2b890e2a81315c4a03c371237150162b7874aa807)) (q (ReplayFast.packedGroup 6 0x4b2c2b781371429471e29392c08edf18ec248876e9b8f18ec6e350af8946157485751a38a3229da857ce650a3242ba592c35716493f1e2bd8fc6a33b1244a0a5175880a1fe28b7c425065145b60d0881722f2324c9d1515f8c7a0aac14151538ad62d8a8a8c0ed2161026e0dc809a9f9f3f3c03e900ea0e716c46d950718ac206840bf9135024d41be2af90b6824b15840d0881702fe453c89a812485171964145846f103541b602081e88f3f378c12b442f8b5a1e7c3d087170282166c2e1922f085e187254dd40d1535417e024908a95371ae42b28a9aa09f128c7f0503581da20a2807c5651ac2101c2548c389f9f15946b08407069612a42538fcea00b039c2b281a10a4e06142d391a7009d3ffe2b280f3165e013c8e7804922653fbe9bd83cc87730ee41994fe3968a1e7a7e7c3cd008630e27e4c29717a53f0635292b49f2715949fe80e70a4e06842d0813d02fd3e1e9f893e700d93dbe23782ea9edb03940bf4f6b81ca35327b4c63f0ee93d9e2388e4e9ebf1aec6494f5d8b624b127abc35522a1197e32f84329e83140c8c94f318d7210d257fc24d15fe152a675cfe3051d2d6e5ad834326dd2d6e31b841d08f20cba0a8cceb16b61a940a84ef9819234ea0a8c559083a0fa40a883749d7740bc98f80209cbf12c41a74e038a3a35826d8c0d9065536a606c8d9383b2312c2db90589adb15640a14ce79f9e339c124902e9aaf0d745334d538c7642e2677c3c527d930f60778da8965f03cc5dd86a9080d2b4e364837112452aa61ab93fa953710d402b4a618aae355a26dc4db1f15297603e8eba94170dac4b94979953638023ccc1c706f51dde1a891da8ee30b1c904473381e6424c60747118d6645ba381d00f1f0d176e31e8cfc8bab15742cf44f58aaa10d222ec4db1f110c3e127834c8587011c9af425d8dda18e46778cf4848b1b34a0441bd8df602ca060cbef018217e40c7c6051979030652885ed14a902fe02485d6801b1a9c34e86a30d5200342f140b3a72a0e0a04cc0990c021834505409997ce1814508404f8aca0d2a002c1210b45000e0018469000900e601c815f02b63d5a01cc00b02b23be2002c5d90cea08ac6b640038baa1764060906909ea016c11581f9000600841ef846f08d211d400286930d761bdc35c86b70df20ca41a7845b101e00dc06b869f050614b48b58145009d00161ef847509ea08ac23781bd08d2016c0fc8003004207ec2ea85db018241a401c87770166026460d8581009e0014888852c809f08640279329017e418481a8f691ffe0b94332818992f22cea05fc3f51ede41c4836900505ca170459185331f91026601085d908de06f43bb809905aa4d62059d04f101e46842af80b2813341a440791a10c7e00448b640338bfa2fca016c703165d000e27a81f903f608ac02d82070baa1764060906908d211bc23a83df004206f422e80030236048410c804f005a1ddc35d86f70e660ca4144932922ae354c6e782e504b900b6090811b022a11a4019802c809f422c83740338242086408d846908de11741ef932903423d7c1be82f125be00cc95b84bb1ed61f52019c0990066013c7918ad301a502667da86e115dd013e0af82c31fe60b947ae403387fe3d9a016c0331f82298481a8f691e623ffc172802c806700cc1fa8f40806700cc1fa8fc880670fd402f8f93206e41cc8028f6d009e063c04c82630e21000e27a846f037a07e402d802107be11d423481fb0182000c088811922a6362405f82190b4a0d1c38d93291aa6397c7398e471a6a39a40198d92800711a4060846f08ba176427a822b037a07e402d802107be11d40fd85d50bb641a4187811f0072507c05b82190b4a1bdc122932906520df48ab8e1b1b62391c69a8e031b2606240018770861f07e4234846f037a0f7c23a81fb0bb6049c3cc8005024e140c2ed91110a5a1a7c2d1855505e20a240b08585105a1f3422e80d30faa0c3c95b40058d720014845871a8f331bec8888ddd0b4614b2399c6f90b3d13d6399911309e74e6c30091c70c1a293a12ec25d14be417c52e42458dee41a41448201048906f6891802a818300f43cc81bd018207ec02e40c1807a0e843cc81bd079e4f2c27981110232043405f80c1080e1bd438d44f38f320f7c0dec03d27962aa427a84f3022204241029175037a1bd46894799807a1e649f18c3d155211d47f7820522ea128c28e84fb0da2456261ec799007a4f2c1d083cf08de01740fc908b187a1c6c892d125005530f6845941f000a30f48e781a3024d1e6601e805d03ee4f2c1d081fb00420b4455493c3224611d48e68cdd0f3141a601d915e9dcf0f948344e7d80be019477340979cfa0bfc0aa4003812e000a8bec13714c9185e3238616a2e341ec52c50e7943230bc2ff8c26854f0a841538ad0a11f1ac43598c56a0ff018c02f80651e293776845833089bb494c6ee44db89ba138c26d904689bb412426e9054a0eb41d418d8319146941d64fa8323171141bea0f8346a0cf3e5c3a250598dd61aac817c4b3205d413e0d0856102fd40be25880209ffb3ff45d3902d864627ea7fec31b06322942398c73106320c8c4b8473192620c6c49f402d813200b43984f97875e48d27b9c5b10d55255628485131455087652c82a513ad027610e809c8bd725542c289610bd616144aa824d0d4e2d3e1be82fe8bd7) (ReplayFast.packedGroup 6 0x232448d4db19b6234ea8e3c1e11b992c5612481c28a27471c84545098a26142458a52c18d364aa484551c78492471a92fc74f1619265e03b8996a47b078c0748d4098df2f0c5ba8c53230e2a62632cc650ade31ba91ac31b063e2b828d4c237235208d28d2c83105d9403e02791a5201d30f68a881e103b230f28e3c1f90a9d350e2b58d42a2a3434c17880ef1b4530f66d18c3d05d9437e1be82c7042e435417f504f8d0a170a760cec103d53f262a88d849df31ab40ee82ab26353ab600e9356801b17d4300800d01ea382618d8ba09c0b17d43008c5097f70eec5fd4ddb8ad63f225d1d39f1ac11fc631f87f0801b1804006860701ea3822308c6b9209d0036308800c96ab376c7564973816e4d6249dc51d0946158c677941f1a2518366d180e105d90036306800d1922183400691b70c0243cc18d805701ea2d5c53d8ba3172e2e0c5aa890106b61d0c11e82b710574bcc41c460d801a46dc70286010aba18343579151238e14dc4b9893b145a28e41ae882a9c0b46dc07a800d0c0203b418d86af12da2e5c4a48517033a3f9486f8b8316ce14747cd4d9b86362ff261ac37d13a91dbe2aa839e801b03d400686010dc3181c704400d8dc20032287c50f0a2a30d2006c61100191afe2aa8cfc801b003430091b7063603d435f86af170629ec5ba849706b6366c5cb876f1c0a3be45ab516d8d7624040728c1b0d4645b23b7cef31c021dbc1dd8b66a05b11441e4400d8c0203d43038e09001a18468db860101ea1b747fe86bb03ba4b54356861121a530961dd8c2492e703d4816400d8dc203d400691b723de0dfc07a86070c022d5c704831b01ea180453d8b7517462d544b98b970a4239ec1e48b67077640fa4b9c35b0c0203d43578de50d120adc4b98901033a25b25f2d07d17c946de300853581ea14d28bac7f70bbd003636e84f301ea00348989174801b00341789264a2eb195c1ef85e4801b03d493280e921a61aec00683dd1b453d7e01b8184821712bc0854ecba05e0d3a542c5a3023a167a4aac95515093296a0f92da980b157423c923c97df144c2848c0482171b640854ab3a1ba28ba4dcd181025103d630089b915662fbc07a91c70bea48d2648c55d0d72039c0d085271f26013c2d38bd9234e06124a4c35b06ba2522610c6ed1ebd2cee1e18d06937317d464880f50c022cec5598bef18ee4b0462884970a2a26e41ae831f166e3334652935d184132462fa8c9101ea18049604c918bea32423e2c4090f89324607a860115662fbc59d86af137231441ae8515063e2cdc6668abf1d9630841dd8987186645d46484ecb8a4239ea652c9b50c7611cc7654b2586c2497a4b9d10907ea380207cc917236e25cc06480f8956717d4559860101ea2c945f090ef24692ace30080f5164a2f8416686ed0d7e329436e8bef18a24dc418f8b37042e34ec0f081d901924d84648902f222a2acc4dc93cf18ed2ace36c86bb222a1d1469389b90fce0d940ce8ab31a652c9630080f5164a40d491a4b258c0203d4652835106d21afc36e86af18a24dc418f8b37222a26e40ce8b25124625cc648856b18ee44a42ac90df18414f862aa86fca79f06745a841e7803e00640f353cb98ee329466c8c50961b2c3464353c3a37a11c49cf4bef81ea2fba0e0c1c1065d4e8e093921102554e7e252855727370e7c05b8372a72b422c355428b8c6a0a2a9c6c6a5069d4d8e0218184a63f18d4329866ea1c31ae437584a50d5524d60ce89349f3304dc9644d9b8ae21abc41384d10fa618bc6cd4e75869e1be43554d9b892e43846db4a859436143450f4a4184920a0a46cc35b150920ce37b867681eb4c7c16288d91676195c41993631b3603d4520931e81eb1bac2c180f494830b1435d86d7148207f43a285b30fce1772520c2c50d761b5c2f285df0fce16d43a240f58dba14b47cc86eb148239d2070c0f501c1366e59d8657167620cc6cd53898ac64dbc2038335078a507a9b7c563094e422ca0f83c706954dae2da86a50b66507c2034d9b891e366a520c60d0c021d3c5204285850641b4142494386ba250a9b1d36b08f24d8a9b5d31f26c63af40fe85d91a6612b43a253639d8a4c7c9b181fd0e894d8e75e931f90664996191831f27c126d631d89b494ef4e8453b50c3a73e101a7ccc60d0c0214545104833986220ca73dc63b0922430c3274e618df619c26afd3a10a3229de1e68a76986307ec0848c3126160dea419cb3b1066357c0fd86d71cc21794186848f08ea19bc37d80ff022e168a6afc657167500ee7148f99007607ec36b82d1263d20ce18f8d5f24ca0d9473d8833165b180459648338ae21434419528386ba4a0a1dcc0e707714a4e2529292a6bf016c119531f8fee4d8a6afc1fb0dae0c246af84771cc149960fd86d724c91d963b2826ca63b06849ff4b3b8c022cea554c49f0aea2aa2977c0eb24c125e624b8978a5bf14845d440e181c20082962c6431cc14afe24f857527f50b4616892bea583445491a40c7828e031a949c6b90dd626b43b55289863e2c5a59dc6070dba13cc8ac86d703f60c7c59d9265858a3b24186810524c31fdc95a52538ae2248a764c1e11d91491616288290e82434a91ac31f166d48261ae8ef2a3df34ec16390d303b2078435d86ed23b702ec06c8fe0a3b312b47f051cf884a152a8e6c149058e4d6250ac35706e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xde417886a90d4e047c070852d1eca1a8c88b8aef0792414c4a1908f105a1f3438e88390a0603a406486bb0ad2253494583e31f7a30dc3268b0ca0a703a4a0d846f20a5445e07480d9001a506c23790f520a746945e34f6581c20bc406c80e921a61aa4351869d0d4e0b2408f8f6515de0de48479053197e1abc5db90938bfa2f6a829c52d05e2047c86982c901d20f2424983e313563ef61ee93569ecb003435784930a5a0de41e48eeb07c60f645e34eeb8c022d5a357c6bb285a18dc05945fb8d5e20b43e686010c0e311a070c94306f203b499382ed03b20784354869d059617ec88e8aef01c247e488b8d1f01863d9428e8d1321261bec77584f708d611e433790529ecb32cc2c18e3b1f7a3d94796815f134626cc4d750538bf603b417682cb0d3a1aa499381e103b20de457780e123f2445c829851d21263bac27b84791dea26aa88bc557083e0e7a829ccb30186160c7de8f650926347c8298f2d20ee18360af89c88bf703b417682cb0d4e1aa499381d9001a445c306851d0bf6506c21080e08bf7250c2fd460d85da1a9c34e86a30d521aec20390930df618340595117a30603822fdc6af0e3a18042fd883916ae445aa1bc6b10d0a16ac38e94011072308aa1ac6b10e3a1d3c41c91b922021b1c3628b84a86732c42b88c80a8630fac1f2903ca84731746f28bc882871ba40a153e18dd64f82983c6b10bfa133c5ff85530b854afe3588de4a51719b411b522d89de17b45ab51db88ee11bc0e04feda03a20d43298feca34b16dc21083b2a30700742ab8425073d3dc60a793589ab30944a114cc99282500259dc19518be330c6178b3b15a20d8c4e44cbf903e008263cc6fb18f11d3e3a787ae8bf71ebc2fd925e994f10943b74c959a0e30ec4ce8c45257e2f2263ccf7108f23aea632c41b0f8131262db832c988f315472b8c94984731e462492cb18812f961e18c32961b327472b8c588e9f2c3463285e90e9d2c3663285e916192ede5688cc917e62ecc83e8c5e96cf0a04144863927e92a3e5db8b67184641f45474bdd86aa469255ccb9717ba329c6ac8ab895872b0c5f28ba4984b309462a4c19988e0eec60c4be598aa2f9465f4a778a32468c1d08a7695472a8c56250dd80662f9a82fc5b7178d3d4e6f48cbc97b726fc64b8be71cd62e9a4a6cbb1129a4a2c5ed4f4ba8622ec275ac6bb05d2476a73fce7f0a013ac611982c904093abe0ec81e126ad39fe08984f69aff0f245aa4a5388d211ac27f44039d62100c1fc83ff1d5d0f9e75a8d7f23050f8e52983e307ce0fdc8224a53a07a3a8c1f690388c13182473f83e714a6002c7a9815b1e953d567f891d900413d4e7a983e71ea9335637485b119a902767ae83c90efe03cc04e905f080d3ade1df90dc9d633ac41fa83fd1d6d3d762b285670791026e329883501364072753d22d23153a963298f5c87c73a941f18ea68c1b4c1c1d1860c8c3f187c2f3542388de508aa18ccc1138e2fc465086b11cd5424e8498346a85f08ac6dd542d88362f1aa15c3c921ea1f02a14c46d0bc91c4e83b8c2f18be1c4c65b54278c6a19bca12c467065108362128568801f003c106542388ee0cb2a10c1990815507608d82f09d6341842008eb09567290c5598a229a17342c17d82f71f11342e6859010a83311dc1d9540998ba0eec6164ab5956a320c2838c5c97b7271c62e8bf117b63282a03c7e700410096013802500154ffe1028234a60f011c02482f098a311a423383b297c317cc2fe8c5117422afc83e8be098e713241e293068f5f1ebc63953fb8d4e0eca54ccbc3047a2a629e7c23d15414f0e23f8c2e991b032487e4c7398e615d46464fc78db214840848fc6a267039c899539f9b3a1fdc77d4c7798ee45145f04b4d810250624b5c96b169a2dc409b91fca72f0ed48685371870e487a181c6450605469626986e520113dae31d8f6a8ff71fec8d253698ac614da9a6c51d09464fb27b5c5210abe3d9e2488f670c9d2fde5ec8379005523661a888d897eb06847b5482383421584072881702fe00dc411495781da47e44ab89008a1b2fdc2868bf48a131424581850d160d4c762ae80ed2126101a987d22d0699290600f82ab15aa18f45205133834215840c280771a9a4ff42939133009d4c1e4ab82eca49b12949cb91bca46b1bac2aa85da97f3368c86942b385662972461cbf90906311a441c88321ea07c205fc8c301e602fc3994c7996e62ddc63c8b7094b70d641ad8a5a92d30d741a889688a9f422c124854e92af1aa44ab4db1858e36c254dc6ed15353e1e293931c9adb159c7c34d538dd635b21a2c6c7068901c604a80709a7312446a94b2f8ab634e204ec565165d00a6014809ca27b18f489e487f803a21fa73ec0611cf9423e357908ea3f3129c8fc4ebf8daa3afa8c9c6d926d1367e35d924c8e8f0eec3a347638c721d8a543d235260d25fe4bf8d9e8f631b443d8497f8a2a4c3a4a6c94d06c60d544bf494d950e0d5c4a6470181e61c02631c3bb269a464c63148998c7a2262418c3b30d36178a3a8c8312785131e3558751098e0f2a5bdc07900952a7e54f8b7aa6c31bac2558fe0a63716b493f4c5b81da424c96d4c4b88b2205a070c0e118960bc24abc2c901c2255a5e3cda3178d272e1ac89ca92c70d644b14b1583f22c525e3d35700360caa54fcc5b153e461c5e352f3924e) (q (ReplayFast.packedGroup 6 0x13be1e4894306f217ec5779047207d0f8e2d8815381c214ac29385031286054c0e282478c024c1c82386851c022a5a0a9c0e10a56149c29085030d621ba44a191c705e2434c06480d90d521a7473f85fb208e3252070c94306f20384123815307c613bc37391110c7643b428186970d3a1b3c3ba82ed21a6156406481c5224e16f45ab88c3105a134c3e686e518de500472b8dd88b7b250c358922d105a209c38b90950e0513be070824702a613bc5618b57238e0f8c2de82190cb6250c1bc8b2103b2449c3fd88c31572134c24286e518de144482b910f0ade25d2277d1c7048e0f8c2de8219164207643fd8d7b09dd16f6070824702a616f45618b5707c643a432d85230a06250c1bc894d03b2078489387fb103d2536070824702a616f45618b5707c643a432d85230a06250c1bc86bb05e2434c06c80e90d521a8c34e82c9197e1e7c40fcab9090a207c461c6b31bea2a64629481fa4be443a2dec24707c643a429185bd03b207843fd84ef928617b427794348b7b091c87482f121a60fde08f8eb087c7091c3738247118616f4888869d05da047c34c869b0a46140c40f81e103b203841e4815307c631449ab43e396ae0f244a1837907c625b47138e3307ee33ea461c2470b7a444434e82ed023e140c40f80e112864444367922d0d62209c84a882d0e2e1a7417680c90d321a6c0f081d9038a0f241bc870326ae0f8c234841f07650f8e1f1846f08ee452c9cd47038bda50dc76e8c228b7b091c291850302a6207c89381c501c2250c1bc8493129a1c0c32d85bd15862ae44618827212a48dc63b45bd928616f2461c6b3118638ca4b6c82d09a61f343728c6f18c62a3a4a6cb570b7b4c1c358868509a61b942fe85bd1c022a7a40fd2e7048d1d3e10282328e0743a4123415382a61abe7de820d8dd20bc486980e90d521a7435386ae82a7054c373824682a7091c0a98eaf25cd054e1238523103e03841e486bb003e007400c85b7041a021c3a790e91ab2054c21284b10765054e249837902a625341f1811f024204648348df728621c0c4b6494d928650d23a7c379103e006412386bb01c208342db801d0a46140c374894305e2434c06486a90d3a39fc2c1874f21d225343598b331c75253641688270f9a42549e59237188d1d3e2c18379079243a43a78ff90b0617043a79040841b16dc00f941b041a10d240fc24721d248b2278c00d0f122f545d644eb98ba30b49be8c82895b2f9c5d38cc1058230da0dec5b7003a1ba4212902f095a1b6c0de44ad803a16c4212902f073e1bec6e84247848e07840ec81c501c2250c4d58aef09d612b427887fb903e4d5a278d08f129a20b45ed8717226e313c5be8c45179228544ce44ad848e0764275825713562bbc070908f038a250c1bc83c9105a1c5c3fd84f126524f142569047170d13c681f84f120451fee4a180e1048e07144d58aef09d6423c41687170ff607840ec852d095a16cc9ab44ad9286038412381c513562bbc275908f105a1c5c3fd81e103b212b49ab47fba11e1fec7a98cc08ff7411c304c5ed1b723312256c4ad1356250c0708247211e20b438b8d1f079213ac57781e103b207141bc86bb0daa4d541ee9069076607bc8b28eb503460adc3fd8b0d0c120fc44df8db9138d13ae12381e103b23ca412384eb03c20764a0d8421178d26ae275800d1fda269e30085f51c1113ae12380e1211e07840ec8379134e2bbc2758bb704ae26ac60c82ed01b23fd260cd08f05963fd24d5c3c9092641dc81e902109e3502482383f1153113ae4d38aef048e03841bc8fbd0792124c275871320a240f482393c489d7038412381d903c2269c7de8f2909260f2429686e915de0de435d84eb048e2bbc0f0837905d213c45e3906926aa26aa4d3c24701c20de40068eeb1f7a269c24983c91b3640fc8288601184a121460c4fbd83c20764a1689b11e5316dc9ab49b184a21f024d3c0e10a5a003477583c90926269c2d89158934f003437483790d76269c275c2ed09d6047c1f149a7848e347c070800d0dd2423c0f0894306f21aa434e82cb05d239fc06186010e3a20e427881211bee269c4d892cb12d913c61f184f109db068c091424789da434c16486a70d3a0adc35186a905e203a406c80c901c2250c1bc8f29211e3ef4577824704ae2c348298cbf129a30dc9e384d312fe2ff428886e5230e2f7a829c3c9010e0fc47f98f23207e445c80f43f187760efc613424795de423c07480d906f2506c3578e7f08de43d45ed9047207240fc1f89329048e3a8a823c3bd077e30027dec379001a506c23790f51dd6366c82383e5207d3ca627690d305921a9c34e86a30d520bc407480d9019203847de8aef06f2423c8298bb704ae3ca47faccbf21253ca6249808720ee3fd48288f292042445e130897ea0a7423c57783790d5e39fc1e4849317b61c4c7fa85c120793ef64a1800d1cfe366c2fd4f6fa0fa33027b2cbcf24922ab273fc6bb037a10945e341bd837a0e7a276c50321a60b24353869d056e1a8c35482f101d2036406480e112863d94847911715de13b465f86af129a2c349e38c3797ce37945624b0da8462a82276c0e105e2434c354869d0d4e0b242968f65222e2bbc847811f056e03244a183790792134c3728b0d186e04bc2768e7f08d60f8a276c4ed1edd30de19c8bdf1d722602586d0d30592) (ReplayFast.packedGroup 6 0xa4c04e83dc852700bc239829306f224043538ce905921aa4072802b0d760f747ae866907ee08d432b8204852700bc1498493013a030a149c02f01ca33a4480837908e600ac35d83e71eba1bf4320829307ef00dc95542938cb20a4a1f3c6a70d520f761d98c3c87b316dca0d43ab8b6620c2149c2b123510a1e07288c683bb0464238850083534c4c9e2402f83ba06a40178db125aa00741638f710ab212c41a78479235a437a0eec1a9005e4b548e3942d21bd06f62838c56835300bc0d481bd03ba1b9c16386ed0d7636c43f383a9003a0a1c1ed86da850f1fe47b841dd835206f401782c70dda1aec6d887e70d7a0eac1d483d31a76085c0e290ef25aa1484295811f03ba174c38d8235050e20d486f4287853e140c00e93591ee24e9c1a7856b27c219046248239050e1ce42fe8948850f423c14390a115450a1e3008607184a31548718c7a83bb148429586da83a70d744a841bd835206f40178db1003a0b1c7b884b11b2106f60d481bd005e34ec6d8801f21de4b5435d811f1afe166421a8253186906f601790ef079206a469d91c71b62007400f92d5058e1aec0de80c326b23dc4233846b274e397a0dec6ed023e2d542cc918f0b26190475d8f70835300bc6d890ef25aa1aec0d481bd22221a6c34c83c921be10d42b49427084a50620dec02f035236c416386ed0d7606f40e987e707b21b6a0e9c02f21de0f2469d81d3023e030c0178d3b0222047c0d481bd1b62007410b92d5058e471c35d8a531ee21b6c6c990de83a700bc6d890ef07924b5486f83e70b6e0f24296842124ad06f610b8db121de4b548f7852d037a0f6c2f290690346475a0dec65321bd06a601792d5238e36c400e801f1a7643bc16381a9075a11bc23a90df1ee204fc37d8eba8353124c6bf811f09260f24061cb1d1dce41841f5905c805f030c0ee802f1642030c0ee8fe725c200bc87483f68103191c62f402f818606f497086a320de030c0ee802f055618f4914402f818607749938379079203841ee800d048e456497082c90d3a1a8c35481dd238e1aec16c85c5010200bc7f94081850e2d9a017c25b040e020412c8f23203e00bc0d481d30ed213548ae872505262b1c80693e31d450f7606191c7178e456431c86590842206a143c80f046d08661d48ef4837b030c97082c9037a08643568259238e50b441a8ef88433030c97086a3037a42dc8e3863f178e0b243fd81dd264e0de40708219001a0f741438457241d0a1e16486a70d5207741438ec522b10f7629693290b0632cc82a42878c7e196c12c828708960f6c1d94219a38e06f45e391ad0cb245620dec0c303ba4c9c97082c91fce0de48e381bd001a2d3457783c909260864123d04707e2315a10cd03d0e2641dc08e87b71fb506f68e380c3178e077499392e10d4e18e43518cfd0ad2109419486a907925062070ceeb15dd030e0708ccb018603841bc91c70d7606f46498bc7082600aa0ded1c701c2316c0de83c9010e423c1bc83dd001a0864577824687bb038406186bb086a06f41ee8c5b0aaa423c4d38bda87bb038462d83c9037a471c0438379245a091e30085ed208e3c8c6158acb00de270a0dec0e118b6423c0618fed04320f240de4219801a2bbc25641bd801a2bbc8e3808701c2316c4a18379040e411c7918bc7003e0e5412b901f037a071441687171b722b3c616806f138d08364168b4509d506f6006805f15de0de416c90d31fe60adc2df802f04c206a458688871502074c3648769214a127423d40c381c2030c3578c5b041a332c0068943211e06f2106c0e10432030c0a9800d01c2316c8478aef095a316c847894309a61b9441687cd0e2e0034577855f041a07141238f4b18ba0f749348c8287bb148427c4247a26e17f454f420da11e434c15b802d006637945514153a38e50b42d8820d03b226c2061c0e11996054c0618b5701c2316c4a1908f104e42541238be71986257465e424786362e8491b8ba482a703840a982198a5608620a9c0c316ae038462d908f02a600342564153a38e030c0708c5b048e07640a9908f12861b845f38ba7137e389464b42478b62038462d908f238e030c4a182f121a60324354869d048e0f745e18995187e38945ba43dda11e250c5ab882d0f9a13bc283851518fa0f745d344ef8bf6395c64b41bd8f122bbc41390951b9213c20a9cbc7205e007465340c382a61b9c8ac8153238e021c0708c5b1286030c10c86b1001a20b438b8aef06f20f248238f23037a07141f1cdb9005906f671586bb21a63fcc354869d0f3e407c1308aa282a7038462d85030a4214ac0de8153238e417a0dec6b11286003427584d30dca17f40198aa3230e2eca061c0e107c64c7410c85b1238e1aec1e484ef03b2030c12382ed01b24d840de8bc6848f1ba4354869d059639fa061c1c5238e021c070894306f2091c98386870b7a207c17686a90186183434e87028c1b14541df8f231ec23ed42fe860c903f071498386850d6220b43e680c91506207a277c3e30432038498e86b10b621ba44a191c705e2434c06480d90d520adc34e8e7f105a1f3427785bd0e0614541df84c1093225041ee8b948e0716f435884d30dca1c0c4b5481f8c022a5a381c4d30dca1b248dc83dd159a0c6c3bb8c45026e26721eec6c9237215ac4cd83dd178d16f635884d30dca2bbc28a831b12d5))) (q (ReplayFast.packedGroup 6 0x4c2441487c7016a07646d5832b20ce1f9c1d541e1810e00bc16280b783f60dec571409d8a4a4432043c60d0752021c35d9159154a00bc1d48ccd22b2021c31d87c703c2076441482c708c63a9c86b8559205e02dc19584190139118e1d49159010e36c432a91ac8763093498743a9876200bc2cc870322b200bc6668943090e021c27280c9093a07640f0908f07524ca441688270f9a1f6c3fd846309e213ba1d4c63b075113c666484ea89df26744d18cd9136d13ae61d8c4525f6313a231cbc9179e33645ef43d992821302043c087076344540174087890e1aec04386ed058e085c69d92e1038a07640f080c909de40bc01783b10db2137427585bb0fce0f649d585030a46091c0e9908f1a0e118a275c02f09e20ec601780871a76032410b82c725c2121c27590d7025e0f642de911303a6423c1d8871d09a2209c41c862f0aa2361436d86ae8b7b021c10b82c725c213ac69d84ef0d5a123c2de46ad805e15a622f915889d7021c277821703c2076469d85690c6a03642754569805e021c10b81e109de34ec16386bb0ad21b4c6d445698d5a0f6427780871a76032410b81e103b2071416392e1090e074c6d880d90e3608e42b4471b884a16dc63c83828d5b0f64043821703c2076427782c71a761aec2aa8db101b210946c98ebb079211d41d944ef89de1836889802e8ad3423c30684d1167645fc31785e90d5d13be043821703b20b1c9708d3b1d4e13bc37d83d90ad2456424791dc8c1b423c3568c27137e1e9c56244ef810e0b1c69d821703b24b8475386bb086a4562231c6ad18ad0f668778087805e444c0178599090e0f640178ccd1d92021c3818247211e139406c84ef093a07140ec912708c61834817876e8c1b423c12389432652083430644ef89ca03640178ccd07b23b2424e81d922b236f42774463928611bc2f28c27137e2b1463e8cbd01ba01bc1ea8f1287b300bc889848707b212740178ccd038a250c38d8463077a17b46154733a28a320a38dc4630d621792231d26b08c50f660179113005e333424e915903b20f643a247138d621d9a381c0ed09c91b862ba874c8db7320462c8c2b154e32c2357cc7d18ae336465546ad89a2133c31785530b861a142d584c118b1183661389bf158a03743d345fb8812016206ec0dd198117d62f68cb08bcb432430445d386ba0d444c0403f8ec600fc76845c58dae07ec83c409d813a0d3a2ded0d7016e4e9c2be8a848753157c03f83a88b330dec6934595861a044411945938c6a13ae32a84ea89f3195420544f19a4e13c400e8db106f513c676486e9058a1aec75e81f703321372277c021084a1e5a275c19922de0082272c829005d12b6158822e893b1f1c017448781ea00ba1ccc399090d0a5e14b8ba288c733046138cbd2436325a1d8c9c707623ae465a41d386b6074a22bc55d1102430c3b0444b828e0662210c5b51629104e86a8b4e87cf16c46d990a30bbd0ec61ae89c6875b46c420343a9892242e493a8e4e874b11dc90a4287891a393a12bd275217d08661238e050bea2fea06ecbe7047a2b1204ec46b1c9d00be017809d22da03720eed02f0739037606e82c7120200ba0a9cf7705f63f4206ec02f187a054c04e802f0d7603740ee84b127c2086412b8fe705da190434e841921d629ac1d885951895095e072802e8433104c23a8a6a83bb037404e802f01ca14ac83840dd81ba45620a9c09d005e30f400c8ce901ca06843578083102d03760179373005e24041bc809d21d2037401785610d520b2c67480e51836068461e881702fe3624091812720d200dc6dd81532136104c1d0800d15de05545358593005a4374551823d203e0fd481040dd805e1aec0ee86ed058e085c69d8c3d03c203748ec41dd805e240436a809d005e1aa40ee87f90af630f41d4899a83bb03942909070813b00bc9b9802f187a077404e821904ae4b8427286ac84af00bc0ee8287013a08640068aef003e0de412b842107420e941d6844b07ce115c81385ed07b612b45f6444b9eba03cc2038c7305da0adc1fb84630896319c35885ed159637946624463a0960fcc7554421803e095c00683790e660a1c57783e708c61084762845798ce12742f684ac88434ca4296903f08ae408a10cc6350b6e108419492e104323be2256cacb198a41f45d6449d98ba193462c4463a086409c22bc3bf07b5112e65e864d1981108600f83d988420f620eec02f03ba0a1c8ac43db98ba4f3c5e441dd813a077401791ad001a43a41d684130742118c3998bb70bfa0f9a1d6cef5120107761ed81dd074200bc39983ad245a33a41bc844b158617cc5f08cb88897124c2fe85ed18522ffc657847f20790eb60ee83ad005e104c00f809d065218e46ac43db87b60776017844b06f20774015849d0d76115a24ec1dd005e0ec448043b38d361a641d944579eba0f240798fe715f10ec635493fa83bb02741d881dc889702742db844b065218e484d8c48889702742db81dd83ba4acc1d1849306f248b4a18903907ea41120eec3a3075e00bc39984931afe030c29689010d3a077204ec4770139104e1d48c3c87cf2f9c5d38ac51ede315a1eec4cf1a0e38042a984b8852716dc84d8c64813b0de4239802b005e02742b3916907ba116448080e50d520b2c1498c3887bb00bc1f38900852711e4535409d88e600bc48086a90d4e) (q (ReplayFast.packedGroup 6 0x3f0428191590c764af2181c1c5005e0ed40db9367256a06cc3e08608852b0714017933b0d62298494989ad076a06dc36b83e90bc902ce073809723f249f407a802f267643cc5bd85e91a2a02cc2c18cb3018e0ee42fa82950d4a1954845429581ce47e487983e111ea140c358910b221e099c0e783eb2001099e58f83891365031e93e85ed07723272059c0e723f22dec68a927d0d721bac2528bc7018e4e7c0599158812f49f407a802f2676039c87986b1052a099c0e28bdb1966133c41385530fb629d418186a9012e31d464789b30a720d941b4812f06922f7a04bc02f060612a43ed80f524fa2f6c99d92e3107243cc65980e70aca0f2c0978539165631ac3a18365070e025c11c8ab88607039c5358c0e852b43cc5f08bee84cf49f407a802f2676039c87981570d620c0c2c1879f1966102c24a84cf104e307c59a891318ea323c0a087db1366073c29c83871eb2099c13680ad00d60a52205c79f0d521a94350849521e6159435c802f0d624cec65984c500ae1de4845805b046e2e0414f86690c6a0ca42058405047242a455c8b2a898b00bc99d879f0cf2422c02d823303f64b8c3f690f301ce13140278b878a061ff62f68c12898b039c262900e8f3f039c8798565005e23d46078f7d267632cc3fe85030d62442c0cd81850f3e020a181c0f5170e0c0c4b54b8781ce358429487fd8bda2e1c6584303825e039c6b0852921e612949cc8a61076a140c01780f50d6230645ff868705ba0aec2e18bcf177a0c0c3fe4c1981ce358429490f3094a4e64017933b0a061594358812f17fe4b8c57e87ed0b562e1c609cc2b28663efa2ddc5bb04652ffe58f8af30ae22502399caad156e4fe454445e9a1e600bc07a86b10e664cec55e8aad0a1615c42f48ab7269226ca2f4c73301ce47e45bd8d150d721bac2528bc7018e02cc9cf8ad10bd22b2a05bc6a9016d2dee073805b078e2dea33cc1f706f619e2399c5291efa4e2435286a90cab07dc33c837b0ef201b2082c73317e102ce0738a61078e47e468a80c7066607dc1dc80b30d32195412a81c2818f041406345bb82320c1a059c0e714c20f1c25286eb23f21ae405986ab0b7607dc5fdc37b06112fbe99d8ab7157a2ab44d9882706ca0da43ed8a89243a23ae16688ea97c3039c8798d610a0614a499d8abd155a494454a4bdb81ce29ac5304af983f64c22286cbef0a1926b64d68af88383105c0e04bd79d7a08fe017823e97a3042429081a125d128561678a14979b190c40d4bc7958601b25e1c63b0ac6149c7b34bb7856208c25d6c2cd273d1c0e41a846f0e050ee636b81fb1f824ad416885b507712e8e2ae81a101ce3d7c7c34b878aca039c0fd823307ee0eb207ec0fd28412e0615882368cdb19b423045bd8dd616f20f4c1e903fa464a5add3a10aba464c0fe8c1496ab157c36b852726d647a40fe9388969b092499b4a5d83be012a083c2ab14ba075c4cb8b4d020e123400e8882969b0dec68186a38d461a548564b458dd21fc2025c05b00952cee3748f9710692cce21a89e8861b204c186451383f62c5435c86d705a2016c59982cd0a264e7a599c0e71f9e2c8608c8b1d86f60c1a58ac6a3224647aa57fc63915fd2c3631f8aff8cb208a2463c24d151e071a03dc527129a158c0fd86d705a21ae49b58ad500f60dec37682cd118e4dbc355407b83f647ac33c82cf1949012e03d80eb078e012a20dc3c5235a106ca0c444b81360302059cac30d7218dc2b3841d094a02cc225933495f306cc0f54ac38c6e159c3748bcd15852b8e2ad85811d752b3e34b8bd0959b038c6b94ac3883a0a3a551caa324b52ae635881cf2141151637485449547093c9964a9f892a1e1a54ccd530d22195632a8e84951f10742a58aff0d4a0542542c38f203929de69d838f058e4c3a535c77f26cd257e1ae835912bd266e4cd8a538d4e258250ac1f7191526c630086dd236e00bc3e38ffc827f148435486a7027e4eaa4d5c3c30981269e53b93ac93371d8c67a8015029e4e9c4b0857d08464e324cac1cb04d5263611c8b9292f30c7c18d8ad892eb073c0378efe8843075c21041dd8ab607724b6c4a5230525ae2ab924c918f16d44634955805e48fa4a6c4a719dd250e359897881671ba4059494186a226323b5c35d1d711496292876a918f0b4c58a442f839e10ba461c6eb1ce905465ad8150903b20748fa48878d8e503a418d2ed1671207e11c8c128ff72bfc3dbc47325d50496073852702491eae37584a51df51e9e87a8eca8f3f038c9b147978c864bfa3bcc1f727d51dbe084852102511ce625285570e7243823b4c46b08f219ca1fbc11f07ed1d9e0848129275600f477747618aba44b402e852701d60d2a39cd25d26690be617c8ac68e37124454247038c6a3a9236dc3c3080a30ca357cc0100de2a82356c09b09e50a9e1b88137170104fe237813e843b0a9c10e460d805e4f5a2ded02f1b3d149601786bb0ef113c689382f089df1474690403f807e3502114c5b10451139624b9342871f00bc1c7449d81b203a40104487a122462a231cbdf179214145e743cb97ae4cfa1d5ca190bfe30ba1d4c12f269502fe01780be86af0f2c3d582ee865724e41ab8a08810f021c60f41e1955a01bc60541d9995606744df40b592aa292451a8505144d021e2828c0a805f1aec04381e10dda0b1c01786d703f6) (ReplayFast.packedGroup 6 0x456203dc247265209f4830404b8096149c03d8c9101664e248ce801703ee2f0c15581d7022e08bc08d92da8167012c03d80b30c7a0aac085c48f180a19ca059c04b00f6149c35c89a7016607dc0fd818d0d361a84354908b2232016c085418d809601ec05985270aba4b6c22b810b0456046c3c093f28217123c86740b38a4e00bc05980b70216220453582328217149c2ae91e3021e12f205bc5270aba046c25e40b3805e149c2ae92db0696129c535935f079901ee02580b3016e117c03d9158816f012c05985690aba149c9b581fb021603ac0e380b708ae4232085c55d0a4e07ec1d640b3809615a405980eb03f61b5c35c82b11c52044484c8307232214945db40c78d7212943d5902b052d02ce22f80b316aa4562059c45f22b2025e96d84a70a4e15741a581fb005e0f34535805b0959012e06381b72226012c10880b30452362c2b180db01d6025c35c802f01ea06349f88cb305b61ac4085418d855618fc0178295031a301c1e2846b20050a5665f81d703ee08bc0888b1c850f03aca0f8d1503ee1652140d0951f9108a67ef8229094e106a059c2110096031c04b80f5036e0a046c5802f01ea444c16d86b105560a1c92c8c0701650a1e01782db0ea20c0a140c02f22260b6c11480db01d6362c00f8281059a164c1d8428192da0c0a0dbc211036d09f683b93c3196d099e6f187268453036c075941f15aa34546c142118452012a0e3c6d70d721bb41668421272906365208020821706340858827212a262a085cb392456271c6418ca102162fc20c6c9c3196232045f68c9d02170674285849f026e375a025c0c70422031c08591f9009645642948f4d0f0e4e241e3811783ae07dc2a786788097158c35c86d703f60b4456a93f1009602dc3fb8b151df5042e0db80c7012e00bc07a86b10dae07ec0e3929105a20b6c08584cf0aa6099c13e8281031a03d416d86b90d620cc437a939f258a045a140c1fb03be4d7a13ed291012e07ec06386b9076a1dfc1f181c50466016c40783cd2116484c81583a11b3a50bc12c828084cf1b5c0fd8aff018d063625380b715aa153a08bccb3068e140c3a686c713464a0c63a410b81ea4a4404b802f05b61b5c0fd82d1018e1ae435886eb094a358453083b5021625ac267855307c607142dd823306820a52085c5570dae1ae431c85b122761ce2063c0c7012e00bc07a810b1b160634889827d0b06099c06483b9022e033431d8563050d045e2c286b1104e4254416878f19660e7c08b82e727d21a0c633874c84cf03d40c69113018e025c0858d8b04fa32cc2c1863b0ac600bc2c286b10772209c26890950c8a1f7420580cd04ce0b747a6845b0a062fa216ec6ed0d62444c26785530c76158c35c83b5078e182484581c503ee08cc11891a10cd9099e65986b1104e42543ee84d10c8a133c2a991970f0e0ed428186090b1a16fc16e82671655102e2c286b109a219144139095099e154c6598105073e36e41da8ab11e990b7635881cf157a2ab455b8acb05ba1cfa1dcc18d0a8a031a1cfc5850d62209c3999095039e045a13ec18d2806031a0c6c18d018d06de93e9158831b49f48ac810b805e3f04114839f232e06dc95a40c7a4fa025c07a802f018e042c114818d1b160ee20c6cd8b0b0a1ac426886450bea06345c3882e831b155c37580db01d61ae4264877f0f4e0f3414b856b074e164c1668253098e1af498182fe8217031c07a8097005e16140c6827d07722854251851d09de042c3b343b98b0a0c0e35880b38bda02cc658427d8d62380c6b0850309a219143fe85f4831b00bc35c86d703f60b447e0907904fa0e7c53583030dea43c412992b50f3206321cfc6d703f60b44119805b24c109f636b81fb05a21ae401786eb0aae4a4c119823100b619a48ba40c7818e4564114c0db25dd031e04b80f5005e031c5359159005e16143588a61104e42542778cb30dae07ec13e82cd13064c2c1b280bd06061bec86b82290c861c32181cfc1066109f60fd92b506f60632063d15901ea025c35c802f0dae07ec16880c70dea155c0e3827d059a3f04119829580b64e7a0e3c51d1751031e36b81fb05a200bc35c8d13018e09f437686fd0c82071c2d886210bbd09f62c286b1104e1f6c84a8cb30b06124c3998117039e401c83b89c9196e32145f992fb1945045e59a8b1f228a2bca063c6d70d721bac25292f70c8216c435582cd073e11bc30f4097812e031c07385650d7201f40c1863f0dfa2b3c351912323c9031e04b80c703ae077c8458f7d022e4564108c63d0556448208bc0e70aca077c0eb8ddd079a505c1d3908b27061ae436b81fb2056179c58a827f187211e43d340c79322025c07a80c7022e456431e82ab0506159435c8f3117b2039c7e7916b164208ba08bd0f31966160c07385650d7200bc36b81fb0a260b44108822f053e1bf4139827d1872060c0c282cd05fe04bc0cd836524e22c7c5328b2a818f025c07385651ac2298425293830efe4e64063837b0b76456431e82ab132e0a0c3d390f522d611e468d40c7894a4e640738d610dd6159435c81fb0a2608bc1bd86fd060e045c13e8184816732746158c8108fe413204bc0f5012e02cc1dc927d005e4cec07390f3052a32cc18180c6877349f41dc85f486070714073927d0d62133c97188270aa61fb43ed8a752152101418190cb009e)))) (q (q (ReplayFast.packedGroup 6 0x7a407a80c105b61ac435c855d0a4e2d6c5aa913b1ad20a2c40e829713d21bfc4a343e3893e42a219ec28301ea00b48898421039a25f416d86b1067a2c6c06784d3105a1b8c3e683bf251d0cf607a802d222607a40f282db0a4e0cf440e8085051601bc4f48f050b5a0fe4389433d8a4e39ea141d113005a13ca0f4d113005a03d45a39113005a03d435881e913b20a0c1f186d9021243cc2798605144e0d6419e84a7099227a440e87cf078620b417282950f9a140c4d584951bd50cf6889802d01ea0d6408482cd1a4a0d9492a86b100ae4b8c31a882d10721c5c3e6833d14aa416c6f98dc90b7242121f1c02d222607a44ec8d69050612d41ac834b8d62209a145c0c10dae0a2a141c02d222627640f480f50d620d6414190f30c0a289c5089239105a154c3e6897a85071814889802d1ad200b488989d90ae21b1c07a83590d6212b20f4d113005a03d435889d905b625f40f482cd050604242798d2506ca18141a5819d093618f44f484d3105a49c495187170f9a0a7c11c82491c7a190c730897b182a289a1a5c02d2226276435880f5105a1f3438b81cd01820cf44f48db9226e0ed41de8a27269a207219eccd507c50a0e88980f505b600b488989d91ad21ac41a541e98c0a00b488984f909e603d427f897d13b20b6c35884d30d1e1b8c372833d0c7a28440ce82bb06d22e4c1548239053e0a1414180c1002e07a219ec31d067913fe016911309e603d416d80c1203a08e430286b11b32284227cc0f5005a444c16d89d91ad24b8c41c8605090d0cf649f89d714220cf452b44c9891a4f740f844a7859a3b34253905a898f4b8c41c449b859a4954766849a898b21043a144b5859a444c01680f5212a1f6c3a18365069245dc097921d128d12b69538a10894f16e44b0449ba0b6204c00b801b118e1d8a243d1451421108618e89d6882f033c38843e392f6289a1eed1d109350f6e36b870287b31adc856430d861a044c87543b9922e0e245a8430d858a0c321aac50506a90e061ac834a86ab0d041c08d4a86071ac41ee41998d620662168c643195106661df83dc828b0b3431e8cf5049a13e42db814503322b5403b8ed0847704dc59541c7826e28c20ddd161084d04e62b280f10586303a081c637082e122c727406b8d8e1b8201dc787079a0d1a016c02d0076117c01780f5267608ec07a802f0076117c0e3802d807600b411d8102809718f409d402d805a01ac166803b08be012c01780f5020604e40848a150a423f1c974857f091e068427f93c1217a167c23784770376121a09cc4ad077e1ac42f68c8117720c0a081c139005b00ec081802d047718f4155813a805b01ac16681030842260c1b286d703f60b4401d92df08be012c01780f50d6208ec1ed8b0d09160d5441687cd005a49a458f402d8d6220b43e6863f0abe00b476180cf07b20ed41dc845b080a185a1ecc4c107b212543e843db81ea012c01d845f13060d9411d802f07b600ec22f80f50096091c1e482cd0dae07ec168898306ca08ec210930b0d62133c41685530f9a129c1f181c505ca08cc1ec805b02221fdc6a49058894f16c42a5846f21190d560d08acd110508ee3588c5f18761b1c71a86430c8e4c0462e410380764b7c22f804b005e03d41aa85c5085e091c11d810307b72c7c580850726f9040e35884cf105a0a542a9878f0f9a2ad46dc82e5020508ee3588b111542317426781cf0969040e260928f092e2aba035c06b02060aac31e803b0277123c33b4103820604e62b4803a820701ac081863d0556195c338410380764b7c22f804b005e03d4081803308be17f45a484c71909040e22f8a9680d7129c01d845f009600bc07a83db263203d4025803b094e0f6c262845f005e0bcc26484d7021228542908fc71d82144c1e48247052a1ac441391c30bda0ffc1e88bed15962ee464e8c2b21a2185415d8b931ef204ec09c806b0476040a289cbd11ed513262f68c8117da131e36385070576250a262c45f09590f6e22f802f25be10bc12383db16222c7c20dc50726550f6e7f683db0d62106c5e782bb06d23d9220dc4970a0e2a345488c2d08362ef2217c6571369106e1b4841a87b72a845e483db18ba0da415d85ad24fe1e54321842f136a3002253c03b08be45641aac0f5009600ec96f85fd06a9106e15d92be86ab117c54b802f0d620ee46428a9d0607141c1ee42dd85ba29bc1aa8af285bb0d7c1a98a888463125c5924229a226456203dc493079214b403d403b81ea00bc11882dd22264cec155803b0bda08a2118c5ed04620efc07a841b222630c40178cb106062d0a118c0f500960b74889841b0212129c25681df855607ec8c981df0461129e88984a7095b17b462c44a7a22607ec2e2930b15f24bc45f18c5d1792398c1ed82b70c864c6a20dc4a7077e106a254c2cd14e1129e025841b222600bc07a93290d620a542688b3525362c7a20dc04b222603d46278c3b26521ac41a0440b892e256438842dda2260b7402580f50bfa0ee61df8c5e875b1f243e590950fda0e7e2b889a10e850d2e285834085bb444c16e43418d8e15c49b68fe485bb00bc07a82dd038f17f40e342dd8bfa0b72181c51105290b7607a8cb70096317c288802f16920a563588d0705ca0f72114c359168508461ac8b10838f0d645a441b78a22125c69b418d966a363c58840b3a21a) (q (ReplayFast.packedGroup 6 0x4fe0168b3d06b2309c0b0819d022e16440e1411799ba15ac2c740b3816e00b400b81170026042436086a315f202ca08bc02d016e005c50a893b02c21b0465581a9090a04fa05cd0f91cad02de876801781ea02e4889802d167a0d64009823118fa005c0e181bd092e02dc9ae8c26816f0aac6e340178556444c0168233002e07dc0eb8117045e02dc96d42338d7215742938c9117b24e244df926b17ce0a5c8be8c968463444c0168b3d18fa0584889802d070232aa06bc5710a16248a063c35106b22bca05cc0b908be08c406b802d018e070c24b81bd01ea309c59e835926b908c605c801301ae117c2939133005a031c8ac80f50d8e00b40b0823105b626cc64b8ddb2371070e6068c5681af070c00980b90342353406b863f0abe01f45b28acd08be456436b81fb0fee178a0e1c02d0172117c06381c3037a03d459e89bf05b6105c62b41bd8a1e06f20e1c0130172149c9c481d703ee0b3c4a68a5d0466045c96d828702221a6418381c304920dea05cc02d222602e406386c122b2121428588870c0e08c209fd201137d031e9448c7c8173307465540b38be632f2039c571090a022a009c0f5002601cc016845f1251025e1c49146802701cc016896300263d440b08f51005a3f1c64b8a15012e315c24c852102124b7c65e84d7013a144c613824709a24d743e2862f198213043748635017203242cb813f0ede016c26e409da5be148405940978aba3052009c02d12c601cc04b80c70276027459e802d18fa315c24b850700260a0c65e842f048e3802141c1a118ae141c24b88271c021f4c123915321ed004e0168c7d158a330c016891d123e0bcc0094231805a0a0a063c073200a025e016809722262cf463e89bf018e315c2838230818f00b48898b3d137e31f4562816100e6258c2ae85271786309c363806f09a61a2c063816b01920b946b08377192e0e1c4d940c783360e2457d85a0812f00b44b182f3012e04ec04e8b3d123e24745628c7d1986004c62b409d88be01ca04bc02d12c601cc2ae809d02c22b1463e89bf1986149c170936b16aa309c04b806f090203ac97e90d1018e1cbc1fc83e5068a325a170c073013a456214ac82b0e110a0e1b2898324d5095e1918dee80e703d4889802d1956444c0168073167906de246846080e70c74889802d167a444c016807314a10546285925080e701cc889802d04ae444c0168ac506be06dc66186b50506315c14a8c7d186232f40a88cc101ba37a4166911e82a300b46188d2d09560b841668d0306ca0544613859123724e1c4df42e18c6a00b46188d2d24d6476c57d8d32852b00b4562835f0d6a0a5206ec0dd198216bc3268e38852b4a6c2684283a22600b4562835f0d6a362c016834118f901ce889802d167a444c0168a510d6a444c0168c9704ae444c99d802d0e3a0d043f68c7d00e630c469642578a1606a46c58c7c836f182c07a81b7222600b465541b781ea06dc889802d14a107a64df90f318ad06de07a9113005a12140b08ac50be637f465e86430c8e1b5c0fd9323198106be2888571253606dc41f872f0e861fbc4d040cb962e0c74516408b8b16248495c40739cf20e246b240138a0e125c59286c7054a4d7470084d1099e134c205871107820edc31881410de2032c172873704da06bc009847b0e921cb403987550f16022c1c98dfd22821c141f284e883cf4a6c41f413b8d661ad458440bba1ea1182016c1e9017600b43e38ebf12a900b60f4911501760b1488980f508c600b4414924501b203a407687c7003e16f4141863d1676079c12b930f04de04ea12bc1c50ba60836358820c83cf157c12b92071b8d00b623186d7017607a41629113005a0a540f38ed309e620a411f874526120c240d9810f0226123c1bd88050b4d08361238713041a16b455a425789221c6c31d87b8820b06d452b9305144d02ee0f486bb020a20a43e381e303b6095c05d92451a4e2554815837a84af07a408287c703b6078c41480c90506444c16286bb005a03d417086d7222a491406c80ed167616cc2de82e30b0632cc112822104ae1bb498787e704de42348348ea084af09a435885d3104e20b43ed87cd04ae4ca425f42e183d220a40649113005a03d407682e30bde180c65883b918b10a2e2db82e0836b0d7449f410583d22f5c0f491150506444c35d802d01ea118c36b8295038a3b4c0f3849b020a1bb469d9105047e1d1406480e92182478c8ba81b505c604442a086691591041688980f503a600b43588105067a4b8c269828b10721a3c90f8221090e292224dd03503d1121e2438a3488c700b4210d1130181041636b911301ea074c01692e310721c0c082433d92a22af45568aa1124a2a22171ca49144e0ee451a42e1a39e0ec2082c10514890a563e381e885172f7c2318341179d095e4ce84eb179107a688980f503d200b45a341e9867a00b488981e901ea13cc6488b1b0842095c40e82470936140c14a828b05c20b8c38c89e8893715840d084bc884303d4016911303d213cc6488b1b0ac2079499d81cd0842207412383c90f9e370c5994421805a444c0f484f3055a371a12bc63d1922068403e8491159a095c69c433d867a03d4016911312fa0b6c0f486b109e6108458d80cf0936207441687cd1356125c24c8d691f8e251a24dce7b0a0614843888d68884300b488984f30c7a) (ReplayFast.packedGroup 6 0x4fc5ca40a595b200bc4fa40a18d8e15c424b85050d663f94388924f09a21d348dc818b014a18c414e8e5909cd027e0f381d0812b0df4975407f825e31fa038c01315c901069fb941080531ac4854402786fa07fc808802701f6083c10581f51fed009e19e800f06fa3d8c0ff9011012a0b647548029004e04a44038fbb00c202b403880412066040439187252286135406a807f05e20bb413a81e32046368c1ca81aa80ff01fc8d980431fee40fc0d381d51ba9010602082ac80e33d8c7dd80ad004e3cac7188e208083096c17892071e5638c46da402980aa0df40ff804101f600a2020c095044a3b92014c00f05da0b240ab8055012a0b641be81ff1dca40447b18027005240cc08087252376450c06880ad1f76336c7958db500e2096c12890228053003c1be80951dca055c0148f2b244a36d2014c2f1008209ec2eb400f81ca0df40ff809504263b94808800f1d52046c08882151a163e2449880d9029a3eec70c84110e76408a007c37d03fe02541098ee52022003c819809f177d003e04a82131dca03241be81ff053e003c0cd810f0fe6342c7c48fbb12d224c40578393219a1ea4394870f158e05aa007c05506fa07fc04a82131dca404416c8fdd001e00a436e87310256201c70c402984260254772837d05b207fc8088fdd001e3cac563872909c200a468583248053201c11080a0801f481c4e88ff704b6003c014409f813e0a3408787f31f1202a47dd421586fa046c5df4213812a0df40ff9211090203ea107d011041e40ca07dd01104263aa2050c37d0e622bbc70c409586fa275410b8d3b008a02549da826e812b34ec10b804506fa0b1c37681ff27b60e34819900b05ee0a6410a8bbf06de046c08792471d3e3e0c8a480a1012a40dc07d8f20842b07fc10a438d86fa477c0978d3b01920b1c0ff84a1041e0e1c5df8391071a38dc08792471a16439449844a186fa07fc1c39010844335ec3d6421584420854805449b8eb230d2243c9e7062627f20ffc6e7226207fc25044819dca18145ab447b80262dcc1898319160e00bc50f425d8ab60972231c34304b10956313825488bb2fac2d2418d8a120632220c6b7231109760a4825c887f0c4c4ee41f786d207da217c55d275110862048616882f1a0473c418f80262a1c0c7802f14a9102e009837c87e3127c5b043dd8d920dc473c43c19cca4e3c8d143b78ade4a7c3cb874c85071b241414381877e4a121b0c0131ff900d635a803486a7142c96743458d8e191c8da433d805e4604a0e430d80264ada184c971019e2df206ec0dd08b9030e32785d5079211dc061430780260b8e4bc9281163d04ee358813a85c3018c3de42cf976618045d242c58a5e160a0e6c46d08f2168a0e4c5f7058a07240e68a6e858b29440e48ac4852f0f748e8896685171acc1aa428780260de2141d18706e23a02134c5b1106a11bc959426780261282043c0871801095e4ef831313e908fe1b48a1084671bb45d6423180ae0952114ccb30c02497a0f5c013150d06ce0d981eb005e46fa09fc13f15322eca0fec687131a4f520fbc6b506a2191c30b8035104e20e48e1870d0a6618520f4c4970a0e4d720efc6b506c2133a0e1c4b717f906f62d68712835300bc3028a02828b073c0e58ae7005e280a0a1c35f157104fe2fe8ba68213073c15d8353047a36e43fa87ff23861a3c9b88336820f068440b40e9887e110206ece8709b502e601781b9169d02ce35886b31441012e23c89ce805b1ad474a4013802600b402586ed0b31012e0168013058a1aec0258c691d7a491411f404b805a1834009402d8026012c36b82c501721bb45fd8013005a012c05992f5222a0b1417680c901da041c0fe823f0212127205cc013009602e406c80e90fee1b5c93680130d76012c36b802d01664bd405c80ed058a44540648107211e036407487f7093a4164a0385dd01ea190c63e80dd192e252403540b3802600bc05984f2822f00bc27940b3a5ea012e0099115009502765368a19144e45cc51a404b80260b14016804b045202740598829248a0324083810981ea037691a908f137e31f41348c9706ba15d406e8c210516309c8558cc081bb49ac8be8be6816703d40168013005e012c04e80b90192042411481070166252484786bb137e32f41508117038a0ddc6138c210abe050c06e41178f8e004a084c0f514a1041e01680f518fa315c1dc8caa817320a400940b7805e17c2059c9d306462b1204ed0350025012e00986d3005e20a418687c68027012c009802d04ae43a4494409394960c7459b404b8026108201cc0391f3a00e47098f4e802f431c13340138026024c155804b01ea02740ab80932226005c009802d1956058459e81e906b2041c2888c2708fe02cc66093450e8e443c64b84051a8502ce0499113005a005c50a8013020e309c23f815703d214440ef8997028a49ac696874b280a15ac5718c96813b444c0168cab137e067459e816105b6005c04e8c27016e070c0d48247016502de889802d184e11fc08b409d805a024c8898013002e077c65e8cab033a2cf46c581c30352033c04e8c97153215648948cc10ad6206204ec0b91ac9024e00b809d01ea024a059c4c319a5024e00b80b3016e00b459e835902121b046558c2709060584009825b05e6124c09f81e9096e14441f883c91f1e341c86880932211))) (q (ReplayFast.packedGroup 6 0x6ee35b806100ca018c487891119e2202c2cd86e5107a20949ad8213115a052436982cd03750826083847f00c2019402f806302e6233441284370c5a1e8a0b9c06100ca017c03188bf0f76470c105816d904a232a083c06100ca018c46e88db19e235c440588d30dca052441288b880f305cc0bb86b70b9e041c37e827f05e20002004c6b700c20194031856100f24de40838ac1001209fc13c84591f4e05cc9bc8107088d002635b9379020e42b4004938520fe0fec83f846f1dfa017c031896508ce211478840098a56116473e806500be4de40838ac104ee3c041398f1f0ac23cec1a18f3d0b42167c0b6846d08d23ccc26c80091e1245ac6a085188013019402f8f330112023c0488209102a00221a1c05f00ca116473e9379020e2b0413b82731e3e0d0c793838b03423bda1a1c6b71daa361c1a186d316cd1166238890c888f0bc428c43fb8a8e243219ecf0b1e8a174479a410780be018c37685e1020e463469141078bc2028c376916304b2178489c806500c6358c6ff873d08e2381a03cc06500be018c03c85e103da348c6ff916308ce11c489540798d6e14640178ac10a9e041c31b863b0a9635b429584f1067a113422a914f08b201e42b4916728290cf62b08185067a41fc2238582820f14ac28c8ac100c2018c7ff83c9020e00dc2c2856909be3eac7d283fb1d21041e2a781068b0b15840b78d5a8b07017c0318e831e320fec788457f803245422b4c06100ca3f143f18e928a9f039428c454b80ca017c031887d123624642568d0f19e115062f683d08a7345342f0451980022b021b1c8c910161a3c28c8363114200bc436436380be018c1b18994807f237c42f806100ca017c48488210fca1a2c5c788a112c200fc2d481c5123e0f0c883451980be018c90644ef88ba1f7c3e688931122127c4dd889688bb0184032882121022382224c55b0aae213a219ce4919e10ec602f85c90b963cdc3138efc866b3f5c46242ad802622d2105c06500be018c45f8ce519e107660098848834f2c2c0178a2281730b1c05c4127805e0622075cd4f1a8a198c6aa40af8b5602ba06dc63b23c100e645b88468057005c31f8e65234614640158449087a1ee4237845c8057004c00b91250fe1005e879803901da0b6c0b080fb024e090422584d10c5a11fc1de8433080a005c2ab880c802f00e407681270482034c2b7844b002643cc06d80eb0a3a00ac2f681a7002e07aa0d3c54b0d4e0ec2015c24101f611fc0b082db001a069c26881d90c5a0ef421940178daa43cc00984a30d720de4015820b066a1bec00b82d70c21049e01c80ed01f6058400990f305b603ac35c91a30aba357c1da8b79074e1fe4093807109a218b42f9937703d6069c36a86e90a963fba093c0130d722fdc44c403b931e067460f40399cca14e487984a30a3a380c2778d13055a1dfc37d8541025a049c01e80bd007643d41d383a10a9e11ac23c912d0652003401c82ab0ce5153e27b89c50d3a0bb42a2c1eb0bda112e29a844b1679150673290f3034514e6879853921e6472a29cd29d09dd076665581d90b1d08ee11d8af28a4b071438942db85b618044af45138556099a287c02125a24eba01cc49304fa00e44e4898f136e271c96189ae8a1324fc0ce8a4889ff080441944f9969a015a275c1b120d913a636586cd13f9139e25791f109f50ab6156938289c3141c38844dd805e129a26dc5650b1e443c0cd8503030a013c033939686af15742af835689ab37041c7826e8993012429244c3821a006c00a8eac897f18f48bd44bd94f6180454044b58626004c5c644158a16493a156c01b2712069214cc56f26a105fe1b8933881e7009c20a89ea804f03cc06480ed144a0ab45238511004e24f41ae93c7149d03ce14c8a59055a291c013893d06ba0bc417681c50d3a447451285110332293a013c29914b2009c07982ed0d523df2013c2ad148e289428893731836283c0e28351004e285c1dd8303149d009e0098a01053229649b98a0f06ce03941568a47144a14440bf819b004e148c5058a3282ff159c0bf9199229e336c3d285231b110c76009895281b30c7406c41038abe040a256c35b1769129e009907481ff004c39840c3818603fa250c01324ed112e0098976882b004c956441180264cba028c65900a1034e00980d2872b0694a15438da22a208a17bc01318050ab60098ccb22e10a66009907a851f43b4295845f23ae01749d180150219029e0538a7c83fb0da40fe428d889613ca13dc137213e2092120c013048109a693d8b2d21d22cd2112c64716710886110801313f20c4c4f1422180260c6418e8adc835b0d4426986e523fa209434481ad2592471210ac07105b200bc06c8a588427004c10a8213141108560178aed06262d4a109c31916a507860f089a283572cac0d58b1e841f4fa40098b5c835706ac58040d581aa2a02105d37b1add07fe329826883cf157c9f841d58c262ce20d5ce5b167106a6357806f27a1069e00680d30faa10245c8418b8aba331a0a2c64d167104fe1848ae682031bb467e40fb80261f5206cc319015903560a28ba681a3105431d85590dd61bf42468693051e03442ac863b1c9d034631d85590dd61bf406882010c761da2068c0d10ab20d3c349863b1a8d0346547901b019902be363849714fd02b60098ba700262b9c00981a88153) (q (ReplayFast.packedGroup 6 0x24408390e907a211bc1d84107800e03f631181ed0d6e421a062c57111f1024612a90a31e1a05bc2338fd30b0e406203cc00700f209540038079046201e4003806100c6188c0488d951f9a02342338fcb0cde0ac47d986630a3223342ad885919361b1c47c409188ce01e431185e1000e1adc030805f01223ba433782b11f620e443e18f9c811b001c046409180f218a431180070122242c358808c8123024433785190ae2156c42c88f88123120c04888751d0a15bc43c409180be018c256877d084613c2047c06100be018c047407980c2018c7d6847308ce01e47d4408f842621ec4888825175e12b203cc07900c601846c080070d6e023404793850bc2018403185871f2a00043e1408f80c601847d79385000e00bc0478da1056a3ea47d08663110a0a84079408f805e18d490c408d80c2018c46c82130e42209203cc06300c23ebc03c890f0e0a19347d183d125ea0de203cc06100c64e1400384671f52178435b85871f2a05ec0bc87c30002113404183cb0afd01de030806304263024362800ba1d20f42003c079000e01dc046800b00be01940318f151cfa055400d8259018a36bc89a8ed91e7a34bc35b837b1e4e023c23b86251e661aac27186d101f9023e032805f02e50236005800700f201dc35b805f08e611bc1bd8107012244d409a8daf235e1ba431486ab06861b4c367808d07a2420c047833c820f001c1bd807700160772048c00b00ee018402f8d16811f03f402f87051e6e138c76d408d80be3cb47928ed709c623cc2b788f0801701e4003807708e2431435b806500be34bc73e8daf027a1aac02f806500c63c5423c847527de02441e840078882004c03b805f00ca02340318f150492093473e84631e4e01e40d6856b000e131423581071e72120c1b588b2800f017c0328e7d0dda055c5748a9b02ea05c40058ef7000e023c032805f23a611ac79d8f390792162479741ad811a019402f80771e7a018c78a8249049a39f42318f270dda06b457481bb0e0a3cfc64c865a835b0234032805f00ee3cf40318f150492093473e84631e4e01e40b881ad1ded06ee03c87af04960dac456408da1fe1bb403c807700c2017c23781bb049a11c42338ecf12ca109c06683af15261ec46708079011906ee87f86ed00f201dc9c2801306fa1edc2388427019a1ec4046c1bb011a10dc08341dd80be018c78e8f1b0e0a3c3a0d6c06100ca017c03187051e7e11b479c858711fa243c1c2805882e73cfc3828f3c82bb000437e408d80f205d457481bb07f6041a03cc07700c2017c031807902922cbc73e8edf049221fc071841f004101e637583d900f21bac2ad8ae900ee018402f815d011a0dec770817d0a8e39f42118172811b01e4046815c82fb0da4466415d80c2018c109847b06a220943598720811b1bac2ad8ae9011a082207ec3691179024640a82731e1101e6375855b15d201dc4b58079011b1adc5934079894a1bac35b806500be018c03c8f1517a645ac23c84751e1220541e886cf27e901e63758209037501de03c85e100fa018403280770c7a5034574933102fa023404888d711aa234c66b856f0fc218cc2cd883f119221dc46d88a5059a33d2048c09100c2019402f80fd11fa11ec41083c31ad503f6358806500be03f447183c308721eec2bc8551099e23241ac890519f2225207ec06100ca017c66b856f0fc218cc2bc859b107e10e446483c311da21dc67a82cd114d0246030890b11fe239c13f856f105208b41ac8896811b01dc31e933100f21784a06807d011213c404688c111c60d443598826811b01840328cd70fca1b9403188251172239445d408980c2019403188fd042611ec668882480ef01e403e825b01120234047809100c20194031815d03ba01dc07e88d511fa084c41281ad0f4619f45a540fd80c2019402f806309e21eec45f850080ef01e40ae81dd00ee01f4030806500c603f447e825d121e13146788575088e202212eccf5059a0b1c456831304d103f61258cf50c72093435382d501f9092e03284d911a635c446d41dd80c2019448889070a32335c2b787e10c66166c41f887711660b3467a92f282bb01e403e855b02ba097412588dd08fe07741b2836b06d222cc0c988cc83bb156c12e807700c201947e18fb903ba0dea125c07700fa01841258271090a0dec7dc427180fa09c4241854786d222e2138c06100c63ea413883871f6109766d091f28497156c12e8ce710fe4d1c2b5850f09622a4c03280630496236c45286c906d6492a125c90304161eec94388b082bb156c03c80770d6e24442a3815d03bb11c4673415d8ab6151c2f0806100ca018c1098351104a1e84372859b108233c44ae890f07a210942d8824b03ba40bc2b58efb02ba22b2125c06100c6092c6c084d28a8f01840328d8d06e60dd425984b10ad6143c4a082128a0322e428088d28a3301840328063119a241c280cc6d104913c60308063238613c441288c089e31f6c26fc06100ca335a26cc06100ca017c45f820b0f7643ec48244c580c2235448789111aee23f2223c63311e62084206847a886f01840328063086e0fec4938907105201641ac889c87f70fec21bc06500be22fc10587bb0fb648ea1fdc061120e22cc4e688f884130524104438b8dca13121a1d13508de1b448d7850084ff018445788e70dde23fa139c0132105) (ReplayFast.packedGroup 6 0x335c47f8a771fae2412046c31303b101e6032805f2575000603c800100120184031808d06ba22dc3ad868b212a470c41280d90122246c46286390d6e2f6476692f707a21b1407e82c70276134a07ec24d0c7233d4538854306ca39c419740d980c2018c03c808d116e1d6c8e188250ebe15e4345835d0002019402f88bf0122235c54788c481231ac4269408d80f20004003806500be0234547884d10ae1ac4048885d117e1eec2bc9095099e0d642f582c713de0d9400486b7000e14e43a1923710a20f4436884ab1ee50246003800110ae3b342a0408f908e00bc421801306322122046c00700f2212c03b86e51082451442890ed001101e600086390012001c29c8079151e4b1c46a890b10aa0d74358806100ca017c26784d30af21a2c21c8169076a0f0c0648a6108f501e600086390012001c29c80791096084c1ae855519fa223435a806100be13446f6862b117605a40648bca80f30004030806306a220948e18079011a1ad4413408d80c2018c41286e5108225741e887a10af2470c1a880010c7200240038539011a15547a88cfd11261b1c5ac8c0905a2223a046c34b121501e63d1862b06a218e4003853900c2017c03c808f011a2154134802f10d205a40648829063222b2046c009246a023444b408f913a1afc4884079801201e4488845f062622ca03cc009000e01e442b808d83fe150203cc06100be2e3c004803f1a7a11ea01fcccb00110006004806100be018c000803f011a01e44658927104a1e8c31588b7121e48d459c8b8f1a7a23b203cc001007e0234047809101fa01e406c40fd80c2018c41288cc81b301840318825111a48d41094091811e0004032806306b2152419a408f800200fc046806500c61e843d1859b0c5623240cf83d10122023c44b4091923622dc91a890a811f0024367806100be2e3c47388b71dc6242a046c00710b601dc3d0859b0083232442b403f8002001c0328063007e010442d843300ed0106030806500c622dc3af875b0b36470c678816c807f0004020803e80ef001c0308063104a212a020c06500c633c42cd883d10161b940048061104a4d6c109845f114500fe0008009000e14e4030805f00c6216c465890f104a0da47a887a10f461b9447b85790c562104363870b0ad62d6446d906f16722e3c02088ec800300240038539007e01dc046808f121e15543ba8001005e117c43583191161023e032806319e220242cd862d107a4d6c5ac800911aa117c452408d811a082c03c884c811b216c3d988da80ef00fc00480070a7201dc42d892706ba2ba42aa8557121e23b445b86b3199d01de03b8009000e14e40328063011a2ba42aa885506ba3f5c485408d80ca018c42e835d1fae246a03bc007001214e403b807910a221744268ae90c7a11242828af50f962a9c42b407980ca018c1ae88b70ebe1a2c2cd807880ef12ac00486d1000e1adc29c806500c601dc464861d0b521aac163800125ee235c473895f0e8d01de003806500be202c404868b0c5a22dc4ff884c807f156400480070a723da2004c0090d62247a004c00710be0d746678009000e217c1ae806100be05a445b80c9122a42c44778b8f00ed0026003885f00c2017c484835d0012059c45b8915033605a4064803f012223ba01fc00710be01841ae806510421f6c1a5891e80130024496806100ca017c031875f0eb605043ed84ad104214f444488ef093e137c47d802b12290026003885f00c201940048915116e1d6c3ed803f19ae242201fc91f000e217c0048915116e1d6c8e1808d119e034446f875f0af2019402f91fa8013001c42f891f007e24242aa800911de1ae4047892b06c62324444880b17b21b9404688ce811f002447786b9007e13d44844009800e217c030805f001237b4450403f923e001c42f835d00c2017c297808f0fc21f940a0859b0d161b94464816902ce023449580c90336233c04888ef171e22840178c2110da00fc8598888812315749c58527085e4b6c9e984670b42200473e408f80c20194410853b0a7a23bc2b5849f215e23ea046c06100c62092003c007055a001c18980779142002601780d910d9001e0048013011e023407e80771af6004c047800700ca02440628a5b111622a42b786b507c503161b580c48123018403288ad213a23ca03bc08f00ee1bb435b80910aca057207ec8ab06262252062c06100ca335c8fb92ca8123140c047808d00ee019429184410122031447188f109ca234a062c45d09de18cc35a89c08123018403288fd08f61efc46a408fa1fe01da046c077011a44548e6408d80024cc203bc01300ee001c030806500be0de4046887311460d6c1b58fb71e4e38bc0bb808f119a0a941589030811f1adc0328063086a231472e88ca811b01dc1bc806506d238bc0308063104a1b941a884d280ef11c4031808f00ee0234009837911460dac812408d80ee018c0478369050e409203bc077001501e630e867b09a501de876807900ee018403185710d8a302445e4079811e01e4048816f050e1c140318fd51bea119c81085870119024602f80630e0a0dec787408f800e08c403c800701fa001c12a86230122119c337808f06f6017c7968f43090a05f2048c4670c46001c12a866f012218a4003807903da1adc0478251037e46bc35586d10d9e031432483d0812301e402f800700ee))))) (q (q (q (ReplayFast.packedGroup 6 0x1adc35c869f0a5a100a0d9c6f90dee00dc0d981ff88de4a5c22d41b384560616348868d0d6e1aec2f1854482c71be435c86f71a620fd469483c916ca118469583a307da0f3c01e8cde827b02ec12d81850d6e1aec2798163027a00340e48d1d1b96453c53941858d6e0614279866b035311a432841858d6e030205dc25b0d6e02ec0c28469055e19ac32880c0830b096c0ff80bb02c71a4434686b709e6030498f915723d102ee0ff806704b61be435c86f702c6061405d8b65079206a410481b319fd08261fe81db87ea34220d4c6b90df21bdc033825b03fe058c0c280bb16ca0f2423786b70416096c37c86b70d721aec7228e4307fe10b472383f7023e26c44c781a91a9102ee37c86b90dee39441fa84011c8202ec680418583961a4434686b70d7211a40ed8e4107fa0fe46808e55045614b42f191591a7208620b1c3f300ce1be435c86f707ca0fac0b18e451a1202ee1e481a5235600f405d416387de0f941e9806703961be4348868d0d6e1ae435d81db19fe370c723822b0a5a047c2ce85e31bbe35240c28da50b96058c8cf41db8d7246ac0ed825283ff019c37c86910d1a1adc35c86f703fe0f240d28b6504120fcc8d58231225a08ac01e85e3072a43d48ac800d08c2063c335821e846333cc1308cec83ff019c37c86f703fe08c45b283e5041108c635b86b9041726c412342099b8a09846fd41ff9b8609846fc41ed8392373a0eec6b721cd076e34886f708da50920ddc6b701121aec9328a5113da4efc00981bb077e13cc356820114ae275c0e485ad06be1c4a0e5c1bb0d2241ac0e541d98d6e1aec5cd41d58bfa01c20e5c6bb0d6e01c435b86bb0bfa112a0dfd265039106ee35b86bb0a8906ce2008e44807300e470e41ad86a20da42b784d3215239e414c86e5080a1a0c3218337103607520cfc6b30ade1264706417d85a60c3a0b6c51502d902a60548bb0810f1434043417997ce073c57941778302479c0c241758a16221a0b9c175005e05cc58c4175811228ba0b9c01306262e120b8c71d15e905b628b847a81431ae486384c928260d1a000c001014105a6000915482bb000491341558002283209ed01d018104d69db818e820f03f45fc81db26ad03f60f18dcc81b3126c1bc40898632022204ac21709aa2752044c0951996022204ac013012a18145cb40958112025405e801321d243b42fc8ba1170a2ddc062c50b075a49a204ac0890dba025400990e90bf22b82044c207018a0c8404440c586c2180405640bd91d2447204ac08921d20c5400986050bf22e82047cb9d0bfa2e5a046c38b0f29022600983150c0a2e9a03cc01313ed01de0098ada80cb18142f68a3a80c70ae43c840618a362a9a02fc2770365016622583bf0619010e3648e9c8083272432389c6807f1acc2694039a27e394a005d20b1af2186c38f90b480132c044b3806f14dd0006009800900020c7c191888b005e2192004c31b0001001e1ac8d18800300040038009002621c2004c00700020024437802f06322182004c001000e004c1898870800f002c004806100be018c020802f007e001c256877d0f0a425431588b704d22e3c23d929107a2461493e88ac800f00fc020802f0012001c021889b04d2227401c86e70e1e43b42818af51125010e004803f00b20c4c02140598026002c45b875f0282018c02f922f062622ba021d1131159010600580410086066c0ce8869051e0022021c00b06ba018402f816700160d7402f80630ebe050402181c504d5010e0208063002621943ad91c32112219c189821710c50106009804103960c64457404180160a841ae805f00c609943c2862b116e004c0048319199622b2005c007011e001c0464001818a0004004806100ca010400588fd00b211ec021875b0fb614fc03b4043818a002c000804100b211ec47e800900c2010c109836914ca01de20688f28087031400580010082016423d800900c2017c1ae88fd0a5205a4064800700ca01dc29f853b244623cc2b583470da213dc27384fb08de0e8405e80431cf901de00480c500160104030805f06ba05a406490fd04d21ad4853405991fa0d74004806100ca017c25b882101121f943458b8f02d23234134400b80160104000805911fe00041ae863900121adc00385390b9e25bc2ae88d300f2238a02cc00b0012010435b806100ca017c031805906ba01dc2e7855d11ce208424c87e504f61a2c4628b8f02d2323444b407786ba019402f86b123fd0166030805f00c60d7403b87e50d161b940b48825019218e400480070a72018402f896f00b222e45c790fd111d01de03080651042016631c80090d6e001c29c85cf12de1574468400b80820004030806500c6002c4048633012a01dc1ae805880ef00040328063244223fa005c0090002002c03b809580c2019448288210a7e14ec47688f70ad642ba03bc06100ca018c464819f11fe0f4441086cf1dc6239a005c00900ca018c3198077033e002a03bc91906ba1ac42684041800e02543f0859b00ee010442d4077812a18cc0098076812b0024000800710a6018403288210a7e213c206885080ef001c42487a3107e01dc5ea864301290316000800701b2214c06281d881b30d7406c40438086143a06cc00101b2018403288b70eb61f6c66b88950626004c45540d98002001c030806500c622dc3ad87db09e2) (q (ReplayFast.packedGroup 6 0x10ec03393a50ea620c2053c09f05e644940538467097d029e05882f3224a101437a86e90112027c1b58a3d014e2bc451d40eb800645e422c9124814f485c574409f81621ac4062801b013e03ac04489911452029c1aa8a1c814f02c400d89e1146e029c295838c81d743b4058409f816203140178ccb1a7a43b41348b05013e2c4a062c3130162332c00980eb16e202c425a8b8b21da03145bf40eb9a7a02c2069c63d00fa159c0db406580062a9202cc6430c9204d200dc01b00ca332c069405580061bb4649401b8162019400d80590162019400d801315b609a404f8054803712d4009801b0163019406940af8006079a011c3c3209e26aa00dcd3d003643a42f68c408037008c05783bf21da02c44cf81af003502c63738503019e341a057cd3d21da019413489a5171611ec63086b50572033c8748c89190e0efc057406581d600bc058802f017643a403240bb805e02ea03cc02f011201e2075c013005e022453140bb811228e2058c089147d008e0448023005e0d7449b405b8bfa2ca2011c35d0045016669e8b0480ab43b4589402386b2256a00dd0e9135100362dc801b049e05f41f4814e800b0f0c389400380b6016400186b70d721bdc002867300aa003401e875d0ca24562006c05b00061bdc00286730d6e1aec7228e4b1c1e198c038400588d2001402a8022800b016402d80030d221a3435b86f7000a41a42ef867122b100160028003016200341f78e10816300141f78dc4804700141f78e40801b004c002805b00b2000c35b86b90dee1aec01e83c9079e37848d68289027a036c00681a903b1001602d80030dee19c400280590232016c02c80030d221a3435b86bb1cee386c8ac86610bba177c07a90691c8e373c2e086c0800b001402d865100061bdc33880ba800b11d402d80030dee19c4002868d0d221adc8ac84690bb9001602d805900061adc37b86bb0ce602c400284d7023e008c0758070816302c402d80030dee19cc34686f90d221a543498e771c3613ec2cf8e731cd2395433187af08de230a058c05b07a6465432880b11cee35d473984e30b8e05ca058c3d3232a001602c86f90d6e1ae4002852c80b71adc35d844b0c0202c402d81a10df2073202dc6b70d761ae4186805904ce016c346869302361d7407b8121022a13f418385071caa35d427184791ce503de35c86bb0d6e02c400986f901ee04fc0c286b70d761ae4058830d00aa190c2818521060e36dc3e4909517a903de35c86bb0006046c0d280f71a8a0e4469f411b8d6e1aec35c8003061a0154707811b072236920c2c4790b41046e02c812102360612058c6b90d6e02c4296830b00b102c635b86b90d760bdc35b86bb0162180422540b1816201540d88e47234e4a5c73483eb1ca906c635b86b90d7601542258e470bfa0f24038845309fd02c600180590362016c348868d0d6e1ae437b86bb1a6a02c4144906900aa112c72385ed0eba178c0c740b18006386c00980b11b9e098c0ec40b18d721aec05883cf1c8e0fd42368e688363022402c80030d6e1ae437b86bb229e4f6493282891fb207b207ac0590d724f3202cc0f500b2000c37b8fea830b391c6a485070b2d03d602c8003106501660c280f5000608bc35c81b1036633fc02c8d09251a0e841f58d00836701640ed81b180b210040d980590802086435c80f5030a000c1d0928d045d061635b84f281eb1adc07a85f10006061411b41a9854a01c20c2c013036203d400193fe82db180454e40f580b2000c07a8cf70802385a07ac05901ea05b433086651cde176410c416d81ea016411186b904120fcc2008e511c8a1d742ec83c9252e012473784291a6205b46e540f580b21ae4684866501ea081c10483eb19fe34041e492970eba17642148cdf00923444676816d8522305a07ac0591a12199400186f90dee1aec079821b19da06c48e084eb03ca01242328cdf050a33fc0dc843101ea077202cc05900061adc11b84f28103020462e413d8d7205b49e440bb8d6e456202cc0590d761adc133405988da004c02c81b10352081202cc0030469015635b86b90d760162001c00308ee06140dd800300aa11dc1158d0107d611b468440038d6e000c06080030d7202ec6f8822b027a07fc00991ab0e9d02ee00186b70dee02ec1d291588177000c05d86b722b2087c100818f0c022afa001c0550d221a3435b86f70d76177c328846f065204f400184f3001a08040f281c919d9000e02e8019000504f637b869108de0ca402a86f90d6e1ae411582271a2233b4006813d16ca0f241238cfe827b003402a846f1a0a1adc94b915b19fe33cc2e086131981015609e86f708de1be402a8b65252e11a422d40558d720f2409e805508d210040d9c2091c89058e9a78a94827b022409e86b9079210a405d840107e6394422982f91a5504f602a81fe8177072c348868d0d721aec12d80bb016207940fa928d044e47a41f081fe8177096c05d813d02c611a40d981eb234e07fe0ff8eb31a0107fe1f283f319fd07ae69583f319bd06ce348868d0d6e08ac23485e322b21adc35d866b043e07aa0b1c13d0176096c37c86f702c606cc105822b006e07fc6f386910d1a1adc35d8e510bc6172c0f5420b836602ec0b1825b0416342410cc3f31ca106ce05d813d02c6096c0d9929504171be437b846f252e116c04284750396) (ReplayFast.packedGroup 6 0xe8600982dc8407080c144c0cb05a9080e16c80fa82eb17f40f54119805e03fa065c02f06a502ee93c80b386260c7202ec40b13dd006600c801308fa43b404491110dce1a7408f85290a56460405982ef139608840ba841500b9024e4f9800113f101761b589f4803343b400c86ed0c7a1b9c08f80bb21fa088400986e7023243a4234863d0406460400c914f051219ac23e86ed0176047c87e805d01a211ac1be80930a5202245098571156617b406540938ef63dfc04489fc80bb14a400d91d301120884598805d0ef605ca02ec56d0ef602240498eb714450066009847d00ba43b400c86e70a56041c1d04175811205d411043a181120884772817582ea095a1cac31305b90e4607b8234871b0aec15c826287170a3c1488ef10469058e16a81cf02c50e160978d5c83eb419423d821103e90dee0f580fb05b61f3c186435381120942199c08904f50b8e189822e84532f5416e41e5894614744e241d78ade2b4a0d5c22f04aa0914125414781124ef2073c24102c2028c0c282db002e051c0f2850b01cd051e2b58c07045101fe04081eb014606140b082db09a2191400b85ad00fe301c2b581e5028e0ab41a982b0828f18f41de8db9038a144c144407f85b6134431982290356079400d808109a218cc416849f1cb62d8403f82dc81cf1344322910b1f7e00ea051ca9b05c601f4879856502c2031c0098a8b01c2099c12080e70146265c0eb8e7903060ccc0a3801a86c70c4c13142e383d6058400982e321e60c1c063837b0626098c13584c722890b8e07d90f300262a2c04081eb0b5a05847fd82e30102006c114849f081242ac3eb8359056e0d8a1bdc26905221b1c2b892a686c7006c04081ab05aa1f8431986c70812166c41f870b1afa187203fc49f06b207b485590950fb60ac43a1807f24390a161b588868103004c040828486c320e4385408181120c4c526802f1671016e02d808086bf016c1d5408380b6020a07bc05b01ed016602d80588153016c054417980b605e2004c05b001104fe02d813e8083016c020435580b6142201dc05b007508ee02d823a81ab016c06a41ab80b606aa107c05b041d078602d81e0842b016c10a40ad80b602b2184c05b0611063e02d818e847f016c11f434f80b63c5a04ec05b0139031e02d80c6868f016c86d407b80b601ea082c05b0209083602d820c8423016c108429780b60a5a0dac05b03690d0e02d9242867b016c686433780b6174a0e9c05b03a509f602d827c848f016c123421d80b6087219ac05b0ed900ce02d8032864b016c3c4432380b63852190c05b26750c7e02d84888637016c44f431980b60c9218bc05b18750c5602d8c84861f016c5c4430b80b631d217cc05b18010b7602d8b6c85ab016c58042d380b6302a168c05b185d0ac602d8c1e855f016c49f42ad80b6263a150c05b136d0a4602d8af2851f016c573428580b62ec213fc05b16f909ee02d8a4884ef016c568427380b62af2138c05b196d09ae02d8b9e84cb016c5de426380b62d7212ec05b1791096e02d898084ab016c508425180b62862127c05b1559092e02d8a34846b016c537423380b6275a118c05b13d908be02d8a028457016c4d1422780b625c2112c05b1339088e02d8c5e818715ac061406d80da07aa10fc05b1762191c5d9421b92fe0efc0e7928e843308940c4420b8b02006a104c4a5003506ee31c81ba840b1dc400d41858ac60612100c3e108de20d2051c56700fa060c31f809f0146484a0ffc34f003507a68de801a83ab1cac52f4127824e03ca0d4cb09005e28820bbc7830035020e16c84110106004c0f581d5035e18f41559063224904b633f871281ef004c7cf408381060b640f580f70a06149c290819706b20c3418383bf03d2261c07d8ac3003503de16c8359006f03dc0d08817025a00dc0d4806c81ef039c18680f700362aac183850703d2065c56180fa81ef039c18680c90d6220b43e6838081070b640098f93061a0b740d0856103d62bbc1bc8083077e03dc37981ff0a4205da0ffc2d9029e07520bbc307092e140c54680fa81ef027c07b91251b2e38aa041c01306f23e4c0d085610b4e168404181c9013e03dc83884432249020e0d0856103fe15ec0bb907108aa038c04141ff861a0c1c28383bf205a40fa0fac56f1cf2209c340936483db1ad464f41eb86c200bc22541e78bda05ca0f2c4dd060d000e001823281d3000c07441dd8006173a0edc003062d076600184f4839b000c8b041cb800644620e4c00327c106ee00187568373000c7aa41b7800631c20d9c0031fe106c60018d6c835f000c8bc41a980064f9a0d2c0032311061600193f082bb000c59f414f8006324a09ec0031fc104d600184348237000c85641158006481207bc003233503d60018c1081d7000c5ec40c58006251205dc003231d02c6001913a813f000c37e407980061aaa03bc5590035016e30086dd0a6a00bc1b0401b803602ec00d80c51645006e00d80790036031403b401b813e00bc062801b00b5027e044809e814f4a840ae409f803617f4079401b814e022405880f5140e0d4400d82f3013e03ac51b86b1048a43b451440f5803602c404480a7018a43fc4f040a7800602c400d809f014e2ba4856863d0fd20dac36486b1018a00bc25f913d05562c1457b847d0c860f0c5ea8e3510720d4438a880315d6))) (q (ReplayFast.packedGroup 6 0xed4302806704a2026c2ae8267242e176c11990d9017e0aba04dc1eb04f6099c35883b5002608bc04d837d06d602042338167038a085c12a835107ba1e6c10481c1025e0dca0b3c5ad06d636e438987f5036a0d4484a825525960812033c1eb0d620ed42b183c5087a12441e3883504f602041338da3002608bc1b58167038a36e43fa909510ee4b2c2b5806682cf09ec5dd8217036a4da40d5415b837a02020aac251046608c48f682ae826334f406d41278412070420340f582e617b45c140db831e17b40f540918432080a033c20903fd00260488039052e20b43e6806703d6036c00482d50336062c1de92b121a211f42d185a51e8206ea048c06703d600e411a80db05aa49e414b8091099e15e434592e3107200240b3812f00260a3c43b83bd25a6101429981bb06e9036e0338039052e03d40c48b63033607ac97187a91072004c147836b17aa0e4c321829f01b503d601c8235054a1974093812f00ce157c14b92790636134c41386f1212a07cc098825f0432192c31b80590472482c0ad806925b205541b5854d01e9097e5ea83ae83e7209c84a84cf0b36197411a824306ea04cc0b58b39080a080c1478e670c360d9411c89988267062432182190c9204ca0b5c18917aa461432182190267063c1e78010824f0a0c0338b630c9e04840f9814e80cf00e411a829724f209a40ce8133052205ac12f8f8d09a6209c3b587ed0d161f6c0648089106e019c0ba8127054615bc6b28e1d1aae140c54f92b0854718ec1348077054607fc23083d126290a8e1e780cc84bf49e41348039046a0a5c73682d4848701dc1e7837482d704bc099829124f209a40ce8039046a0a5c7c684cf0f5205040b5824303d201dc958837500360f3c24a86a907a20334a00818902be4b64256836504720c12121c269007208d493c8f8d107215bc0c6c877075d05ae01c823524f209a40ce8f8d052e133c2bc87ed025e0b54004816b08fe42ea0b5c26903d205ac0d682eb080a27fa0b5c26900720a5c9ef818d1fc904ce93c8269033a00e411a829706360c9c96b882d09a61ea441c87170d161b940448369228a4b64154801327be01c4151828f0d924224160910117aa40248c3834704be090c2b982e1025e04cc31a83ad03fa05ac16a90a503d612e42b781ad05d610141cc8c3287a306b4104818c873b14bc213401b873a006a1bac37500350dce1b9801a85d70bac00d43cf883a006a1c2c42300350dee212801a8673106400d43198afa006a0a5c14b003505260a4801a847712c400d41d98966006a0e4c55b003507062ab801a8377155400d41ad8956006a0a2c6eb0035003e017800e81b300bc06c41258c6e070207ac0890631009e017802680d71acc03540d386ba111203ad203024900e60ba818900ea190c069803908164baa069c0f502c205d40c4863d07b20a440a28269035a006c1e8836903d61c7441391b91072470c1d6857103fa4f7c00b833d0e2607140dd80d2835b0da473c8681079d051607a86e902ea0624148836900ea190c1ec863d02c206bc93c88270fb6470c0a293df00560724958801b0476126419d881f0a7905161488175031205841ec80f506d226cc00d817503b2062207ac17503120a4403a863d010205140c780f50036072407a801b02c205d40c483d9104e470c26785790e3a20e40f585ad035a0f440ba818907b20584416873505820eba0d6c17503120da4134874327be01d41ec863d03d61a04344870b06722e4c2b5812f0472184c42c8dd3237a156c16a833d24e60dea07ac17503120f640b083690c7a26cc9ef80f504d2105c0d640f582ea06241ec863d02c200ac9588499242e03d40a792791f320b5203ac17503120f640b081eb00ea006c1c2826907c20a441f1856103ba02041b4871d104e38d46a8883923861a0c386853323f90f8e148836924f2209c71a823b13110f860ba818907b218f40f586ed00723b3408a80af1132063c4cd833d0b5614921ecc0c707b200e21c2c0750036058414c882706ca0dac1b48b6b051e23ac1484075870a020403a83d98762031a03ac38501020f440b081eb25c601d21c2c175031205840f5860f00720a4406383690e3a209c6a88e351072470c202870d0d061b1c2b58339070a4f7a03ac0751c690f4636483ae879f06b41e4c6c5031d0eb62b5856f0ae2006c9f293de850705d40c4420381020a4414183ae833f06bc05140d1a5c607aa03ac839075900e604086ed03d605842d6803905b649e438e84cf0fda166c03a823901a2006c72982d5029e0614134819d26663592068c03905b607ac040863d01a2072410180e725621f3c0e280d3a462099a03ac16103d60b6c268862b0e3a20e441692790b5a18f4205830105fe04bc15b82cd051e1b241b588770e6a15ac03a80d300362f4c06881c906f609a40e2926f106d034e3768e79093209a444c92b0807318f420586ed01ea09a407392b127ba33ac00d803906020bfc09782cd0dde0a3a01cc40b27ba33ac00d86ed0c7a03d407392b109f209a404081eb0b5a08e401c828f0d920dac0cf8c4d056e04bc3b9403988164f74675801b0dda18f407a80e7256209a404081eb0b5a064c069812f00720b521d8c40b0ff505de990870727be15ac2b78176875f004c14743ad86ca0da45ea829109520a3a1d5c2d906190e9688d8d7d0995) (q (ReplayFast.packedGroup 6 0xc00f80ef1a75007e0038321003e00dc02b86350df6000c03681eb0d6200f418f819f060e0d9424f8a67025e4d041a4819b0d520b3409c81bd010e49da01ec007003e00dc02b86350df6000c03681eb0d62052401e934103360904043c321060e15c47f2858f032a120c043401f800e00dc02b86fb003e05240d6838506e5007e9b9803700da001c02b863521e6007a03dc56f0481007e0f5827d0d620c84268864504820bdc8974003806e01b4003805703d61bb406d85b126e60c840968635015e000c5518365003e06e40d9813d19aa05f424a81ad025e07d41238e010a220cd200fc007006e015c0018aa306ca4dcc096863500da07ac358819f007a01ea001c0af000e00dc02b93730642036c0f586b10dda007c00e81b702c200f4845831f0006134431983071b7e04bc9ac41618dda02bc06d81b7000e00dc02b812d0c6a01b403d40af825a1bec003803700ae4b440b08149015d05863549373000e00dc09686fb064201b40bb81eb0d6220b426892e30f9a18cc41c81c302c21a1487983210d620c7c53390cb025e4c920e1c0fb04820c3470e8499075226aa002c67f064207ac364830d01aa0012096c00726e60c8401b805701b616c4036817703d61ac402d84d10c6603ec13389930162019406283c3039e04b41db4197a4660c3a062c03703d605dc062826882c30adc1668afd04d2498c1474115811208ba036c1a5006f01b49b981eb000e0c84290803680db004c0039373022a01b40cb816103d61ac40cf8083037b0dac14741b18c92063a0d7c3210d621264268862d0c5e03ec0d0c3c3135632b421c419f864226cc18341618292016c0cf834d0c460c640b0419f8292158435483190035065e0f58007032e140c0cf805b0c82158424783190b3d067e0cf80830511067e04081eb000e065c0bb84090d620d6c4a5882d1fae18b438b931104c247ea0bbc00702ee00bc1c8406d800e18dc0364177800e022411940e3800e03dc062c0130189037e2d4867f076d03160d881cf06b60c4c16e83c30606020c0e140b1828e00bc186408b8ade4a7c14c8bc1080a2f32032c05b018a00bc958849904d215bc032818905aa120c003805700260a3c36480b10116490428f818f0fd610142d890950652190c0bb40b1805e4cca032c00703d600bc958805b0932019416a802f04d24ac419085111519016e376805a815f08ec1bd837280bb0bdc215405b8392027a01ec565029208241b9817d02720dec06f402b8b5a1ac44168fd708120b741f882d2800f102c003803d005612549fe402b800e00f401580b1029204bc37681af03d6016c17f82b7059a2a2c057805d03b6020202ec6b10b5a1cd43ef883b212e062a02dc007005602c40a4812f0dda06bc0f58239049a02042d680af01c620242cd8633107a425c169834505a100f60588149025e1bb400381af03d6017453882ff010208e42d6805b007a067c0178bf501c62024319909706bd067e1ac8038807b07ac3768007035e02c40a4805b010204bc35892c90b5a1ac468c8e3d080a00f424581f080b702042d686b10d021264111805b202e166c41e87070bfe14c49de8d19005e084202ec05d000d062e01e822883033b1c16e415d95161cd424f831526b60c3a058c007034202c2071c6191ca600f2058c0070ac2060400380b100bb0b1c02e40b1800e0d3413a90d300bb020c01c4007800e07240a480b100ba0d2435481aa80bb017400381c902921bb41b2815d049209e419f818326b2062c1b9823b03b2038a0c5c081080a2bc40c786d7039a11c410580e381c600820aec149033d017600381c903b9001e02e815d034a01740f580810816477c0c98039000e10241ca40078b5a1ac4003415d94a633d202ec12f02ba017415883a106d63134532818a80bb102c0de808100ba4bac25480390c8649dc5b581ec837b07ac20585ad037a1f843ed859b03da394c9ba8038837b102466b8bc5267a0c2c879847a800f0c048ef8239000e00e20d5c37308e2006a0cfc34d0f6a0c020c5c2d321e60be20b0c14903920dd20afc497098104ce097837482633934147410d82661d3204dc227038e098a03fd3df00d64ac2033c3bf03d5012676b815f1ee9011e7f19186807b191c168401583d617f410a80490026019c00a803d008e01fc247810d09d901fe098846b08d20792033c48d00924f4c033802f026211f41da8469258201fc2ae81eb02c24e0c3bf90f5106a02040c580eb013611ac0ff418b906a020401780c7029a09640c5837280ff04c4033846925821234009804927a600bc23e83b508d601fc063837f03d605849c1877f21ea0b5c0a6883502f21dcc040818b8b5a00bc04d8da70e2501fe246846b0262019c23492c100924f4c23e81eb005e0ed49c1877f21ea20d40bc82db01021ac4267807f013505e60e081fe80ff154c03f416783d616b40b087131bca05e2024c0670262119c02481fb02cd0126033818b132e04c441a8049091e015a024c18b007a04c40338469106a02044cb8049005e06f434d86a50bba19ac11b418b80ce00bc098816703f607e484581ab0d2e1a740c583a3106a02040cf8253169e06f60b081eb0aca16b41c5838d15fa03da0d5c13108d2062c23683a70bb9062e24683cc82cf11a4a148130813716b414b8713099e058c2bc937e80cf07ac358813108fa) (ReplayFast.packedGroup 6 0x11c0158085016e090400382db0072102c06682250626089c00082cd1a0608aa066c00703d61ac416d84d10c8a134c345803901be4b3c0ce856b061a03340b2812f05d5037e288830c818307ac35885712506141418640b7808e00ac04283b101ce03b4023840b13aa092401591df02960b1c1eb81c104120ec419882ef21ea09bc92c8178810b06ec075402b802600ac09783b10102021406f80b70816275411c802f03d617ec3028250816f037c023840b010a0b1c017802b025e07ac1d88081000e1bb40da80e306ba0dac2f780ef055a29940c7889901d6102406081b7016e0d5c1ce903a81bf00ac0978047000e1bb40a780df01c603be1ae836b0542299462680c1002a0892071c35d044d037e02386ed029e07ac358802b025e0ec4040840b010a275411c85ad1a32037c01780e30c0a09ea071c56f14cd037e340849f093214c40cb801504fe133423d4085805604bc0f583b10102011c00386ed00720b6c04280df029e49dc2b7822d0619037e2d686b1105a037c24c830c81bf4b240c040858762011c376889901cd00ae1d88081081607ac00391df03260c0401c82db0472021400a81850055021600381eb0816477c0c9803905b61ac441687cd010a0e0418640c585b600bc2f781b4808f004c1be87fb0026011a060c35d0455011e04082150c8e031400a81eb0b5a1ac40038a8b018200bc01c82db1c7e077c413882d1aa21d342cd9095080a15ac1d280470d5205740bc40c183d616b435880df099e209c2cd9095018200e42ff82e281bf001c06f40c5842a03140f5800705b600bc06fc5ff03690316009821503d602042d686b1000e133c413882d09a6166c84a87cd0d16191c88d8239018200e471f8eed019e030c1b28301025e0e240b240c38d6238d43408a82818300bc16383a50d92045205bc35d044a0f0c1564099835a006a042c313027d008e001802280c7004c0c54055a56200bc0a3402380c6021402a81eb002600cc16c8297002a0e54189813f04fe03541e1802301231a1c389402387860b9c95787930c5e008a042c01500660b6414b8013010a04fc13f86b503d60354268882d0c5e1e3c10d87d8810b0c4c019406382ea00cc009801506860b6414b86b5105a1e3c04c40478d0e0adc34183a4806700cc0318047016d01e60c782c701020c9432d8e230502209a023c0850dda00cc16381b70daa011c03c85b5093a34ea023c4af035a011c10b40858dda00cc16386d50b6206cc03c81ad071e0b1c04840638066018c5428084814315ac1ba4085806600bc06040638066085c01981eb002a071401786050209011e163939121ad00ce00a9065001215ac95882971de6005e41c818c802b147420681eb0946011c0178015076a0ef49f680fa802b103400b8047005e0c840f585fd0026005416780d50186056a00ac047005e005c20680db0daa07ac2fe80130946018c0408cd5002a158c7cd894d2186032496883e71fda190c04c80330d921e341b88f48802b011c01784a3002e103406d86d50dd202840f585fd21e60214061818905a205b413b89bd12ea01bc00a8f0307fe3c12061c40d01b616c48354063808e00bc00b840d00c60c4c11a4063a1e610340f585ad002e011c01783210d62004c38981cf01bd011e00b840d03d618140098233045e0a34040806304a20ef406181bf0462011c15c83c104aa000c06240c3881a07ac302806304a20ef4009822f09e61b2400b823306b61ac438082af0e3a0dac86c88390e1611f4061834e80c71034009828d010207ac302822f002e08cc25185631f364fb406483b500c614dc1184017881a038c00b894d020e099a071c40d01b61b54071938907be4aa2071c40d002d037e36480ae818b0d3c0aa40af837a2bec0044099864207ac0b68189259a0b3a048d3910699021e4f2831313f501ee16c8070806f07ac0c48827212a48dc0c78009007208d401b80910b6200dc148803f0dca12dc2b08039046a10a4009828f20124e740bf812f0472190c1968057080a06ba032c039046a209c8e1806503d600242b08037026a0a4404083231c3e4b9419d8405026501b64139095046a44048dc828f0d061b140c7816707b60202032c00906d200dc148405d818e001c1904057a0ca209c84a805726b6020202dc12f02921ddc148405785e6419441391c300060a443bb812f00ae0d9c24a801b0ad604c202bd2b120ca209c8e1800305221ddc0979089047220b43e684cf0af242545ea91850c86063c2d8832d03d610140d0404f803e15942b081c900b6015c0279065061a0174120404f803e159c07d401f8ace00bc1a981c90aca015c02d801f005e0da4032401f80b6015c0e480030aca159c132825d0d66007c0274065809e1acc0a3404fa3720f24413909523721a04027405b8ac207242b7805b005e0cca02dc56100f6072202bc003018e0d44001803c809f1bec85590a90e1a190c9d98080807b00bc04c401fa22a0382001c177000e07ac01b806d0006007c02d9373064200f402b824101e21ac4416871714ea15bc078856509a21914533812f26820b0c0cd9381009d015e07881eb06421ac40e7816304d215bc23f84da807b001c9b98321003e016c01b805702ee07ac05880c5010e00f438981cf00ca06fa01ec6b10079021e058937300da07ac071833c807b134431980de803f)))) (q (q (ReplayFast.packedGroup 6 0x5e004802f06ba1acc005801f002e134c3728013011202b4070825527761b0c84487770c86063c11c8159277208741544017819234ec004c6b3000a00242b59209002d002e058800b000a007c01a8037007e010608c9278807f007c002800b016200d401b80810d66191c00283370e3a20e45ea8085000a134c372871d10720da430b8e350e1a1014341856b23fa00240978137019601dc1ba40378d66020419b84d30dca1c7441c80370c8e02d406786b309a218bc01ec0c303d500de040825b00820ab41b4861503ee185c386812f00ee10140504035800a00d401780bb000a02c43598081003e011c0e9871d1072002c0318035005e02c401b80050d66007c02381d30e3a20e40118bd5007a00249ef807f0ad61b1c086403d800a007c02381d30046033c2708013061d00de3238080806b0204323801f000a02c4359804703a61c74408802309a218bc10e866707ea182c1ff8db70495002e0588081000a1acc323803700160cdc38e883917aa0212005c01f000a1acc04080470046074c38e88390016132c0098a8a8017020400f80050c8e1acc02381d30e3a20e45ea8d790b360d9401a802f13aa087415a823922ae01e488d800b0b52499c25e4035800a1acc00f804703a61c7441c8035003e011c00281d3007e1a2c07b8097016500de00286b3064e0cdc01f8d790dca166c0028081064e0cdc38e88390c8e0da404484cb1cce108438686830d8e10142b591fd025e0bac0d6801d849600bc18340058026000c00e82d9061a007c00e82d900e2007416c805d071a00dc070803d0d6a0c4c25e82a51bca0204416871d104e133c938878f10721f6c8e1814123fa061c0028429015218dc06a808b0eca083a002c037003a0b6402e838d01c200f418986b5097a379404082dd000a013a015c6c9005606c471a404f8d6a00fc6bc8e350dca15e432186490f2a063c11c85b1065a07ac20283c30cbd00f6070801f006e0074027807b062600f416e811b03ba05140fb8080807b0b6402e86b5009e20b43e681eb0786077410f815b05ca030a01bc363003b0074001803d052100ae36488271c6a470c3218647006e4e72008c637079e16c400883830c8608e414a401d805600bc08a802b00ae0d44193837901c2007c065805b005e022460d93bd038a07ac1e1801d0c72056a02dc351005e013c02d405786a20c9c015837901c2007c017804f00ae016e10e82b51c161e6c154812f03363db202bc351003e00bc027807d211e1e6c09782b303060ba44804037810208e4839402b80720a3c00f818900ba419441391c3211208e438e883906ce4ac41938347005604c40bf856b00b200dc31b87d480570174027801f04d2062483283dd02d6015c16a401f803e4194032802b007209a4190871d104e20e48e18035009e000c148914527be004c14783dd10ee016c04c4035a0ca00242b5818c80570d6400f90650056209c8e192390aa600d441c806d00ce0e4406281ea81830c4c06a402b80da019400f802b00460c34250828b060d01b6003802b003e0d640339065104e470c38e8839057618f41ac8b930472099c8af81eb038a1c4c0fe815a80cb007c1868067003e4194060803906420334148836900ca0b54248829106d200e4190806d0ad61a7c0044065807201942b5806c819b00e4190802308364f7a062c1cf0212170c040863503f90306060835900ce007c8328369010607b426891c30c5e1854097809d09824a1424a868103762bec00d40c181060d64033801f20ca1344189862f00260c7413180c1000e008c18740b580260382033c067003e0c3204ec0cf016502662b58098803f00bc16c8089015a4ef4364836b0d660314119835b016a094401f86e51c6a190c00f80ff019a0954011809c819b0d6c3599187273a020411c8635065e10145f281ea803f00bc119801f0006306c0728255079604bc5ee40b5805e02240628233277a1acc16c80ad016a000c12a80e5183600bc2eb8bdd025e4e4a05ac02f01120314119835b277a1acc16c80ad06d61b2407f91b90e3a134c2b587ed10721b9406682550046308425380b5073e09ea066c2c117ba3d5c735812f04860202062c02f01124ef435982d9015a0dac36480070c7a041c12a81eb06a2007406280ff23721e6c735856b025e01dc11d801a818b159c03e80e5030604bc3cd401d805e041c00e80fd0d661b24128803f07861b9471a939d0c8608e4a10815b038a306c39340c1819e057a019c04700650216009826280c30a44015c01306c5008637680892246004c77281ee800f011c1d8802b010a02dc060802f0666102c8ef814b025e275412482c703d618f40308007018a032417781c504ea078c01080cd06ba0832062c1eb0d621daa003c0610816477c0a5812f13aa08e416381eb01021ac400386ed035a0314064876a818b0bbc0f1813d031e19340628e3c80c3102c8ef814b010207ac03081ad000e00bc15782c703d6037c0f190d281bf1bb409e85ef031d018600382250816477c0a589d5049208ac91e802100c235043e380c92532089a030c63d038a09d403082ad019b01dc246833908c1030605b802b03d60ec404085ad08161ac4003803905b620b406684950d5206b47638349025e037c0608225000208aa060c1eb0d62134c34580c1130a0c5a06fc0470056021412040cd8762) (q (ReplayFast.packedGroup 6 0xb1c8698d3b008a00249b9801326ae1d040068412803f0024228844f0201002e87680028013000c87680030012004c69d80170016007408f86e6801734ec089800a803b000c05e8d3b0192004c05c801d003e0fac74d80071d19007e69d80c9002a004c05c8e99000e3a2a00ec003017a34ec0648015002602e41f98401202a3e44003c2fb000d005e66580028013000c66582c721a634ec022801309262d3c004805f2241005600190ed00060b1c8698d3b008a004c05c802f002a1b3c23b84692302126c56486752392009a00ac6ed039611dc4b99174801734ec088810f23ad002616390d30026036404a40078112004c01782d9014a27e41dc89f2800b1b9c001c01f0016002400280150006008c00382d30076004636380d6800f001c011400383d61814005802103d61814004800304a200bc0084007800e000e01f800303d61ac40028015018e0544183400783d618143588005002a008c00b8007066e054400e402383d61814005802184f600bc120401f83d61814005801f016a000c0108017004609ec13981cf005e09a2010c01f016a000c0e9800b001207ac3588005002a0b4c158803b0041008e1b5801f016a000c0e980db03d618142fe800b077a005c0ad827104f61714135401f800e02d200bc1eb077a074c00486b108fe007a008c00901f5002e00580030056000c0088013006d004600280b70006074c004801103d6005c0e780fb01660ef40ad803301b5005e00280b707210046008801303d617f45724011800a002c05b8009005e085c8ea80ed085d002e005803f0055002e00480050022004c5d1800b006d004601c800b801207ac3588005002a020c18380b3004601842938aa90412115a004c0290016001400880b703a600240f586b1002a090400b83070043142c7f24017800a002c0048011016e074c00b8241033a02ca00bc009001600140f586b1002a09a493c93df0a163fa2008c009002200840148039002d00a6005802a8043014406d401185b2002c19b800903d6001400a80131516038401a4009801600140088007004200b416c8029001211bc011402d8022002c01580388053002c0088007066e07ac1a591c300260c4c070809a8043002c008800708ea008408b802380460182010c011000a00a415587610042053a014c005002218fc0854011801600ac0f58391000a002c00a8013151600dc08181cf000a074c358803d0102001400a83070a4e074c2b182090aea4d4c038863b1ecd002e014800b200a0012005c003000a0044018800b017e005e00b8005002a4f7c1488269068e45142b8850b107220ec3ce872f1d1e2e4a005c0110062000c002802d001500c60028957007100b60028015063e0b14008802d000602d400b829304020a1c824402d8c6e1ba48b482828023000c041802d0021002e0058479024900461ac82d9000a0054009830700c20e4412080e1002100b60168b45000900b604182d9000a020401680a302ea0852016c1eb00060d6416c80610d620da4018802d000a00544d9824e8063001410490cb076a042407b401183d60aec363808d0022036a014c003000a158c00b863f002603841bc8e2d013d005e014800303d61ac40028013006200fc0638039200a005a01fc0050112004c00181eb0d6200540178075094e0954117827b06a20912018c0050052000c00980e1002a07ac16c835901060c1c12084c70e850046358823d1cf200440404029800a004c01581eb07a6008c03080b7072200dc01482090382073c00a830705b61ac4416878f007a09042b8803115fa0b9c2d585ad0192063c040812700a2140c81480fa806307ac358802b05b600141e9802300c202dc1c8871d107200541838013006e073c0148209007a09043a19321053a134c34580b300a61a1c15f82bd05be1c4c069839700620dbc0348168807b1ac4416878f0a4e4b6c44080c9076a0244173403785b6001400a8a8b03d61ac40574029800a005401583070aea127c1e9802300c202dc1c882db00262a2c0f580b3039e014c3588d572372133c014874d03220e1c1b681410736050c1bb826d0c26103c03480a68047001400a802b060e0b6c009832701c200dc011917d016500de009832706f20384002801500560c1c16d8a8b03d600d429380370ad607a440380dc806f001400980e1002a2a2c1b0802b05b6034201ac005002a0c1c358930d048100ae002801500262a2c044802f21de03b42538255047e00ac104812725ba140c1aa925304f500ce0378835203a101411c8b6925a500ae0028015049645f41574023893e0a4493c828f0aea0a9a00fc005002a10540f090d0802f001400a93df04d20a3c122829080170f3c004c20902f1001600f8215000a00241ac86b505b2005c015800b000e134c18986e3013a083a005c02b002e001400483590d6a0b64005860f00260c4c0598391061220b415283770f1e428416e820f047218dc054802300b201ac183402b801200ac00980c08057002416c80050166002435a8359000e134431784d30dca002c31c8017019e0c4c00980e104c61e5411c80590079005e1d5800980aa00140208005003e002400b802b00660224017835d09c2092a015c6b306ba002426986e5005e002c0098089015a038412a93bb0d8600ac8448643031e032c11c85b127720cb40f586db0465) (ReplayFast.packedGroup 5 0x840028503000e022400f802f0032008c36f80248067022424340318112276c18989f0805f022404340298052002a016c269090a2d02015cb8306262c5a014c08901e61214110401986b20d7449740038032000a011c5230005008629480028017001c0118021062600341b5800b004e005c13440279606310c44340218006008c006802721d20082013c013004600342f68b74804b022400982568047000c0118313000e43a400586e71996140c134836b110e079c58b40238006004c003802321d22b7c2f68ae08047000c8748003004a141c01183590d66004c66585f306822e62012c0230026002c2fe8b828047000c009802321d2002c07a40238006141c1ac86b3096e004c6658023004a0d045ce40258006332c28383590026001c25f828b172e29e40cc40238006332c04480130125007e0448013003d008604480130039007e21f89f2803b2ddc18981a680370c445874015862606a2008c00322262d7a007c6c50d8e05ca006cd3d0005001e009800321da007c0034009a1d2000a003c4c30042001c004800703360032003c003002e00bc04480bd002a003c00380270045001e001800f005e005404480bd002e001c7bd801d1a763d1c17682cb05921aa41788f7705fa004450d8a0506a200940eb89230ad615cc00d81c90345009600a8f47005e140c25d8129225a3e12008c0150022003a00ec007002a3ddc00b80e50345003e0018007002a3ddc7bd802f011202f400b8a2b13f211ec17a801d023a141c007401d800600bc00b8a2b017a11ec24b86c9002a359c7bd8d3b05da3d1c17882130d521a7435382c905960d4400e856b08f238347c0804b0b9a290a00ec003042600bc05e847b14563e2c00e85770036072403b8939029a4a94024401b803607fc097814d02de4c5c0218ed71f0a0a6c02684bb1d1204847c44007800e066c004800d8a06003409540098006066c00b802f011202f400a8009001a048c06480e5004a28ac23d832b0e2100960178025122e24d2012c19d1265001e00b802f011200540158025000e0054014402b8006001c0178089017a005400b80270053054c00b81a2804f27d44fc850513e5001e01780e51836001c28189b8800f005c0178089002a001c012c02313f1001e00b80150112039400380ab12021aa40ab82d91a160bec0a981211d2e00940b7817b03560b1400e9012804b00947108f06800f000c05e80071eb5008e4a789f4804300bc9d8401f80120de200ec02f0aea15bc51540158012004c0178480801b36b40014009805e0b1c86991810012000c0058d3b0dce044c665801c8013000c00480150dda007c88880e90766))) (q (q (ReplayFast.packedGroup 3 0x360058009000a008c00780170a06001c1898269166e2c5c1ea857103a2440c97c400b800a008c00b800d0006081c23d800b0022006400a4011800e04ec002850316de2b5c1ac817102a218ec0084019800e0dac1898b03004e074423e8839097e0752005c00d002e11ec00480050046001c00182070a062aec00e80730035000e00480030032005c0028007011200cc011802507aa13a40058007000a008c0128021003e088404481a51dca03e2005c007000a008c0128021003e088428180310776502a001c019002e0014003811f0242453c01480032332002c110847f006100a68a79199000e124c0144019800a) (ReplayFast.packedGroup 2 0x140c0018cbb174212141424003800a140c00383bf19c612145d5802c8003000c0058009000a008c0078017000e00041df800d04d2079c0028503000e15c4671932b21c611f41ad83d5097e29a2006c359000a002c00083bf00460024281932b03cd000600580050046005c003800d17062e5c56f83590001)) (q (ReplayFast.packedGroup 1 0x1c0f3802a8003005c000800b00120014011800f000e000c1348313011d000e00285030ae2000c03983d521c64be41df8631174a20fc0e84003800a) (ReplayFast.packedGroup 0 0x26001400480230002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41323 : (runProg 6 (evenMask 217) (s41323,get4 s41323 0) p41323).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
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
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [57] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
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
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6569 := (m.poolC false [30, 33] [57] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h54 h63 h64 h76 h94 h100 h103 h114 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u96 := (R u32 Z1606 32)
  have u39 := (R u103 Z1977 103)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s41323 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,Z7549,(R u1 Z4 1)⟩,⟨(R (R Z966 u67 67) u87 87),Z5099,(R (R Z966 u67 67) u87 87),(R (R Z966 u67 67) u87 87)⟩,⟨(R u52 (R u36 Z1837 36) 52),Z5715,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,⟨(R u52 (R u36 Z2680 36) 52),Z6476,(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4235,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1123 u94 94),Z5220,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u36 Z2042 36),Z5809,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u57 Z2940 57),Z6716,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4631,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1358,Z5371,Z1358,Z1358⟩,⟨Z2241,Z6002,Z2241,Z2241⟩,⟨(R u63 Z3229 63),Z6953,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R Z702 u94 94),Z4977,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u32 (R u28 Z1607 28) 32),Z5474,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨(R u103 Z2438 103),Z6245,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3530,Z7226,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3861,Z7655,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u52 (R u28 Z988 28) 52),(R Z5151 u114 114),(R u52 (R u28 Z988 28) 52),(R u52 (R u28 Z988 28) 52)⟩,⟨(R u103 Z1909 103),(R Z5738 u114 114),(R u103 Z1909 103),(R u103 Z1909 103)⟩,⟨Z2749,Z6524,Z2749,Z2749⟩⟩,⟨⟨(R u7 Z341 7),Z4307,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u32 Z1193 32),Z5275,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2105,Z5833,Z2105,Z2105⟩,⟨(R u121 Z2959 121),Z6836,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u76 Z590 76),Z4695,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u28 Z1409 28),Z5390,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R u76 Z2275 76),Z6052,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3341,Z6988,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z797 76),Z5025,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1689 65),(R Z5494 u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2503 u128 128),Z6308,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3594,Z7332,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3886,Z7773,(R u65 Z67 65)⟩,⟨Z1044,(R Z5172 u114 114),Z1044,Z1044⟩,⟨Z1953,Z5763,Z1953,Z1953⟩,⟨(R Z2821 u114 114),Z6602,(R Z2821 u114 114),(R Z2821 u114 114)⟩⟩,⟨⟨(R u65 Z428 65),Z4391,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),(R Z5299 u114 114),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2161 u46 46),(R Z5858 u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z3021 57),Z6888,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z623,Z4921,Z623,Z623⟩,⟨Z1485,Z5409,Z1485,Z1485⟩,⟨Z2328,Z6112,Z2328,Z2328⟩,⟨Z3412,Z7027,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z856 65),Z5047,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1727 36),Z5543,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u52 Z2576 52),Z6368,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3675,Z7373,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4123,Z7808,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,Z5199,Z1082,Z1082⟩,⟨Z1974,Z5789,Z1974,Z1974⟩,⟨(R u52 Z2885 52),Z6660,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨Z476,Z4555,Z476,Z476⟩,⟨(R u28 Z1299 28),Z5322,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2206,Z5956,Z2206,Z2206⟩,⟨(R u52 (R u28 Z3091 28) 52),Z6923,(R u52 (R u28 Z3091 28) 52),(R u52 (R u28 Z3091 28) 52)⟩⟩,⟨⟨Z658,Z4947,Z658,Z658⟩,⟨(R u62 Z1519 62),Z5455,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u126 Z2390 126),Z6184,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3456,Z7137,Z3456,Z3456⟩⟩,⟨⟨Z904,Z5080,Z904,Z904⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5572 u114 114),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R Z2662 u116 116),Z6422,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3738,Z7465,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3808,Z7563,(R u1 Z13 1)⟩,⟨Z971,Z5108,Z971,Z971⟩,⟨Z1879,Z5721,Z1879,Z1879⟩,⟨(R u52 Z2684 52),Z6492,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u7 Z302 7),Z4247,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1128 u94 94),Z5233,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2050,Z5818,Z2050,Z2050⟩,⟨(R u57 Z2947 57),Z6755,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z529 76),Z4643,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R Z1389 u92 92),(R Z5376 u114 114),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2245,Z6010,Z2245,Z2245⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6965,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),Z5007,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5479,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2472,Z6264,Z2472,Z2472⟩,⟨Z3545,Z7261,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,Z7663,(R u1 Z38 1)⟩,⟨Z999,Z5157,Z999,Z999⟩,⟨Z1924,Z5744,Z1924,Z1924⟩,⟨Z2764,Z6570,Z2764,Z2764⟩⟩,⟨⟨Z387,Z4335,Z387,Z387⟩,⟨Z1205,Z5281,Z1205,Z1205⟩,⟨(R u121 Z2119 121),(R Z5840 u114 114),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2963 121),Z6852,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4713,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨Z1449,Z5394,Z1449,Z1449⟩,⟨(R u76 Z2284 76),Z6070,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3355,Z7004,Z3355,Z3355⟩⟩,⟨⟨(R u1 Z817 1),Z5031,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z5499,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z6324,Z2507,Z2507⟩,⟨Z3615,Z7338,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4063,Z7779,(R u65 Z71 65)⟩,⟨Z1054,Z5176,Z1054,Z1054⟩,⟨Z1957,Z5769,Z1957,Z1957⟩,⟨(R u63 Z2830 63),Z6616,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z440,Z4405,Z440,Z440⟩,⟨(R u121 Z1270 121),Z5304,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2177,Z5869,Z2177,Z2177⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6893,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z635,(R Z4931 u114 114),Z635,Z635⟩,⟨(R Z1496 u94 94),Z5415,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2339,Z6138,Z2339,Z2339⟩,⟨Z3424,Z7059,Z3424,Z3424⟩⟩,⟨⟨Z875,Z5054,Z875,Z875⟩,⟨(R (R Z1759 u100 100) u114 114),Z5549,(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R u52 Z2620 52),Z6380,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3707,Z7388,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z261,Z4163,Z7823,Z261⟩,⟨(R Z1100 u54 54),Z5203,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u103 (R u71 Z2010 71) 103),Z5793,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨Z2908,Z6674,Z2908,Z2908⟩⟩,⟨⟨(R u76 Z480 76),Z4571,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1322,Z5330,Z1322,Z1322⟩,⟨Z2214,Z5970,Z2214,Z2214⟩,⟨(R u126 (R u121 Z3155 121) 126),Z6927,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z677 u46 46),Z4952,(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5459,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨Z2396,Z6198,Z2396,Z2396⟩,⟨Z3488,Z7148,Z3488,Z3488⟩⟩,⟨⟨(R Z914 u114 114),Z5084,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u36 Z1823 36),Z5577,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u52 Z2667 52),Z6432,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3756,Z7506,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3827,Z7601,(R u1 Z17 1)⟩,⟨Z976,Z5113,Z976,Z976⟩,⟨(R Z1897 u39 39),Z5727,(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨Z2731,Z6506,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z309 7),Z4275,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1139 7),Z5263,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2070,(R Z5823 u114 114),Z2070,Z2070⟩,⟨(R u121 Z2951 121),Z6767,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u76 Z574 76),Z4663,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1393,Z5380,Z1393,Z1393⟩,⟨(R u36 Z2253 36),Z6026,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3318,Z6974,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z719 7),Z5013,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5484,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6276,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3568,Z7273,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,Z7699,(R u1 Z42 1)⟩,⟨(R (R Z1018 u92 92) u116 116),Z5161,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨Z1937,Z5753,Z1937,Z1937⟩,⟨Z2770,Z6580,Z2770,Z2770⟩⟩,⟨⟨(R u1 Z404 1),Z4355,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),(R Z5286 u114 114),(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R u121 Z2126 121),Z5845,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6859,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z603,Z4906,Z603,Z603⟩,⟨Z1459,Z5399,Z1459,Z1459⟩,⟨Z2306,Z6082,Z2306,Z2306⟩,⟨Z3375,Z7012,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z840 65),(R Z5036 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1704 65),Z5504,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2544 121),Z6334,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3645,Z7348,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4087,Z7787,(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1070 u69 69) u87 87),(R Z5181 u114 114),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z1962,(R Z5774 u114 114),Z1962,Z1962⟩,⟨(R Z2848 u39 39),Z6634,(R Z2848 u39 39),(R Z2848 u39 39)⟩⟩,⟨⟨(R Z461 u12 12),Z4515,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1277 121),Z5310,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2186,Z5898,Z2186,Z2186⟩,⟨(R u121 Z3047 121),Z6897,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R (R Z649 u69 69) u79 79),Z4935,(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z5423,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2346,Z6152,Z2346,Z2346⟩,⟨Z3441,Z7073,Z3441,Z3441⟩⟩,⟨⟨Z884,Z5066,Z884,Z884⟩,⟨(R (R Z1764 u100 100) u114 114),Z5559,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2632,Z6390,Z2632,Z2632⟩,⟨Z3713,Z7414,Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z268,Z4195,Z7843,Z268⟩,⟨Z1105,Z5208,Z1105,Z1105⟩,⟨(R u103 (R u71 Z2018 71) 103),Z5798,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R (R Z2926 u116 116) u128 128),Z6688,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z484,Z4591,Z484,Z484⟩,⟨(R (R Z1340 u92 92) u94 94),Z5336,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2224,Z5980,Z2224,Z2224⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6937,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z682,Z4964,Z682,Z682⟩,⟨(R u63 Z1566 63),Z5465,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u63 Z2407 63),Z6212,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3501,Z7164,Z3501,Z3501⟩⟩,⟨⟨Z940,Z5091,Z940,Z940⟩,⟨(R u36 Z1827 36),Z5582,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u52 Z2671 52),Z6448,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3762,Z7518,Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,Z7626,(R u65 Z23 65)⟩,⟨Z982,Z5146,Z982,Z982⟩,⟨Z1902,(R Z5732 u114 114),Z1902,Z1902⟩,⟨(R (R Z2741 u54 54) u61 61),Z6516,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),Z4295,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),(R Z5271 u114 114),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z5828,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),Z6811,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4679 u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z5385,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2269,Z6040,Z2269,Z2269⟩,⟨Z3325,Z6978,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z725 7),Z5017,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1668 1),Z5489,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2491,Z6292,Z2491,Z2491⟩,⟨Z3586,Z7299,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,Z7769,(R u65 Z63 65)⟩,⟨Z1023,(R Z5166 u114 114),Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),Z5758,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2807 126),Z6588,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4379,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R Z5292 u114 114),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2145,(R Z5853 u114 114),Z2145,Z2145⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6882,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z615,Z4914,Z615,Z615⟩,⟨(R Z1470 u61 61),(R Z5404 u114 114),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6092,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3384,Z7022,Z3384,Z3384⟩⟩,⟨⟨(R u65 Z849 65),(R Z5042 u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1720,Z5537,Z1720,Z1720⟩,⟨(R u121 Z2551 121),Z6356,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3668,Z7365,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4103,Z7795,(R Z162 u12 12)⟩,⟨(R (R Z1075 u69 69) u87 87),Z5190,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z1969,Z5781,Z1969,Z1969⟩,⟨(R u103 Z2863 103),Z6650,(R u103 Z2863 103),(R u103 Z2863 103)⟩⟩,⟨⟨(R u76 Z469 76),Z4535,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1288,Z5318,Z1288,Z1288⟩,⟨Z2194,Z5930,Z2194,Z2194⟩,⟨(R u121 Z3060 121),Z6911,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z653,Z4942,Z653,Z653⟩,⟨(R u62 (R u32 Z1513 32) 62),Z5427,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R u126 Z2382 126),Z6172,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3447,Z7092,Z3447,Z3447⟩⟩,⟨⟨Z892,Z5073,Z892,Z892⟩,⟨(R u103 Z1802 103),Z5563,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2658,Z6408,Z2658,Z2658⟩,⟨Z3722,Z7440,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z291,Z4223,Z291,Z291⟩,⟨Z1112,Z5215,Z1112,Z1112⟩,⟨(R u103 (R u71 Z2023 71) 103),(R Z5803 u114 114),(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u57 Z2933 57),Z6706,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z493,Z4611,Z493,Z493⟩,⟨(R u28 Z1347 28),Z5366,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2237,Z5988,Z2237,Z2237⟩,⟨(R u126 Z3205 126),Z6941,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z689,Z4971,Z689,Z689⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),Z5469,(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R Z2423 u39 39),Z6232,(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3519,Z7207,Z3519,Z3519⟩⟩,⟨⟨Z947,Z5095,Z947,Z947⟩,⟨(R u52 (R u36 Z1832 36) 52),(R Z5711 u114 114),(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨(R u52 (R u36 Z2676 36) 52),Z6462,(R u52 (R u36 Z2676 36) 52),(R u52 (R u36 Z2676 36) 52)⟩,⟨Z3778,Z7536,Z3778,Z3778⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,Z7553,(R u1 Z5 1)⟩,⟨(R (R Z968 u67 67) u87 87),Z5100,(R (R Z968 u67 67) u87 87),(R (R Z968 u67 67) u87 87)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z5717,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,⟨(R u52 Z2681 52),Z6478,(R u52 Z2681 52),(R u52 Z2681 52)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4239,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1124 u94 94),Z5227,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2044,Z5812,Z2044,Z2044⟩,⟨(R u57 Z2941 57),Z6719,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z519,Z4633,Z519,Z519⟩,⟨Z1378,Z5373,Z1378,Z1378⟩,⟨Z2242,Z6004,Z2242,Z2242⟩,⟨(R u63 Z3230 63),Z6954,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R Z703 u94 94),Z5003,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u32 Z1608 32),(R Z5475 u114 114),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6248,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,⟨Z3531,Z7244,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z7656,Z35⟩,⟨(R u52 Z989 52),Z5152,(R u52 Z989 52),(R u52 Z989 52)⟩,⟨(R u103 Z1911 103),(R Z5739 u114 114),(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨Z2755,Z6529,Z2755,Z2755⟩⟩,⟨⟨(R u7 Z342 7),Z4315,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u32 Z1196 32),Z5277,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 Z2112 121),Z5835,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2960 121),Z6848,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z4699,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5391 u114 114),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨(R u76 Z2278 76),Z6056,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3351,Z7001,Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),Z5027,(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R u65 Z1692 65),(R Z5495 u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2504 u128 128),Z6316,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3595,Z7334,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4051,Z7775,(R u65 Z68 65)⟩,⟨Z1046,Z5173,Z1046,Z1046⟩,⟨Z1954,Z5764,Z1954,Z1954⟩,⟨Z2825,Z6606,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z430 65),Z4393,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1254 57),(R Z5300 u114 114),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2162 u46 46),(R Z5860 u114 114),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u57 Z3022 57),Z6889,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z625,Z4923,Z625,Z625⟩,⟨Z1487,Z5410,Z1487,Z1487⟩,⟨Z2330,Z6124,Z2330,Z2330⟩,⟨Z3413,Z7028,Z3413,Z3413⟩⟩,⟨⟨Z859,Z5049,Z859,Z859⟩,⟨Z1729,(R Z5545 u114 114),Z1729,Z1729⟩,⟨(R Z2585 u54 54),Z6370,(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3677,Z7383,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4127,Z7809,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1088,Z5200,Z1088,Z1088⟩,⟨Z1975,(R Z5790 u114 114),Z1975,Z1975⟩,⟨Z2888,Z6661,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z477 76),Z4559,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u28 Z1300 28),Z5323,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2207,Z5960,Z2207,Z2207⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z6924,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨Z663,Z4948,Z663,Z663⟩,⟨(R u62 Z1520 62),Z5456,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u126 Z2391 126),Z6188,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3458,Z7141,Z3458,Z3458⟩⟩,⟨⟨Z907,Z5081,Z907,Z907⟩,⟨(R u36 Z1819 36),(R Z5573 u114 114),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2663 u116 116),Z6424,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3739,Z7480,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3809,Z7584,(R u1 Z14 1)⟩,⟨(R u28 Z972 28),(R Z5109 u114 114),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1888,Z5723,Z1888,Z1888⟩,⟨(R u52 (R u36 Z2685 36) 52),Z6497,(R u52 (R u36 Z2685 36) 52),(R u52 (R u36 Z2685 36) 52)⟩⟩,⟨⟨(R u7 Z304 7),Z4255,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),Z5260,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u103 Z2058 103),Z5819,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6757,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z535,(R Z4651 u114 114),Z535,Z535⟩,⟨(R Z1390 u92 92),Z5377,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u36 Z2247 36),Z6012,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6968,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z713 7),Z5008,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u32 Z1614 32),Z5481,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6268,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3546,Z7262,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,Z7675,(R u1 Z39 1)⟩,⟨Z1002,Z5158,Z1002,Z1002⟩,⟨Z1925,Z5745,Z1925,Z1925⟩,⟨Z2766,Z6572,Z2766,Z2766⟩⟩,⟨⟨(R u1 Z389 1),Z4339,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1221,Z5282,Z1221,Z1221⟩,⟨(R u121 Z2121 121),(R Z5841 u114 114),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2964 121),Z6855,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z4715,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1450,Z5395,Z1450,Z1450⟩,⟨(R u76 Z2287 76),Z6074,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3357,Z7005,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z823 1),Z5032,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1700 65),Z5500,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),Z6328,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3619,Z7339,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z87,Z4067,Z7781,Z87⟩,⟨Z1056,(R Z5178 u114 114),Z1056,Z1056⟩,⟨Z1959,Z5770,Z1959,Z1959⟩,⟨(R u63 Z2834 63),Z6626,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨Z450,Z4407,Z450,Z450⟩,⟨(R u121 Z1271 121),Z5305,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2180,Z5874,Z2180,Z2180⟩,⟨(R u57 Z3032 57),Z6894,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z644,Z4932,Z644,Z644⟩,⟨(R Z1497 u94 94),Z5420,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2342,Z6144,Z2342,Z2342⟩,⟨Z3425,Z7060,Z3425,Z3425⟩⟩,⟨⟨Z877,Z5057,Z877,Z877⟩,⟨(R Z1760 u100 100),Z5551,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u52 Z2623 52),Z6382,(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3708,Z7389,Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z263,Z4175,Z7831,Z263⟩,⟨(R Z1101 u54 54),Z5204,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u103 (R u71 Z2012 71) 103),Z5794,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨Z2914,Z6676,Z2914,Z2914⟩⟩,⟨⟨(R u76 Z481 76),Z4573,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5332,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨Z2217,Z5972,Z2217,Z2217⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6929,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z678 u46 46),Z4956,(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5460,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨Z2401,Z6200,Z2401,Z2401⟩,⟨Z3489,Z7158,Z3489,Z3489⟩⟩,⟨⟨(R Z915 u114 114),Z5085,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z5578,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u52 Z2668 52),Z6436,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3758,Z7507,Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,Z7602,(R u1 Z18 1)⟩,⟨(R u28 Z978 28),Z5138,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u103 Z1898 103),Z5728,(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨Z2735,Z6508,Z2735,Z2735⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z4279,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u7 Z1141 7),Z5264,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2082 u72 72) u100 100),(R Z5824 u114 114),(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,⟨(R u121 Z2952 121),Z6773,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u76 Z576 76),Z4665,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z5382,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2254,Z6028,Z2254,Z2254⟩,⟨Z3319,Z6975,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z720 7),Z5014,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5485,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨Z2485,Z6278,Z2485,Z2485⟩,⟨Z3569,Z7283,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3879,Z7701,(R u1 Z43 1)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5162,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5754,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2771,Z6581,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z405 1),Z4359,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),Z5288,(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,⟨(R u121 Z2128 121),Z5847,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6864,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z605,Z4911,Z605,Z605⟩,⟨Z1461,Z5400,Z1461,Z1461⟩,⟨Z2310,Z6084,Z2310,Z2310⟩,⟨Z3376,Z7016,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z843 65),Z5038,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,Z5506,Z1706,Z1706⟩,⟨(R u121 Z2547 121),Z6340,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3649,Z7350,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4091,Z7788,(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1072 u69 69) u87 87),Z5184,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1963,(R Z5775 u114 114),Z1963,Z1963⟩,⟨Z2852,Z6636,Z2852,Z2852⟩⟩,⟨⟨(R Z462 u12 12),Z4523,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1279 121),Z5313,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2187,Z5906,Z2187,Z2187⟩,⟨(R u121 Z3048 121),Z6898,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z650 u69 69),Z4937,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R u62 Z1507 62),Z5424,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2347,Z6154,Z2347,Z2347⟩,⟨Z3443,Z7074,Z3443,Z3443⟩⟩,⟨⟨Z885,(R Z5067 u114 114),Z885,Z885⟩,⟨Z1765,(R Z5560 u114 114),Z1765,Z1765⟩,⟨Z2651,Z6392,Z2651,Z2651⟩,⟨Z3716,Z7422,Z3716,Z3716⟩⟩⟩,⟨⟨⟨Z269,Z4199,Z7845,Z269⟩,⟨Z1106,Z5212,Z1106,Z1106⟩,⟨(R u103 (R u71 Z2019 71) 103),Z5799,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R Z2928 u128 128),Z6690,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z485,Z4595,Z485,Z485⟩,⟨Z1341,Z5338,Z1341,Z1341⟩,⟨Z2230,Z5982,Z2230,Z2230⟩,⟨(R u126 Z3197 126),Z6938,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z683,Z4968,Z683,Z683⟩,⟨(R u63 Z1568 63),Z5466,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R u63 Z2411 63),Z6216,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3503,Z7173,Z3503,Z3503⟩⟩,⟨⟨Z942,Z5092,Z942,Z942⟩,⟨(R u52 (R u36 Z1828 36) 52),Z5584,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u52 (R u36 Z2672 36) 52),Z6452,(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩,⟨Z3763,Z7531,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3837,Z7631,(R u65 Z31 65)⟩,⟨(R u52 Z983 52),Z5148,(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1903,Z5733,Z1903,Z1903⟩,⟨(R (R Z2743 u54 54) u61 61),Z6518,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4299,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1148 7),Z5272,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2091 57),Z5829,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2956 121),Z6813,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4683 u114 114),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u32 (R u28 Z1401 28) 32),Z5386,(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2271,Z6044,Z2271,Z2271⟩,⟨Z3326,Z6979,Z3326,Z3326⟩⟩,⟨⟨Z758,Z5018,Z758,Z758⟩,⟨(R u1 Z1672 1),Z5490,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2495,Z6294,Z2495,Z2495⟩,⟨Z3589,Z7300,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,Z7770,(R u65 Z64 65)⟩,⟨Z1025,Z5167,Z1025,Z1025⟩,⟨(R (R Z1950 u46 46) u54 54),Z5759,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u126 Z2812 126),Z6589,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4383,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),Z5294,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2151,(R Z5854 u114 114),Z2151,Z2151⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6884,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z618,(R Z4915 u114 114),Z618,Z618⟩,⟨(R Z1471 u61 61),(R Z5405 u114 114),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6100,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3385,Z7023,Z3385,Z3385⟩⟩,⟨⟨(R u65 Z851 65),(R Z5043 u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1723 36),Z5538,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R Z2556 u114 114),Z6358,(R Z2556 u114 114),(R Z2556 u114 114)⟩,⟨Z3671,Z7366,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4107,Z7798,(R u76 Z181 76)⟩,⟨Z1076,Z5193,Z1076,Z1076⟩,⟨Z1971,Z5783,Z1971,Z1971⟩,⟨(R (R Z2873 u87 87) u127 127),Z6652,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩⟩,⟨⟨(R u76 Z470 76),Z4539,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1289 28),Z5319,(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2196,Z5942,Z2196,Z2196⟩,⟨(R Z3069 u127 127),Z6916,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z654,Z4944,Z654,Z654⟩,⟨(R u62 (R u32 Z1515 32) 62),Z5428,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨(R u126 Z2384 126),Z6176,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3451,Z7098,Z3451,Z3451⟩⟩,⟨⟨Z895,Z5077,Z895,Z895⟩,⟨(R u103 Z1803 103),Z5564,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2659,Z6414,Z2659,Z2659⟩,⟨Z3733,Z7453,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z292,Z4227,Z292,Z292⟩,⟨Z1114,(R Z5216 u114 114),Z1114,Z1114⟩,⟨(R u103 Z2024 103),(R Z5804 u114 114),(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z2935 57),Z6708,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z514 u12 12),Z4615,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u28 Z1349 28),(R Z5367 u114 114),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2238,Z5993,Z2238,Z2238⟩,⟨(R u126 Z3207 126),Z6943,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z693,Z4972,Z693,Z693⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),Z5470,(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u96 96) u127 127)⟩,⟨Z2428,Z6236,Z2428,Z2428⟩,⟨Z3524,Z7218,Z3524,Z3524⟩⟩,⟨⟨Z952,(R Z5096 u114 114),Z952,Z952⟩,⟨(R u36 Z1833 36),Z5712,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u52 Z2677 52),Z6466,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3780,Z7539,Z3780,Z3780⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3805,Z7557,(R u1 Z6 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z5106,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1871,Z5718,Z1871,Z1871⟩,⟨(R u52 (R u36 Z2682 36) 52),Z6480,(R u52 (R u36 Z2682 36) 52),(R u52 (R u36 Z2682 36) 52)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4243,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1126 u94 94),Z5228,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u36 Z2047 36),Z5814,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u57 Z2945 57),Z6732,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z522 76),Z4635,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1384,Z5374,Z1384,Z1384⟩,⟨Z2243,Z6006,Z2243,Z2243⟩,⟨(R u63 Z3231 63),Z6955,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z704 u94 94),Z5005,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u32 Z1609 32),Z5476,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2461,Z6252,Z2461,Z2461⟩,⟨Z3533,Z7257,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,Z7657,(R u1 Z36 1)⟩,⟨(R u52 (R u28 Z990 28) 52),Z5154,(R u52 (R u28 Z990 28) 52),(R u52 (R u28 Z990 28) 52)⟩,⟨Z1914,(R Z5740 u114 114),Z1914,Z1914⟩,⟨Z2758,Z6532,Z2758,Z2758⟩⟩,⟨⟨(R u7 Z343 7),Z4327,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u32 Z1197 32),Z5278,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2115 121),(R Z5838 u114 114),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2961 121),Z6849,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z594 76),Z4703,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u28 (R Z1418 u12 12) 28),Z5392,(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨Z2280,Z6060,Z2280,Z2280⟩,⟨Z3352,Z7002,Z3352,Z3352⟩⟩,⟨⟨Z811,Z5029,Z811,Z811⟩,⟨(R u65 Z1694 65),(R Z5496 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2505 u128 128),Z6318,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3596,Z7335,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4055,Z7777,(R u65 Z69 65)⟩,⟨Z1047,Z5174,Z1047,Z1047⟩,⟨Z1955,Z5766,Z1955,Z1955⟩,⟨Z2826,Z6610,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z431 65),(R Z4399 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),(R Z5301 u114 114),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2164,Z5864,Z2164,Z2164⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6890,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z631,Z4926,Z631,Z631⟩,⟨Z1490,Z5412,Z1490,Z1490⟩,⟨Z2334,Z6126,Z2334,Z2334⟩,⟨Z3415,Z7035,Z3415,Z3415⟩⟩,⟨⟨Z864,Z5051,Z864,Z864⟩,⟨Z1743,Z5547,Z1743,Z1743⟩,⟨Z2613,Z6374,Z2613,Z2613⟩,⟨Z3679,Z7384,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4131,Z7811,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1097,Z5201,Z1097,Z1097⟩,⟨Z1976,Z5791,Z1976,Z1976⟩,⟨(R u52 Z2897 52),Z6664,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u76 Z478 76),Z4563,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u28 Z1302 28),Z5324,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2210,Z5964,Z2210,Z2210⟩,⟨(R (R Z3120 u92 92) u128 128),Z6925,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R Z675 u46 46),Z4949,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1553,Z5457,Z1553,Z1553⟩,⟨(R u126 Z2393 126),Z6192,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3470,Z7142,Z3470,Z3470⟩⟩,⟨⟨(R Z912 u114 114),(R Z5082 u114 114),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨(R u52 (R u36 Z1821 36) 52),(R Z5574 u114 114),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R Z2664 u116 116),Z6428,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3741,Z7487,Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,Z7597,(R u1 Z15 1)⟩,⟨Z973,Z5111,Z973,Z973⟩,⟨(R Z1893 u39 39),Z5725,(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R u52 (R u36 Z2686 36) 52),Z6500,(R u52 (R u36 Z2686 36) 52),(R u52 (R u36 Z2686 36) 52)⟩⟩,⟨⟨(R u7 Z307 7),Z4259,(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u7 Z1135 7),Z5261,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u103 Z2059 103),Z5820,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R u121 Z2949 121),Z6759,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4655,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R Z1391 u92 92),Z5378,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2248,Z6014,Z2248,Z2248⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6970,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z714 7),Z5009,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u32 (R u28 Z1617 28) 32),(R Z5482 u114 114),(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6269,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3563,Z7264,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,Z7679,(R u1 Z40 1)⟩,⟨Z1008,(R Z5159 u114 114),Z1008,Z1008⟩,⟨Z1928,Z5748,Z1928,Z1928⟩,⟨Z2767,Z6576,Z2767,Z2767⟩⟩,⟨⟨(R u1 Z392 1),Z4343,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1229 u72 72) u87 87) u96 96),Z5283,(R (R (R Z1229 u72 72) u87 87) u96 96),(R (R (R Z1229 u72 72) u87 87) u96 96)⟩,⟨(R u121 Z2123 121),Z5843,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2965,Z6856,Z2965,Z2965⟩⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z4723,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨Z1455,(R Z5397 u114 114),Z1455,Z1455⟩,⟨(R Z2289 u100 100),Z6076,(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3372,Z7006,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z828 1),Z5033,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1701 65),Z5501,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2512 57),Z6330,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,Z7340,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4079,Z7782,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1058,(R Z5179 u114 114),Z1058,Z1058⟩,⟨Z1960,Z5771,Z1960,Z1960⟩,⟨(R u63 Z2836 63),Z6628,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z457,Z4411,Z457,Z457⟩,⟨(R u121 Z1274 121),Z5307,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2183,Z5878,Z2183,Z2183⟩,⟨(R u57 Z3034 57),Z6895,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z646 u69 69) u79 79),Z4933,(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R Z1498 u94 94),Z5421,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2344,Z6148,Z2344,Z2344⟩,⟨Z3427,Z7061,Z3427,Z3427⟩⟩,⟨⟨Z879,Z5064,Z879,Z879⟩,⟨(R (R Z1761 u100 100) u114 114),Z5552,(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2626,Z6384,Z2626,Z2626⟩,⟨Z3710,Z7396,Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z265,Z4183,Z7833,Z265⟩,⟨(R Z1102 u54 54),Z5205,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u103 (R u71 Z2013 71) 103),(R Z5796 u114 114),(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨Z2920,Z6680,Z2920,Z2920⟩⟩,⟨⟨(R u76 Z482 76),Z4575,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1337 u92 92) u94 94),Z5333,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨Z2220,Z5974,Z2220,Z2220⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6931,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z679,(R Z4960 u114 114),Z679,Z679⟩,⟨(R u63 (R u32 Z1562 32) 63),Z5462,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,⟨Z2402,Z6202,Z2402,Z2402⟩,⟨Z3495,Z7160,Z3495,Z3495⟩⟩,⟨⟨(R Z916 u114 114),Z5086,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u36 Z1825 36),Z5579,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u52 (R u36 Z2669 36) 52),Z6440,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩,⟨Z3759,Z7508,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,Z7613,(R u65 Z21 65)⟩,⟨(R u52 (R u28 Z979 28) 52),(R Z5142 u114 114),(R u52 (R u28 Z979 28) 52),(R u52 (R u28 Z979 28) 52)⟩,⟨(R u103 Z1899 103),Z5729,(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨Z2738,Z6512,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z335 7),Z4283,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z5266,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R Z5825 u114 114),Z2083,Z2083⟩,⟨(R u121 Z2953 121),Z6807,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u76 Z577 76),Z4667,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u28 Z1396 28),Z5383,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u36 Z2256 36),Z6032,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3321,Z6976,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z722 7),(R Z5015 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,Z5486,Z1659,Z1659⟩,⟨Z2487,Z6281,Z2487,Z2487⟩,⟨Z3570,Z7295,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3880,Z7708,(R u1 Z44 1)⟩,⟨(R (R Z1021 u92 92) u116 116),Z5163,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨(R Z1946 u46 46),(R Z5755 u114 114),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u126 Z2800 126),Z6584,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4363,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1234 u72 72) u96 96),Z5289,(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,⟨Z2131,Z5848,Z2131,Z2131⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6865,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z606,Z4912,Z606,Z606⟩,⟨Z1464,Z5401,Z1464,Z1464⟩,⟨Z2313,Z6086,Z2313,Z2313⟩,⟨Z3378,Z7019,Z3378,Z3378⟩⟩,⟨⟨(R u65 Z845 65),Z5039,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,Z5534,Z1712,Z1712⟩,⟨(R u121 Z2548 121),Z6348,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3651,Z7362,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,Z4095,Z7791,Z141⟩,⟨(R (R Z1073 u69 69) u87 87),Z5185,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z1966,(R Z5776 u114 114),Z1966,Z1966⟩,⟨(R u103 Z2854 103),Z6638,(R u103 Z2854 103),(R u103 Z2854 103)⟩⟩,⟨⟨(R Z464 u12 12),Z4527,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u121 Z1280 121),Z5316,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2188,Z5918,Z2188,Z2188⟩,⟨(R u121 Z3058 121),Z6900,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z651 u69 69) u79 79),Z4938,(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R u62 Z1509 62),(R Z5425 u114 114),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2377 126),Z6166,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3445,Z7075,Z3445,Z3445⟩⟩,⟨⟨Z888,Z5069,Z888,Z888⟩,⟨(R u36 Z1773 36),Z5561,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2655,Z6400,Z2655,Z2655⟩,⟨Z3718,Z7425,Z3718,Z3718⟩⟩⟩,⟨⟨⟨Z270,Z4211,Z7847,Z270⟩,⟨Z1108,Z5213,Z1108,Z1108⟩,⟨(R u103 (R u71 Z2021 71) 103),Z5800,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R (R Z2929 u116 116) u128 128),Z6692,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z486,Z4603,Z486,Z486⟩,⟨(R u28 Z1343 28),Z5363,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2235,Z5984,Z2235,Z2235⟩,⟨(R u126 Z3198 126),Z6939,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z685,Z4969,Z685,Z685⟩,⟨(R u63 Z1569 63),(R Z5467 u114 114),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u63 Z2413 63),Z6218,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3505,Z7179,Z3505,Z3505⟩⟩,⟨⟨Z943,Z5093,Z943,Z943⟩,⟨(R u52 (R u36 Z1830 36) 52),Z5708,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R u52 (R u36 Z2674 36) 52),Z6457,(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩,⟨Z3775,Z7534,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3840,Z7639,(R u65 Z32 65)⟩,⟨(R u28 Z984 28),Z5149,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1905,Z5734,Z1905,Z1905⟩,⟨(R (R Z2744 u54 54) u61 61),Z6520,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z339 7),Z4303,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1149 7),Z5273,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2093 57),Z5830,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2957 121),Z6823,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z585 76),(R Z4685 u114 114),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z5387,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨(R u76 Z2272 76),Z6046,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3331,Z6981,Z3331,Z3331⟩⟩,⟨⟨(R u32 Z774 32),Z5019,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u1 Z1677 1),Z5491,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2498,Z6300,Z2498,Z2498⟩,⟨Z3591,Z7302,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3884,Z7771,(R u65 Z65 65)⟩,⟨Z1032,Z5168,Z1032,Z1032⟩,⟨Z1951,Z5761,Z1951,Z1951⟩,⟨(R u126 Z2813 126),Z6592,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4387,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1244 57),Z5296,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2157 u46 46),(R Z5855 u114 114),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3018,Z6886,Z3018,Z3018⟩⟩,⟨⟨Z620,Z4918,Z620,Z620⟩,⟨(R Z1472 u61 61),(R Z5406 u114 114),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6108,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3386,Z7024,Z3386,Z3386⟩⟩,⟨⟨(R u65 Z853 65),(R Z5044 u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1724 36),Z5540,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u52 Z2563 52),Z6360,(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3672,Z7367,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z4111,Z7799,(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1077,Z5197,Z1077,Z1077⟩,⟨Z1972,Z5784,Z1972,Z1972⟩,⟨Z2878,Z6656,Z2878,Z2878⟩⟩,⟨⟨Z472,Z4543,Z472,Z472⟩,⟨(R u28 Z1290 28),Z5320,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2198,Z5950,Z2198,Z2198⟩,⟨Z3071,Z6919,Z3071,Z3071⟩⟩,⟨⟨Z655,Z4945,Z655,Z655⟩,⟨(R u62 (R u32 Z1516 32) 62),Z5429,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R u126 Z2386 126),Z6178,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3452,Z7112,Z3452,Z3452⟩⟩,⟨⟨Z901,Z5078,Z901,Z901⟩,⟨Z1805,(R Z5566 u114 114),Z1805,Z1805⟩,⟨(R Z2660 u116 116),Z6416,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3735,Z7457,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z293,(R Z4231 u114 114),Z293,Z293⟩,⟨Z1118,Z5218,Z1118,Z1118⟩,⟨Z2030,(R Z5805 u114 114),Z2030,Z2030⟩,⟨(R u57 Z2936 57),Z6713,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z515 u12 12),Z4623,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u28 Z1350 28),Z5368,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2239,Z5996,Z2239,Z2239⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6947,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z696,(R Z4973 u114 114),Z696,Z696⟩,⟨(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),Z5471,(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127),(R (R (R (R Z1604 u79 79) u87 87) u96 96) u127 127)⟩,⟨(R u103 Z2429 103),Z6240,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3527,Z7223,Z3527,Z3527⟩⟩,⟨⟨Z958,Z5097,Z958,Z958⟩,⟨(R u52 (R u36 Z1834 36) 52),Z5713,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨(R u52 (R u36 Z2678 36) 52),Z6468,(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩,⟨Z3782,Z7541,Z3782,Z3782⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3806,Z7558,(R u1 Z12 1)⟩,⟨Z970,Z5107,Z970,Z970⟩,⟨Z1876,(R Z5719 u114 114),Z1876,Z1876⟩,⟨(R u52 (R u36 Z2683 36) 52),Z6484,(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨(R Z298 u69 69),Z4245,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1127 u94 94),Z5231,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u36 Z2048 36),(R Z5817 u114 114),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u57 Z2946 57),Z6733,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z523 76),Z4639,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R Z1388 u92 92),Z5375,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u36 Z2244 36),Z6008,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6962,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R Z5006 u114 114),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z5477,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨Z2463,Z6260,Z2463,Z2463⟩,⟨Z3534,Z7258,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,Z7659,(R u1 Z37 1)⟩,⟨Z997,Z5155,Z997,Z997⟩,⟨(R Z1922 u69 69),(R Z5741 u114 114),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2761,Z6569,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z344 7),Z4331,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u32 Z1200 32),(R Z5279 u114 114),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2117 121),(R Z5839 u114 114),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2962 121),Z6851,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z4711,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨Z1447,Z5393,Z1447,Z1447⟩,⟨(R u76 Z2281 76),Z6068,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3353,Z7003,Z3353,Z3353⟩⟩,⟨⟨(R u1 Z814 1),(R Z5030 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),(R Z5497 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2506 u128 128),Z6322,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3613,Z7337,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4059,Z7778,(R u65 Z70 65)⟩,⟨Z1049,Z5175,Z1049,Z1049⟩,⟨Z1956,(R Z5768 u114 114),Z1956,Z1956⟩,⟨(R u63 Z2827 63),Z6614,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z436,Z4403,Z436,Z436⟩,⟨(R u121 Z1268 121),Z5303,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2171,Z5866,Z2171,Z2171⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6892,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z632,Z4927,Z632,Z632⟩,⟨(R Z1495 u94 94),Z5413,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2336,Z6136,Z2336,Z2336⟩,⟨Z3422,Z7044,Z3422,Z3422⟩⟩,⟨⟨Z873,Z5052,Z873,Z873⟩,⟨Z1756,Z5548,Z1756,Z1756⟩,⟨(R u52 Z2619 52),Z6376,(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3701,Z7385,Z3701,Z3701⟩⟩⟩,⟨⟨⟨Z247,Z4135,Z7816,Z247⟩,⟨(R Z1098 u54 54),(R Z5202 u114 114),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u103 (R u71 Z2007 71) 103),Z5792,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R (R Z2902 u54 54) u64 64),Z6672,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4567 u114 114),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1313,Z5325,Z1313,Z1313⟩,⟨Z2212,Z5968,Z2212,Z2212⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),Z6926,(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R Z676 u46 46),Z4950,(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u32 Z1554 32),(R Z5458 u114 114),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u126 Z2394 126),Z6197,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3472,Z7147,Z3472,Z3472⟩⟩,⟨⟨(R Z913 u114 114),Z5083,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u36 Z1822 36),(R Z5575 u114 114),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2665,Z6430,Z2665,Z2665⟩,⟨Z3754,Z7503,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,Z7598,(R u1 Z16 1)⟩,⟨(R u28 Z975 28),Z5112,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R Z1894 u39 39),(R Z5726 u114 114),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨Z2719,Z6502,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z308 7),Z4271,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),(R Z5262 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u103 Z2064 103),Z5821,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u121 Z2950 121),Z6764,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u76 Z573 76),Z4659,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1392 u92 92),Z5379,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u36 Z2250 36),Z6020,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3317,Z6973,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z716 7),Z5010,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z5483,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6272,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3566,Z7267,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,Z7686,(R u1 Z41 1)⟩,⟨(R Z1017 u92 92),Z5160,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z1931,Z5750,Z1931,Z1931⟩,⟨Z2769,Z6577,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z398 1),(R Z4347 u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1231 u72 72) u87 87),Z5285,(R (R Z1231 u72 72) u87 87),(R (R Z1231 u72 72) u87 87)⟩,⟨(R u121 Z2125 121),Z5844,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6858,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z599,Z4905,Z599,Z599⟩,⟨Z1458,Z5398,Z1458,Z1458⟩,⟨Z2295,Z6080,Z2295,Z2295⟩,⟨Z3373,Z7010,Z3373,Z3373⟩⟩,⟨⟨(R u1 Z830 1),Z5034,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1703 65),Z5503,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2518 57),Z6332,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,Z7342,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4083,Z7784,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1067,(R Z5180 u114 114),Z1067,Z1067⟩,⟨Z1961,Z5772,Z1961,Z1961⟩,⟨(R u63 Z2840 63),Z6632,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z459,Z4415,Z459,Z459⟩,⟨(R u121 Z1276 121),Z5308,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2185,Z5890,Z2185,Z2185⟩,⟨(R u121 Z3046 121),Z6896,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),Z4934,(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1499,Z5422,Z1499,Z1499⟩,⟨Z2345,Z6150,Z2345,Z2345⟩,⟨Z3428,Z7063,Z3428,Z3428⟩⟩,⟨⟨Z882,Z5065,Z882,Z882⟩,⟨(R (R Z1762 u100 100) u114 114),Z5557,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2631,Z6386,Z2631,Z2631⟩,⟨Z3712,Z7399,Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z267,Z4191,Z7834,Z267⟩,⟨Z1103,Z5206,Z1103,Z1103⟩,⟨(R u103 (R u71 Z2016 71) 103),Z5797,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R (R Z2925 u116 116) u128 128),Z6686,(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨Z483,Z4583,Z483,Z483⟩,⟨(R Z1339 u94 94),(R Z5334 u114 114),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2223,Z5976,Z2223,Z2223⟩,⟨(R u62 Z3190 62),Z6934,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z680,Z4962,Z680,Z680⟩,⟨(R u63 (R u32 Z1563 32) 63),Z5464,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R u63 Z2404 63),Z6208,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3498,Z7163,Z3498,Z3498⟩⟩,⟨⟨Z938,Z5088,Z938,Z938⟩,⟨(R u52 (R u36 Z1826 36) 52),Z5581,(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R u52 Z2670 52),Z6446,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3760,Z7509,Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,Z7615,(R u65 Z22 65)⟩,⟨(R u28 Z981 28),Z5145,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u103 Z1900 103),Z5730,(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6514,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4291 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),Z5270,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),(R Z5826 u114 114),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2954 121),Z6809,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4675 u114 114),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u28 Z1398 28),(R Z5384 u114 114),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u36 Z2259 36),Z6036,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3322,Z6977,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z723 7),Z5016,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),(R Z5488 u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2489,Z6284,Z2489,Z2489⟩,⟨Z3585,Z7298,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,Z7723,(R u65 Z62 65)⟩,⟨(R (R Z1022 u92 92) u116 116),Z5165,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5757,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2806 126),Z6585,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4377,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z5290,Z1235,Z1235⟩,⟨Z2136,Z5850,Z2136,Z2136⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6874,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z609,Z4913,Z609,Z609⟩,⟨(R Z1469 u61 61),(R Z5403 u114 114),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6088,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3382,Z7021,Z3382,Z3382⟩⟩,⟨⟨(R u65 Z847 65),Z5040,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1714 36),(R Z5536 u114 114),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u121 Z2550 121),Z6352,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3663,Z7364,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4099 u114 114),Z7793,(R u36 Z160 36)⟩,⟨(R Z1074 u69 69),Z5188,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1968,(R Z5777 u114 114),Z1968,Z1968⟩,⟨(R u103 Z2857 103),Z6644,(R u103 Z2857 103),(R u103 Z2857 103)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4531 u114 114),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1282,Z5317,Z1282,Z1282⟩,⟨Z2189,Z5926,Z2189,Z2189⟩,⟨(R u121 Z3059 121),Z6908,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z652,Z4941,Z652,Z652⟩,⟨(R u62 Z1510 62),Z5426,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2380 126),Z6168,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3446,Z7077,Z3446,Z3446⟩⟩,⟨⟨Z891,Z5071,Z891,Z891⟩,⟨(R Z1791 u39 39),Z5562,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2656,Z6404,Z2656,Z2656⟩,⟨Z3719,Z7428,Z3719,Z3719⟩⟩⟩,⟨⟨⟨Z290,Z4215,Z290,Z290⟩,⟨Z1109,Z5214,Z1109,Z1109⟩,⟨(R u103 (R u71 Z2022 71) 103),(R Z5802 u114 114),(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R (R Z2930 u116 116) u128 128),Z6698,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨Z491,Z4607,Z491,Z491⟩,⟨(R u28 Z1346 28),Z5365,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2236,Z5986,Z2236,Z2236⟩,⟨(R u126 Z3204 126),Z6940,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z687,Z4970,Z687,Z687⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),Z5468,(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R u63 Z2420 63),Z6224,(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3506,Z7193,Z3506,Z3506⟩⟩,⟨⟨Z945,Z5094,Z945,Z945⟩,⟨(R u36 Z1831 36),Z5710,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u52 Z2675 52),Z6460,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3776,Z7535,Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3854,Z7652,(R u65 Z33 65)⟩,⟨(R u52 (R u28 Z985 28) 52),Z5150,(R u52 (R u28 Z985 28) 52),(R u52 (R u28 Z985 28) 52)⟩,⟨(R u103 Z1908 103),Z5736,(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨Z2748,Z6521,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z340 7),Z4305,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1182,Z5274,Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z5832,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2958 121),Z6835,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4687 u114 114),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u32 (R u28 Z1407 28) 32),Z5388,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2274,Z6048,Z2274,Z2274⟩,⟨Z3335,Z6986,Z3335,Z3335⟩⟩,⟨⟨(R Z780 u12 12),Z5021,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1678 1),Z5492,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2501 u128 128),Z6304,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3593,Z7308,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3885,Z7772,(R u65 Z66 65)⟩,⟨Z1038,Z5170,Z1038,Z1038⟩,⟨Z1952,(R Z5762 u114 114),Z1952,Z1952⟩,⟨(R u126 Z2818 126),Z6600,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4389,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),(R Z5298 u114 114),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2159 u46 46),(R Z5857 u114 114),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6887,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z621,Z4919,Z621,Z621⟩,⟨Z1484,Z5408,Z1484,Z1484⟩,⟨(R Z2321 u61 61),Z6110,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3388,Z7026,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z854 65),(R Z5045 u114 114),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1726 36),Z5542,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u52 Z2564 52),Z6366,(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3674,Z7371,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4115,Z7804,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,Z5198,Z1079,Z1079⟩,⟨Z1973,Z5786,Z1973,Z1973⟩,⟨(R u52 Z2884 52),Z6658,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨Z473,Z4547,Z473,Z473⟩,⟨(R u28 Z1291 28),(R Z5321 u114 114),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2200,Z5954,Z2200,Z2200⟩,⟨(R u52 (R u28 Z3080 28) 52),Z6920,(R u52 (R u28 Z3080 28) 52),(R u52 (R u28 Z3080 28) 52)⟩⟩,⟨⟨Z657,(R Z4946 u114 114),Z657,Z657⟩,⟨(R u62 Z1518 62),Z5454,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u126 Z2388 126),Z6182,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3455,Z7115,Z3455,Z3455⟩⟩,⟨⟨Z902,Z5079,Z902,Z902⟩,⟨(R u103 Z1808 103),Z5570,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2661 u116 116),Z6418,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3737,Z7458,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4233,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1121,Z5219,Z1121,Z1121⟩,⟨(R u36 Z2041 36),Z5807,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u57 Z2939 57),Z6715,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z517 u12 12),(R Z4627 u114 114),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1352,Z5369,Z1352,Z1352⟩,⟨Z2240,Z5998,Z2240,Z2240⟩,⟨(R u63 Z3228 63),Z6951,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R Z701 u94 94),Z4975,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u127 127),Z5473,(R (R (R Z1605 u79 79) u87 87) u127 127),(R (R (R Z1605 u79 79) u87 87) u127 127)⟩,⟨(R u103 Z2432 103),Z6244,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3528,Z7224,Z3528,Z3528⟩⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z5098,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z5714,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨(R u52 Z2679 52),Z6472,(R u52 Z2679 52),(R u52 Z2679 52)⟩,⟨Z3783,Z7542,Z3783,Z3783⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41323 ok41323)
