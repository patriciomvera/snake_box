import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def s15107 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 7305703368091958116372) (lf 90117) (lf 90117)) (lf 3557187603) (lf 7315693613) (lf 119852807749660)) (node (node (lf 42334217805837) (lf 936849888569327652) (lf 42334217805837) (lf 42334217805837)) (lf 97926681115943859833552900) (lf 140204310257855) (lf 524340)) (node (lf 1515657) (lf 16040845519) (lf 3391797) (lf 108864000188486)) (node (lf 56628540203047) (lf 1585320401457348688) (lf 3441021) (lf 7305703361494888349704))) (node (node (node (lf 1204359) (lf 7305649325995941199894) (lf 1204359) (lf 1204359)) (lf 135802102669479) (lf 9372022478413690945710) (lf 125351037141020)) (node (node (lf 1433739) (lf 882806693443436586) (lf 1433739) (lf 1433739)) (lf 44535120437257) (lf 3211529) (lf 17046683700)) (node (lf 2214846487) (lf 1728707) (lf 3211591) (lf 828743704423596040)) (node (lf 1333088032240467976) (lf 128108474425509) (lf 5637472267) (lf 8191246156226359771144))) (node (node (node (lf 2483200005) (lf 7305631313796454940698) (lf 2483200005) (lf 2483200005)) (lf 69823350956079) (lf 1728691) (lf 112155286732840)) (node (node (lf 14027202705) (lf 999907981276201030) (lf 14027202705) (lf 14027202705)) (lf 51132458639373) (lf 3227925) (lf 128649974677576)) (node (lf 12819095703) (lf 1108007568218308758) (lf 3490133) (lf 5903651732698609958920)) (node (lf 3288719399) (lf 135805324288199) (lf 14630469643) (lf 828743704692031500))) (node (node (node (lf 1630343) (lf 7305793446681575456800) (lf 1630343) (lf 1630343)) (lf 5033746499) (lf 206716307161204) (lf 12214255660)) (node (lf 1252017190627065862) (lf 7449747535) (lf 3162407) (lf 1053962166686400596)) (node (lf 15235080355) (lf 6510321749) (lf 3285391) (lf 1044923083607244808)) (node (lf 12819226791) (lf 1908964) (lf 17046683659) (lf 7305658327697637818380)))) (node (node (node (node (lf 155659) (lf 936849887495585812) (lf 155659) (lf 155659)) (lf 1466531) (lf 69826438324303) (lf 112155286896668)) (node (node (lf 79174300680324) (lf 7674737337554715590692) (lf 79174300680324) (lf 79174300680324)) (lf 125357547602052) (lf 140204243140798) (lf 13690830900)) (node (lf 85232590831888008332066826) (lf 1513254010252525640) (lf 3162431) (lf 5682227753418909384712)) (node (lf 127005875298467) (lf 7181475939) (lf 3383707) (lf 882806691161735176))) (node (node (node (lf 1335435) (lf 7674638250666331865110) (lf 1335435) (lf 1335435)) (lf 9076653869361651925158) (lf 974899) (lf 1053962166686400540)) (node (node (lf 1695879) (lf 127555698294832) (lf 1695879) (lf 1695879)) (lf 99740291179273090748661770) (lf 3326217) (lf 128655075131446)) (node (lf 4228112411) (lf 12544308438262509879316) (lf 3342663) (lf 7674512142180183867400)) (node (lf 10994736874783047434250) (lf 127558718603428) (lf 5637505035) (lf 1044946173351772168))) (node (node (node (lf 11074117765) (lf 7305649331493499338784) (lf 11074117765) (lf 11074117765)) (lf 11732696719070564040734) (lf 958549) (lf 13690830888)) (node (node (lf 1812111379) (lf 127557308973136) (lf 1812111379) (lf 1812111379)) (lf 114912724082829) (lf 3277079) (lf 128650914381896)) (node (lf 53330676293661) (lf 104576584816600607743361050) (lf 3318163) (lf 7674539163777948139528)) (node (lf 4228243499) (lf 131407143526567) (lf 1106016) (lf 7453151215494289850380))) (node (node (node (lf 9740205152082650513412) (lf 8191246169420499304480) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 15235326147) (lf 1007723) (lf 13690830892)) (node (lf 12282224791) (lf 6375989319) (lf 3309863) (lf 15435874388)) (node (lf 1351717) (lf 6241820701) (lf 3252619) (lf 6494001586253917896712)) (node (lf 35737416605737) (lf 109412288176132714901618730) (lf 327708) (lf 7305586274501646270484)))) (node (node (node (node (lf 548883) (lf 7453376399873705295892) (lf 548883) (lf 548883)) (lf 1387172460461588500) (lf 13503584176538181550126) (lf 112155823800348)) (node (node (lf 647215) (lf 1044931881713664038) (lf 647215) (lf 647215)) (lf 12027628456416746422278) (lf 3195139) (lf 14630469684)) (node (lf 18143888236565) (lf 114912791199888) (lf 3350935) (lf 828739306377019400)) (node (lf 1035927981061849222) (lf 15369789603) (lf 9060483083) (lf 999900281473581064))) (node (node (node (lf 1597603) (lf 7305766419586253045782) (lf 1597603) (lf 1597603)) (lf 9076653868811560468630) (lf 811091) (lf 15301640220)) (node (node (lf 7600842271574581133446) (lf 1044949474571059248) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 129207314784459) (lf 3326221) (lf 119852807913536)) (node (lf 6375858207) (lf 2023647) (lf 3342667) (lf 6124994647185017716744)) (node (lf 26941055131661) (lf 61029808136231) (lf 100064618610742) (lf 1044957168468213768))) (node (node (node (lf 1105927) (lf 7674593220167616217120) (lf 1105927) (lf 1105927)) (lf 35738356162593) (lf 8121147447) (lf 139646433132584)) (node (lf 7748434236364146507923) (lf 936861435992506508) (lf 3195163) (lf 112156629172300)) (node (lf 10805821584) (lf 120410684874907) (lf 3514795) (lf 6493974564656153624584)) (node (lf 7449600047) (lf 131407143297191) (lf 15435874315) (lf 8781316788803793485836))) (node (node (node (lf 106507) (lf 7305658340891777351716) (lf 106507) (lf 106507)) (lf 14161633475) (lf 893021) (lf 786476)) (node (lf 10805764233) (lf 14027448519) (lf 3195179) (lf 17046683732)) (node (lf 55528894341157) (lf 69825364451407) (lf 3449251) (lf 7305658325498614562824)) (node (lf 11879694480) (lf 130857656139946) (lf 128649974349852) (lf 7305604288900155785236)))) (node (node (node (node (lf 1138821) (lf 1044949472692011028) (lf 1138821) (lf 1138821)) (lf 105015777091763) (lf 1144045712696983726) (lf 1053954470104891420)) (node (node (lf 1302673) (lf 7674728331454972461094) (lf 1302673) (lf 1302673)) (lf 1035941177349128326) (lf 3350935) (lf 15435874356)) (node (lf 51129237020685) (lf 6107603027) (lf 3547567) (lf 5682263782215928414216)) (node (lf 22542605918217) (lf 13134604257418382426180) (lf 9060483100) (lf 7674701293364533772296))) (node (node (node (lf 1409359877) (lf 8191246163922941165590) (lf 1409359877) (lf 1409359877)) (lf 12819259547) (lf 2023635) (lf 17046683676)) (node (node (lf 11879456905) (lf 891820490707484740) (lf 11879456905) (lf 11879456905)) (lf 44535388921925) (lf 3260687) (lf 983104)) (node (lf 14966595743) (lf 14967005383) (lf 3178833) (lf 7453160220494521352200)) (node (lf 11068532857727317475340) (lf 128108608643239) (lf 688135) (lf 6051198665889813790732))) (node (node (node (lf 581639) (lf 882806692772347936) (lf 581639) (lf 581639)) (lf 175926222913568) (lf 2023655) (lf 17046683688)) (node (lf 46732801187861) (lf 1695823) (lf 3391773) (lf 125358016593996)) (node (lf 11208532131) (lf 6510321755) (lf 3457383) (lf 7305631303900850290696)) (node (lf 16040468655) (lf 15638249700) (lf 1106040) (lf 7305604284502109274124))) (node (node (node (lf 1155211) (lf 7305703376888051138596) (lf 1155211) (lf 1155211)) (lf 55531042054213) (lf 14093884496544902529118) (lf 1144042956669141036)) (node (lf 1319061) (lf 14966972619) (lf 3391789) (lf 15436021862)) (node (lf 125355399856260) (lf 14967070927) (lf 3187075) (lf 7305676339897124077576)) (node (lf 1450128) (lf 7315742821) (lf 6442876956) (lf 7674584206371291693076))))) (node (node (node (node (node (lf 155653) (lf 7674638249566820237332) (lf 155653) (lf 155653)) (lf 1499315) (lf 7315497005) (lf 6442975260)) (node (node (lf 9887652997285959254020) (lf 127555698196516) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 125907840311491) (lf 140203773386943) (lf 139646432968756)) (node (lf 828750302433935496) (lf 1712209) (lf 3424565) (lf 15570763899)) (node (lf 88858040197222780681601030) (lf 1585320401457348640) (lf 3473789) (lf 7674638242969750470664))) (node (node (node (lf 1335431) (lf 7674584207470803320854) (lf 1335431) (lf 1335431)) (lf 100617327796375) (lf 1007735) (lf 128649974677532)) (node (node (lf 1695883) (lf 891813892698193962) (lf 1695883) (lf 1695883)) (lf 1663051) (lf 3227913) (lf 12214501430)) (node (lf 4228128799) (lf 1728659) (lf 3227975) (lf 7231790284410349322248)) (node (lf 1333091880732491784) (lf 125909316706469) (lf 9060483112) (lf 1044943974328483848))) (node (node (node (lf 4630683653) (lf 882806692369694746) (lf 4630683653) (lf 4630683653)) (lf 69823350956063) (lf 135255098540210) (lf 426024)) (node (node (lf 7674638256168252833928) (lf 127556637884486) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 100344827939109294114947140) (lf 3162391) (lf 688200)) (node (lf 14966579351) (lf 1794139) (lf 3539285) (lf 6125012661583527231496)) (node (lf 4228259887) (lf 135805324288167) (lf 125353386082400) (lf 7010429357724455305228))) (node (node (node (lf 1122313) (lf 7674728328156437577760) (lf 1122313) (lf 1122313)) (lf 13356277955) (lf 206716307161204) (lf 524332)) (node (lf 1252030385236402182) (lf 5302214727) (lf 3211559) (lf 14630469716)) (node (lf 12013887651) (lf 6510321741) (lf 3309935) (lf 8781370829800298774536)) (node (lf 16040452263) (lf 1925227) (lf 5637472284) (lf 7305703363693911605260)))) (node (node (node (node (lf 286731) (lf 7305766418486741418004) (lf 286731) (lf 286731)) (lf 1466515) (lf 13503584176538450182190) (lf 6443040796)) (node (node (lf 918813498284261508) (lf 1044943976207532068) (lf 918813498284261508) (lf 918813498284261508)) (lf 1630279) (lf 1148553160883421374) (lf 6443139124)) (node (lf 10404368998033136959498) (lf 1513262256791076940) (lf 3244351) (lf 5903588682303826657288)) (node (lf 127005875364007) (lf 7181492323) (lf 9060024331) (lf 891813890416492552))) (node (node (node (lf 1597579) (lf 882806692101259286) (lf 1597579) (lf 1597579)) (lf 9076653869361651925142) (lf 1007715) (lf 14630469660)) (node (node (lf 1433759) (lf 7305793455477668479024) (lf 1433759) (lf 1433759)) (lf 99740291233317385788735498) (lf 3178765) (lf 139650191573046)) (node (lf 6375596059) (lf 1827027) (lf 3162443) (lf 1044916486537379848)) (node (lf 15771984035) (lf 125909249589412) (lf 1138732) (lf 8191291192222633558024))) (node (node (node (lf 11074183301) (lf 7674584212968361459744) (lf 11074183301) (lf 11074183301)) (lf 12819292319) (lf 958517) (lf 119852807913512)) (node (node (lf 1812127763) (lf 1044957172628963398) (lf 1812127763) (lf 1812127763)) (lf 112713566560397) (lf 3293463) (lf 983112)) (node (lf 1297071879269629980) (lf 104576584825607806998102042) (lf 3408225) (lf 1044919785072312328)) (node (lf 7449468971) (lf 127008828350631) (lf 9060679776) (lf 7674512144379207122956))) (node (node (node (lf 9740205152082650513412) (lf 1044943975939096608) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 13624729795) (lf 1007707) (lf 119852807913516)) (node (lf 1302679) (lf 7449731143) (lf 3326247) (lf 15704342612)) (node (lf 29140078370853) (lf 6241755165) (lf 3375481) (lf 828753600028393480)) (node (lf 11215908654132681343016) (lf 131407411962059) (lf 112155286667292) (lf 7674521155976508391444)))) (node (node (node (node (lf 548899) (lf 7674737328758622568468) (lf 548899) (lf 548899)) (lf 1499191) (lf 140203773485287) (lf 981896874993221660)) (node (node (lf 9961593105864873558022) (lf 891813892429758502) (lf 9961593105864873558022) (lf 9961593105864873558022)) (lf 98531217785703672605851654) (lf 3252619) (lf 786484)) (node (lf 18143888236557) (lf 114912791199888) (lf 3408193) (lf 7305541231908302716936)) (node (lf 1035927981531652230) (lf 15772475619) (lf 1105931) (lf 127555697967112))) (node (node (node (lf 7158066364012550996100) (lf 7305793441184017317910) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 1515702) (lf 811059) (lf 15704342556)) (node (node (lf 10805715085) (lf 882809992917844030) (lf 10805715085) (lf 10805715085)) (lf 8043708269824413548682) (lf 3162383) (lf 688192)) (node (lf 10805829787) (lf 1826967) (lf 3391821) (lf 828744803935240200)) (node (lf 26941055082509) (lf 13208400242012121219142) (lf 9060483136) (lf 5534689831825006821388))) (node (node (node (lf 73735) (lf 7305676353091263610912) (lf 73735) (lf 73735)) (lf 175926223028272) (lf 17114783975) (lf 15301640232)) (node (lf 1220629) (lf 114362968260748) (lf 3244315) (lf 1053954470104957004)) (node (lf 2617548835) (lf 122060489244874) (lf 3391845) (lf 828750301493461000)) (node (lf 11879702699) (lf 135805189808295) (lf 15704342539) (lf 7305586270103599759372))) (node (node (node (lf 221195) (lf 7674593222366639472676) (lf 221195) (lf 221195)) (lf 1613893) (lf 1711434936395595868) (lf 15301640236)) (node (lf 1319063) (lf 14966989007) (lf 3244331) (lf 14630715482)) (node (lf 11074289796) (lf 69825364451359) (lf 3473785) (lf 7453232278088559411208)) (node (lf 1450158) (lf 130857655943338) (lf 360476) (lf 7231844334202947633172)))) (node (node (node (node (lf 1204357) (lf 7305604289999667413014) (lf 1204357) (lf 1204357)) (lf 101717107957927) (lf 1076488969238724782) (lf 13690830876)) (node (node (lf 1433745) (lf 7674737338654227218470) (lf 1433745) (lf 1433745)) (lf 44535120453701) (lf 3449251) (lf 15704342580)) (node (lf 10478164980977407000588) (lf 5704933443) (lf 3227973) (lf 5903624711100845686792)) (node (lf 26940786663433) (lf 13134604257418382426148) (lf 3489988619) (lf 7674728314962298044424))) (node (node (node (lf 2483101701) (lf 1044943975268007958) (lf 2483101701) (lf 2483101701)) (lf 12819194011) (lf 2023603) (lf 5637505064)) (node (node (lf 14026940553) (lf 936856486981271620) (lf 14026940553) (lf 14026940553)) (lf 44535388921869) (lf 3293455) (lf 17046683712)) (node (lf 10671579287) (lf 14967005335) (lf 3342673) (lf 7674521149379438624776)) (node (lf 11068532859376786243596) (lf 135805726957799) (lf 1106004) (lf 6124985642184786214924))) (node (node (node (lf 1122439) (lf 891813892027105312) (lf 1122439) (lf 1122439)) (lf 1597507) (lf 16577781943) (lf 112155286732844)) (node (lf 10182981046450943836164) (lf 5436465227) (lf 3178785) (lf 128656551526476)) (node (lf 11476967587) (lf 6241869909) (lf 3441003) (lf 7453205256490795139080)) (node (lf 11745452199) (lf 15638249700) (lf 983051) (lf 7231844329804901122060))) (node (node (node (lf 1269899) (lf 7674638258362913259556) (lf 1269899) (lf 1269899)) (lf 46734143692805) (lf 14093884496544902529086) (lf 983084)) (node (lf 1515669) (lf 16040714443) (lf 3178801) (lf 139653681234026)) (node (lf 15302172804) (lf 17114587355) (lf 3219847) (lf 7674611221371986198536)) (node (lf 1466419) (lf 7315742797) (lf 426012) (lf 7305658332095684329492))))) (node (node (node (node (node (lf 286725) (lf 882806691967041556) (lf 286725) (lf 286725)) (lf 12282388643) (lf 1957999) (lf 524316)) (node (node (lf 9887797112474035109892) (lf 1044939578160955428) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 125907840311429) (lf 140204243271902) (lf 589876)) (node (lf 1269787) (lf 53331750412361) (lf 3473717) (lf 5460866824533992112136)) (node (lf 88859811084653856798556166) (lf 1585320401323032608) (lf 3506557) (lf 1044931879700398088))) (node (node (node (lf 1597575) (lf 7305658333195195957270) (lf 1597575) (lf 1597575)) (lf 105015642742935) (lf 974947) (lf 688156)) (node (node (lf 1302663) (lf 882806693846089776) (lf 1302663) (lf 1302663)) (lf 58829979639883) (lf 3260681) (lf 12214599734)) (node (lf 6375612447) (lf 51132995510293) (lf 3260743) (lf 7305577260705321746440)) (node (lf 1400875) (lf 128108474179749) (lf 9060679720) (lf 8781541966586139164680))) (node (node (node (lf 11074084997) (lf 891813891624452122) (lf 11074084997) (lf 11074084997)) (lf 11732417495893667069982) (lf 991349) (lf 8053489704)) (node (node (lf 1204243) (lf 1071965575314260038) (lf 1204243) (lf 1204243)) (lf 100344827939109294114897932) (lf 3211543) (lf 14630469704)) (node (lf 14966841503) (lf 52232909840411) (lf 3391835) (lf 828747002958528520)) (node (lf 7449485359) (lf 128108608413863) (lf 126452897726560) (lf 7231790286609372577804))) (node (node (node (lf 1188972292462395396) (lf 7453376406470775062560) (lf 1188972292462395396) (lf 1188972292462395396)) (lf 13624713411) (lf 25233924212) (lf 589868)) (node (lf 10256632915856606773254) (lf 6375989323) (lf 3227943) (lf 786516)) (node (lf 15235113123) (lf 6510321693) (lf 3342703) (lf 1044925282630533128)) (node (lf 16040583343) (lf 61030076604459) (lf 119852807553052) (lf 882806691430170636)))) (node (node (node (node (lf 548875) (lf 7305793440084505690132) (lf 548875) (lf 548875)) (lf 1387172460461703204) (lf 13503516619794991923246) (lf 128649974579228)) (node (node (lf 385055) (lf 7305703377987562766374) (lf 385055) (lf 385055)) (lf 56629748359235) (lf 3162371) (lf 688180)) (node (lf 14698111123) (lf 1513262256791076936) (lf 3277119) (lf 6124949611188743929864)) (node (lf 819750800901554310) (lf 15504023779) (lf 9060220939) (lf 909828288926007304))) (node (node (node (lf 1335443) (lf 891813891356016662) (lf 1335443) (lf 1335443)) (lf 9076626847213796245654) (lf 1007699) (lf 125351037239324)) (node (node (lf 1695903) (lf 7674728336952530599984) (lf 1695903) (lf 1695903)) (lf 120410416455883) (lf 3195149) (lf 589888)) (node (lf 4228112407) (lf 1728711) (lf 3195211) (lf 5682272789415183171592)) (node (lf 1053937981793255562) (lf 127558718357668) (lf 5637570571) (lf 1044949471886704648))) (node (node (node (lf 13221666949) (lf 1044925284241145888) (lf 13221666949) (lf 13221666949)) (lf 17114325175) (lf 8523817079) (lf 128649974677544)) (node (lf 12013756563) (lf 114912724033677) (lf 3326231) (lf 17046683720)) (node (lf 1297089471455674396) (lf 122610245066955) (lf 3440993) (lf 6051252706886319079432)) (node (lf 4228243495) (lf 135805726941383) (lf 139647037456480) (lf 8191020978444014092300))) (node (node (node (lf 1188989886728839174) (lf 7674755349754201849888) (lf 1188989886728839174) (lf 1188989886728839174)) (lf 14161600707) (lf 1007725) (lf 128649974677548)) (node (lf 1499287) (lf 7449862223) (lf 3457321) (lf 1144042956669141076)) (node (lf 55528357437477) (lf 1826911) (lf 3408249) (lf 7010510420318724866056)) (node (lf 1369121227842879528) (lf 131407411765419) (lf 5637505052) (lf 8191029990041315360788)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1044943975133790228) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 34638307581975) (lf 131407411994831) (lf 112156629106716)) (node (node (lf 1187979) (lf 936849888703545382) (lf 1187979) (lf 1187979)) (lf 12027736546106405347334) (lf 3318163) (lf 15301640244)) (node (lf 15944730714125) (lf 14027440272) (lf 3440961) (lf 7674476113383164837896)) (node (lf 8486322024707295297670) (lf 15504007331) (lf 2953019403) (lf 1071957875511640072))) (node (node (node (lf 1089541) (lf 7674728322658879438870) (lf 1089541) (lf 1089541)) (lf 1564843) (lf 679987) (lf 1144042956669141020)) (node (node (lf 14026940557) (lf 891817192172601406) (lf 14026940557) (lf 14026940557)) (lf 8634058124478159274122) (lf 3211535) (lf 139646433132608)) (node (lf 10805829783) (lf 2023623) (lf 3457357) (lf 7231799291609604079624)) (node (lf 59926672416781) (lf 131407277777123) (lf 524299) (lf 5682263784414951669772))) (node (node (node (lf 188423) (lf 7305703374689027883040) (lf 188423) (lf 188423)) (lf 175926223028256) (lf 2089207) (lf 125352379449384)) (node (lf 46732801122323) (lf 112713499443340) (lf 3277083) (lf 13690896460)) (node (lf 2885984291) (lf 122060489179290) (lf 3424613) (lf 7010483398720960593928)) (node (lf 11879702695) (lf 9076843046387410583718) (lf 15704612970) (lf 7674521151578461880332))) (node (node (node (lf 352267) (lf 1044926384021225508) (lf 352267) (lf 352267)) (lf 46734143692867) (lf 2089087) (lf 125352379449388)) (node (lf 1237129) (lf 16040730831) (lf 3260715) (lf 983136)) (node (lf 15302172834) (lf 12913153249393756454942) (lf 3506553) (lf 7674593206973476683784)) (node (lf 11879694480) (lf 129207784521898) (lf 112155286732828) (lf 7305631310497920057364)))) (node (node (node (node (lf 1335429) (lf 7305631311597431685142) (lf 1335429) (lf 1335429)) (lf 105015777091751) (lf 1144045712696787118) (lf 119852807913500)) (node (node (lf 1695889) (lf 1044943976341749798) (lf 1695889) (lf 1695889)) (lf 40136939708425) (lf 3514795) (lf 1144042956669141044)) (node (lf 1302559) (lf 5704933395) (lf 3342661) (lf 6124985639985762959368)) (node (lf 26940786647049) (lf 13134604253569890156580) (lf 100059182333963) (lf 1044942874816839688))) (node (node (node (lf 4630585349) (lf 1044949472826228758) (lf 4630585349) (lf 4630585349)) (lf 104465551409306) (lf 1859795) (lf 360488)) (node (node (lf 11879587985) (lf 1071964475802632260) (lf 11879587985) (lf 11879587985)) (lf 42336231399437) (lf 3326223) (lf 981896874993221704)) (node (lf 12819095707) (lf 16577716423) (lf 3391829) (lf 8191029983444245594120)) (node (lf 1433647) (lf 131407277777095) (lf 688139) (lf 6272559594774731063308))) (node (node (node (lf 1237127) (lf 936849888300892192) (lf 1237127) (lf 1237127)) (lf 4765294659) (lf 2023607) (lf 426028)) (node (lf 10000416900) (lf 5436465223) (lf 3211553) (lf 139651667968076)) (node (lf 11476983971) (lf 6241869901) (lf 3162479) (lf 7674566185375712411656)) (node (lf 12819226795) (lf 15638249700) (lf 1138808) (lf 7305631306099873546252))) (node (node (node (lf 1400971) (lf 1044931881579446308) (lf 1400971) (lf 1400971)) (lf 55531042086981) (lf 14093884496544902398014) (lf 17046683692)) (node (lf 1319049) (lf 14966972615) (lf 3244337) (lf 101164197568520)) (node (lf 1368103) (lf 1144036915530023070) (lf 3391869) (lf 828759097586614280)) (node (lf 3691421747) (lf 7315742765) (lf 12214255644) (lf 7674593213570546450452))))) (node (node (node (node (node (lf 548869) (lf 891813891221798932) (lf 548869) (lf 548869)) (lf 12282388627) (lf 69826438324327) (lf 139646432968732)) (node (node (lf 9887797121270128132100) (lf 7305793448880598712356) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 112163408068740) (lf 140204243271870) (lf 112156629106740)) (node (lf 10404098780955983101962) (lf 53331750395977) (lf 3522869) (lf 5534653800828964536328)) (node (lf 88859811120685952352403462) (lf 1859683) (lf 3359103) (lf 855785093397463048))) (node (node (node (lf 1204363) (lf 7674593214670058078230) (lf 1204363) (lf 1204363)) (lf 7010591510958326464662) (lf 974931) (lf 119853210615836)) (node (node (lf 1433735) (lf 891813893100847152) (lf 1433735) (lf 1433735)) (lf 99739700883462732043010058) (lf 3293449) (lf 125356540198966)) (node (lf 2080595991) (lf 12544308438262509879364) (lf 3293511) (lf 7453151213295266594824)) (node (lf 10994466657705893576714) (lf 127558718603460) (lf 3490021387) (lf 7674755336560062316552))) (node (node (node (lf 13221568645) (lf 936849887898239002) (lf 13221568645) (lf 13221568645)) (lf 96114251527134608588390430) (lf 958565) (lf 112156629106728)) (node (node (lf 1543675923) (lf 999913478834339920) (lf 1543675923) (lf 1543675923)) (lf 114912724082885) (lf 3227927) (lf 786504)) (node (lf 1318945) (lf 104576584825608357357961290) (lf 3277151) (lf 7305604282303086018568)) (node (lf 3154468903) (lf 131407143526599) (lf 128651921014880) (lf 7305577262904345001996))) (node (node (node (lf 1188989884648439812) (lf 7674737335355692335136) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 14161584323) (lf 1040507) (lf 112155823800364)) (node (lf 1237139) (lf 7449731147) (lf 3260711) (lf 15301640276)) (node (lf 8338730055520019054755) (lf 6241820749) (lf 3482023) (lf 6272640657369000624136)) (node (lf 1450033) (lf 109412288167125515646877738) (lf 128649974317084) (lf 891813890684928012)))) (node (node (node (node (lf 286739) (lf 7674728321559367811092) (lf 286739) (lf 286739)) (lf 1387172460461703188) (lf 13503584176538449985582) (lf 589852)) (node (node (lf 647199) (lf 7674638259462424887334) (lf 647199) (lf 647199)) (lf 56630151028807) (lf 3187075) (lf 1053962166686400564)) (node (lf 981871590588432522) (lf 14027440332) (lf 3309887) (lf 6493884492663606050824)) (node (lf 1035923583015338118) (lf 15772459235) (lf 112159246352395) (lf 936849886690279432))) (node (node (node (lf 1597587) (lf 936849887629803542) (lf 1597587) (lf 1597587)) (lf 9076653869361651826838) (lf 1007667) (lf 786460)) (node (node (lf 1695919) (lf 7674737344151785357360) (lf 1695919) (lf 1695919)) (lf 129206509478091) (lf 3244301) (lf 112156629106752)) (node (lf 6375596055) (lf 1827015) (lf 3244363) (lf 5903633718300100444168)) (node (lf 26941055131685) (lf 1892455) (lf 1138740) (lf 8781587002582412951560))) (node (node (node (lf 13221798021) (lf 7305658338692754096160) (lf 13221798021) (lf 13221798021)) (lf 1144019320927797406) (lf 8121147495) (lf 688168)) (node (lf 14161240211) (lf 114362968260804) (lf 3162395) (lf 981896874993287244)) (node (lf 1297089473536073758) (lf 122610245001371) (lf 3490145) (lf 6125039683181291503624)) (node (lf 7449468967) (lf 135805726941351) (lf 15301640203) (lf 1044916486805815308))) (node (node (node (lf 79174032212100) (lf 1044949473497317408) (lf 79174032212100) (lf 79174032212100)) (lf 15235342531) (lf 1007709) (lf 688172)) (node (lf 100615985488019) (lf 14027448523) (lf 3162411) (lf 983124)) (node (lf 55528894308389) (lf 69825498701915) (lf 3424633) (lf 7231871349203642138632)) (node (lf 1369129474381430824) (lf 130857656139978) (lf 119852807585820) (lf 7231817312605183361044)))) (node (node (node (node (lf 1106053) (lf 7674755343157132083220) (lf 1106053) (lf 1106053)) (lf 65424633159703) (lf 1144045712696983758) (lf 1026932871938015260)) (node (node (lf 1187975) (lf 7305793449980110340134) (lf 1187975) (lf 1187975)) (lf 12027736546106338197510) (lf 3326211) (lf 125352379449396)) (node (lf 18143888187405) (lf 14027423888) (lf 3522881) (lf 5534689829625983565832)) (node (lf 26940786663461) (lf 1876069) (lf 6442680327) (lf 7305766411889671651336))) (node (node (node (lf 872488965) (lf 7674737329858134196246) (lf 872488965) (lf 872488965)) (lf 12819259563) (lf 2023651) (lf 983068)) (node (node (lf 10805715081) (lf 936853188446388286) (lf 10805715081) (lf 10805715081)) (lf 1679437) (lf 3244303) (lf 15301640256)) (node (lf 12819112095) (lf 1630359) (lf 3490125) (lf 7305586267904576503816)) (node (lf 11068262641749675245580) (lf 128108608643271) (lf 1105992) (lf 5903624713299868942348))) (node (node (node (lf 319495) (lf 7674638256163890004000) (lf 319495) (lf 319495)) (lf 1441187619047604256) (lf 17114783927) (lf 983080)) (node (lf 29139004465157) (lf 114362968211596) (lf 3293467) (lf 1026932871938179148)) (node (lf 2886000675) (lf 999919527894007962) (lf 3457381) (lf 7231844327605877866504)) (node (lf 12819243183) (lf 9076870067985174806694) (lf 1144042957541720170) (lf 7231817308207136849932))) (node (node (node (lf 614411) (lf 828759099465662500) (lf 614411) (lf 614411)) (lf 46734412161093) (lf 69826438225983) (lf 15704342572)) (node (lf 1515671) (lf 13893198023) (lf 3309867) (lf 15301804132)) (node (lf 125355399856260) (lf 12913288357932668928030) (lf 3539321) (lf 1044926382142177288)) (node (lf 11879694480) (lf 1071985919098699946) (lf 5637570588) (lf 7305649324896429572116)))) (node (node (node (node (lf 1597573) (lf 7674566193072293806102) (lf 1597573) (lf 1597573)) (lf 101717107859607) (lf 1144045712428351662) (lf 6443139100)) (node (node (lf 1302667) (lf 1044949473899970598) (lf 1302667) (lf 1302667)) (lf 44535120453641) (lf 3178761) (lf 983092)) (node (lf 2214846491) (lf 1794259) (lf 3162439) (lf 6493920521460625080328)) (node (lf 1333091880732508196) (lf 128108474425541) (lf 9060384808) (lf 7674737322161552801800))) (node (node (node (lf 1409392645) (lf 7231844337501482516506) (lf 1409392645) (lf 1409392645)) (lf 1564735) (lf 1859763) (lf 8053424168)) (node (node (lf 14027071633) (lf 936857586492899398) (lf 14027071633) (lf 14027071633)) (lf 44535388872717) (lf 3195157) (lf 112156629106760)) (node (lf 14966579355) (lf 14966907031) (lf 3473749) (lf 1044917586049024008)) (node (lf 3288719403) (lf 131407277777063) (lf 14630838362) (lf 6493920523659648335884))) (node (node (node (lf 1368199) (lf 7305766425083811184672) (lf 1368199) (lf 1368199)) (lf 5033730115) (lf 206716307161204) (lf 8053489708)) (node (lf 10256632915856606773254) (lf 6376005711) (lf 3244321) (lf 119853210615892)) (node (lf 12013854883) (lf 6241869853) (lf 3244399) (lf 8191075019440519381000)) (node (lf 16040452267) (lf 1908966) (lf 17046757502) (lf 7674566187574735667212))) (node (node (node (lf 1663115) (lf 891813892295540772) (lf 1663115) (lf 1663115)) (lf 97926681079912863791333380) (lf 140204310388959) (lf 12214255668)) (node (lf 1515681) (lf 16040714439) (lf 3309873) (lf 101165002874900)) (node (lf 56628003282983) (lf 53332689952801) (lf 3416479) (lf 7231916385199915925512)) (node (lf 3557187619) (lf 7315693645) (lf 5637668892) (lf 7305676346494193844244))))))
set_option maxRecDepth 524288 in
private def p15107 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x89c21d822e896f017c25b44e180e213820bdc05702f50ede03083b689330b8c24c448f80b2123a2b4c12112350c3616f830c83df070c0f74567839a257a25cc12109711596030896e81c304840704563824224222b0c2dd12b51576038895c8063119c018406580a60192035c05300d5019e029806680db014c03643e988d20fa21f3c46907cd0d2e235834a868f11ac1a3439d888e0e72083c073020d060e02b8182810f01c4043410980e60422085c07302150a4e02c8292810701c404142a980ee0aa2148c05905210a5e02c8296852b016414a418780ae061a0c2c0570309038e02a80e281bf015406f42a780ee0a9a042c0710109083e225820e8423112c108432988920ca2106c44b041906a603a81a8855701dc155447988ce11e21a4c46b06910c9e22483268733111c1cc439b888e0e6a2a8c57f0af914ce2bf853289f315fc27c44d98afe1362260c569098112ce2bc84b2891b15e4246452b8af2157228cc5790a55145e28c85168a0f1464283454f8aa2153a2a0c5510a8114de2a885368ab3159c2ac45358ace14d22abc5670aad144628885648a77144429d451d8a2214722a4c5490ac5151e2b08546892315ec24844738b0a11ca2bec57d08e516062c18472892f16042394015892e0052248c49100291236246801492f704a40e482449203015c48049158196015448a4975823e25d249dc05f127523c603e88f092f302fc47342b380fe0aca469c05f11a5063602f818c832b017c0ca419180be06420c7c05f031d064e02f8192835b01f40d6429980c20a62045c0790115022603c8088821f01ec08749778176248a466c05f119925d603980c90222041a189c2cd062525ce0e1825103d513d6287824889ab13d426a450f8a92143a298c5110a61133e2bc84ce8973031c06f437580f604fc4a84093812612e42b0854706e913c627881a892e312e4049496f818225b617880b092a30304179c2f3016113862708086898f07640fb44b780a6024c02984b70ad2131c4a880de92d701d407249698a3e127a24cc05300ee12644ac4967856e0c4a480c1c712011486290852d8af614b24b2c07d03a602c215ac07f0569258e02f81d50161257e094807312c5148e04984b70ad2148c4af44e9842a13a24b1c0cb12c30854072495f87620a5a4abc9570569257601b80868977024c25d85490ac610424acc2db00a609844ac495b80a6256614f829280d301a40494957804a02c2034c4b7094601a24aac0ad01320c5225ec4bd0125254e23b824881c3014c070495184260632259c4b3012505ee0bd8184929f098c143492580a6066401d806489fb128c27e49098336070427441ef84a207ba186c37f061913a602989250a9213a40c1800f000a2422492c053094e132c492494d80a6038a286c5610a19252e49084d2921f0054049890f092113de2a484f68a3715a428d45298a2214a2270c4e101252526024894782b605ca25ac4b5012524660ac8918928b012c49a447b80be11ea0d3c075034d23d622288f4928707a412c49419242137a27ac56109e924fe05e81f6927b07540fb45158ade145224ac4950a7524ee0ea818c88c3118449cc4730ada15fc2be44ed8ace13b224ec49d0a8111ee0ea847a91eb113423045458afe15122b8c92109e515be2b8856e8b1312ec049453d8afe14f22c3c5890b0e23d249bc2f5016124d60ac817289e3024c48784f089df15e427744e58ad21392251c569094524c602b819b126124ce02a80e081cb0154072493180720192256c57b095924a62bd84f0923f015c49444e1896615e425544998a52125604984990979123e27084e9091e125424f8527123d24be25b8092923f247c034492d84ba024c14984b7125715a4291492982ae0612493c0cb01c92496032800301bd248e022806e85df01fc17780b08927124c04949218ad2131a249c4c70ad212da072c093096e124c26380e489ff125427f491f800e0a4a261c579098524760b7865c921b0154486491b80aa00ec47fc065012623fc24f491983c2017c10e818c922f158426a4905920a138248ac12701bd244e2bc84e089a315ec268451f8af2147a488c093096e124c2918290921f15ec25a44db89b60532486c0cb1217024c25b8493098e0382264c4c90ac2139a484c0df00ca241e26189058af2127a25fc57b097d240e24a84e882f713a40498495097505d60ba801d02f524060ab818291ff15e425948d180be078423dc159031900c6226847b11a2117a00fc01f006205ca47ec04711b523ee0af81610885127624e857491f303b411648f7889e117a47ac44d08f914062bf8500893715bc24d851504a523ce0a4825488fb119c23e45038ae2140a478c1db03590b3e15882ce862f0e042b785710a990c3e187809d062d23be19f833901a1239613588e491db01fc17b826b056914262bc85088783158426443b785320edc1e0844291d7028c05480328aab11cc2aa85710b0123a604b80a502a1239e179831480df016c03748e580fe0bdc15948e385e60c5404c837c91b301fc13288d891c30bc446fc06104c60a6246ec2f10629236e02d80bb00dd236616382ef0565235e2228461073615b42a9c57f0aa52356235837106960b9c23c48d387a22332468c56b119f16242c34465888a1192231c44508a2118a466c15d03b6065222fc44508bd) (q (ReplayFast.packedGroup 6 0x211411c88b489270424030831b00b61e2c465805d105a017c4498307018e124c24f84a1098612b44c488b50a461f9c296c097002e0222291c05b00c21e2c01c80a5010a157408b811510b6211411d89d7098b228c0d888a68927016c030878b1186017c449847d924a21fc0bcc3a502f10c161828841022a1f72182c11702221f620f8c4c301bd042608482a106360c14030805f00ba009400b802301f607c414487231066225c07f80c710c203841e084a5124a05dc44341f183e20a84030805f00ba005c01187231066225c07f80c710c203841e084a5124a05cc44341f180c2017c02e8017004607c444e883b102a03fc063886b01c20f04252892502e6222a0f8c0a7012e018402f805d074a03fc0f88825109e1fec01c80c701c20f04252806503ee21c20f8c0ff074a0e7c030805d03e2124c40e883910420cc41958199124a110c24f84cf08fa20c411c8975103511f60288123039a162c25941f188fa029c04b8061098a127c49287f7126207c443c44c580c20144261893301c6002406380cb042a12cc3f8880b038e08ec3ff447d81fe018409681270242217c420886906620cac11c844288f3113423c431d842a07341c041098636016c03087a10b260c1407d80ff0e4a1d6402d806100ba1cdc09080c700be1dc405480a51216073c0e381cd0f4a1de43cb848306fa0d0c11d81090e8d0c6e182829f05361764232856d0ad615d429e88cf0a9e13142dd8361064e0e0c213831d06360c642df852d0b26017c02e805b00a21cf4398837b0bbe11f423c8123039a148a296c12112661334294895d052d13162ec84650ada14f414f805b0f260a6c18283070b760d8419384c5063216fa262c29f00b603ec395873f0f62131407f8760898b04841a180c7021224cc3a584c5069e14b43d48261054d2436093890c93ef15b438cc50104191c26384871b0e0a044c38c47098e121c2c08a87408e13045c08887088f1b016c03880770b1e1c44165878c93eb232c3c5498d80b61e4a4b4c013000a25a239fc05d00b61cfa3b0c05b0ec11c8e0308723053e0a84406472380c2016c392829b0e45232e14f82a111711ec6030805b11960a7c3d8488f924a127c0c084b2911b09744c6487180c2017c02d877110e20674446487380be016c3ba8873033a223a282c505041915e62bc81868f0b065c3c249f3818e242a4f8c0a7012e07da4f7c203046127b61c683d482f3005c011817893d702a404b831493d31294292829f0522001c03349938246264a4f3c90701c527960e0817a891f123c0c249e38a3614ba475c8eb0531278617f829887ef0e4c1fb49df878a14824eec4830841276e16589d984ca0aca4ebc0bd02a1254e09881d112a527560e3818686f304b406f42ad855a0de2084c12701960444084499b933611924e9c05f031e00a405849d18ada154c1cc49cf88ba110a283c4270852141a1a9c31f06a627362a08340934f09e44d348c585620b521a3c35906de0d1a0ddc40102da07a40dd48bd917a1e5414e88c4920b241403549cb84c2243a4e1c929029d155e4e1820e8a0b155c28249c983fa083a2a1c3190651141e194820f0a0e150a4e3c019005205ca2c0c5810aae0e622eac38d088516ae2ea83fd0b55270e28389c2893b1274194447388e60c9a4e2c44508be15b42a9855108560e6a4e1c57708bd27060ed815d031d26fe48380de82cb0754290416382c6059422149bd80ea06fc2c4495b8602256a290c159031d0aae1718261052e1484155448d80ae054c24649bb85ce09841d8829693730ec414a49b780ee0b9425949b5817a04e405845878b0e15aa15dc2bb05721f124c5c98b052102ce05f80b30f9526ce1e88194936301f40ee80b0935f0fc447649ad818e032c3da49ab89221282485c055121526a60d88157034d267602787ed874a05e22a6c04f0065152e00e806e8a830bdc2a044938fda0cbc3f443818242124c07141f986c20e042a5854d0a7a26720f9c1f9013607ca2a0c26b053111ce2a0847287cf0fe41f349a78a7a154c1cc8431064d268e226838f05620d4c4d183ee934b03b422e8340934710141b6847893430e3c1f7499f85620d4a4cec56f0652109c22f490386b6240a4cdc51504a9046e06c811a87cf01dc03a838907cd240e18c83488a4f015c293892b120624bc0058184933301dc17384b2932f006c0b94969852625a403542f3827202fc17944b9807e01544ca84b9098612aa4cac1170105264e0e18251048926461c983ee931f070c12885890a1e09124c6c03d053a0a4c4c5c96900cd0de61bc831f06a5011e023806e931304b410a80de84df09bc136844289e301d40e484f0920b24140c2498784ce0a1a4c2c2f1053115c62b881a89307054c49289050305260606081f692ff01740a080b092fb0e3c1d3496f83ae07da20ec41f083a0e4c1fa44dd829a021425684dc92370c0448d495f871e0fd248dc483123525761d783de92b7120c20f457f8afe127a4a0c4b3097a127c294806b000e0a42494c9411265136e25984da9237079420f41099266252c08444d5820e13540d4490984ba0a4a2c2c48303ca093a2c1c4a300c915fe26180e08afb098c1444269895e2484499426784d2099c221457b80ca241c48a45378a6e11ca2bcc4e70782037a271c45d046110ee49080de845f138c49481a8844f) (ReplayFast.packedGroup 6 0x86602d80a7014a0bac17487af0f56256c2c283bb076a08641958442851b017c02d83990edd095e05480970621089e4f58023053e0a7401b8039021203fc02f822704ae227c44c857f00ca27c40bc887284af0a7c38d828d0afe249412b428d8e360a7c14689f111610a3614e829f018e05e44f887171159095e4f8887a844f0a7414f8039018e018402f85c310a221bc12b87df02f2089c425425784ae05e4425425780be214401c805102a60b3416589f110da215c03b8261135624c2113c153033201c4492849f0986244c2468933051a02340c242178382242a084c05b021200dc02e8733018e27ac3c7802305ba0a6c3c48217025e089c4f8877c844f016c02e873300be1dac01280170382242c3c682b7050d085e084805b004627ac3c7829b0f12263402f876b00c201743c8831b0b96085c2d88227047e0a3c2e6848309021e5411683b1087e0f5c2e242178b96016c3c8805d0e66017c3b58061042a085c3c3828f08be17342b684830902154c3ca83b10b8a0e1c1eb41478152025c189410980460a7c030805f021227ac1988895119224940a3410991d204220a3c179110104264f5803700ba127c2618023053e21744178121018e24ca011c0a9012e018438982c90046232c291402380c20b2446182c9006e0174030882d018e008c460812f12661c4c164806100be224c1e084a508f9008e16480610046017441689eb117e017c449836d0212172c1cf8147047e085411385b0828f051c2d982570a2a11921cfc71300c20b244f588bf06da042402f839f11250b360128017050d020e0d98082859303fc011c06100460b244f88854859300dc030805d00462074063805f109e1c4c49881c1093e13bc261898910be0b2429687dd060a08ec4d488528593018402e881d018e017c4278931093e128425f84ad0072014406d872310ce0b34430827704ea021424887dd10a62524424848d00ee163c1648864859b01840128017050e0adc16680850fb91c8e0308097004a005c18182a10b860a1c15b808501121f7238dc0c70e2d008e38d89eb0e2600dc2cc805d00c220dc02f889b002e008c2bf892502e622222bfc0c70afd1c6e01b811700c2025c02e80170e3602243e9471b806e045c030805f0e3614b43f0471b806e031c389811700c214b44f887e30e2f15fc49845998b761662389c05b00c2017439b80370f1603fc3ac8121018e24cc49084df13d61e7c2dd814d022e14b438945bb86fe042226ec1170109124603a81570921022e01f8084810f045c26e40378152025c18a8087006e018402d808b0f161e2414d878e8abb018402d87570eba0a6c3ac449580c2016c3d1879d05361eb2045c087006e03ec045439985361dd2185c77f05361e0a0fcc05d00b61cd414d873a8117016c3918728810f27ac04582a1010e018445f80fb102503e610a8562812711641a0408b810e00dc03088b901f62032043c29f006e02a404b8061010e0c541984087806e0a7414f80fb13d6203a01bc025002e0a1c07c80fb012607e404582e900be0174185839913d61fac3fe812f006e1f2c165881713e2200c03b80510e5500de4f582b7006e27c44014037806e017c3fe8051002e008c0cd80870fda1fe21ccc0a9012e1572185c05b0b75024e0fc808b05d203e402d829f01260dfc24a409380b6024c1cc805d0e2e04bc15b80510615125607f871a86171254185409380e201dc38282cb0e4d022e07c81f900c227ac398881301160dfc07f87f48117018402d8725102a1cfc02e87e9025e0b7c02f87fb00a2022c39e892f09460f841d289250fed022e1a180610e7e01743f4812f05be0144049809700c2005c03880770f8e2044165808a8e7f017c03087fb038227c4400473d8152018403880770f8e276c408473181f603e2249c0a50042043a07cc9eb00b607e402f805d00a21cc4174849310121e3c4178895025e23240bc80f91102217401d819900ca127c28f84c301c603840048011111e0a5a249c73100b60a7c24987208e63018424988068e57066c0e0871f8966242c24f800300c91c760ab817a8bbf071c48f45878332260a147c58711e9021e0e0815303661384043828f095e13940c245d9832e27922e4c05f00b607040df87668b8f104c243454386b6150a2e1c861053e218a2dfc45d13dd07e60fc85c88b4710a4107459f8ada14044e4439f8336168a1ccc05b00be1c740538097038207dc38f438784e60e1c1cf83930b86171c1fc839883f3016c08481f90b3e16ee4f587288a4b149449583c1125e0024499459f83f202a404b83150b3d16963c287768b3f016c08480fb0f1d08e61f083df071a0eaa0fcc23901f607e2274c1cd09d107e608480a9012e07e42aec315103107e608480a9012e01840fc8315102507e6084829d13d6203c02f87fd02f21fe40cc81f884730424054809704720c54404423981f208e2198c8bf05130a7445d42398212017c02e8025002e157414e89eb118e2254417885d11762324198832b02420a240bc839f1102110c492849f0986038407180cb042a211c11c88b683f316940fc859e8abb02a404b80610a470c5445f44938042005c06e410980c2017c02e805b004a005c18d81090f16224c41688c11196230c249880701f20a24198832b10b60e7c1d28121088621fc492849f0986038407180cb042a))) (q (ReplayFast.packedGroup 6 0x5b434b44b1807612c22c9c03b00cd14760cd859289fb0be44ec41eb89fa07aa258c19d00c9123628e84b0888f05740ed818c80270034009817a8737111c212839a888f123422f439f888e27142128423073d121622a848506f60be415942d5862a0abc16a45bb863e268a2bfc04f0afd16de0e0810680d3014c03445b3878a237a148c2e304c20a422d8c12f01bd168e1c783f08b3f0a8c1f7449d81b227221a0c31f06f60d02225c49d08bd10f621e844a863b015c18e41238246263a292c0550a491666150803d00cd164e27384a500ca00140c2453793d20a7c1e080e10022000c4c544e380e624321aec35d092d11760ec89b4870705241b28382862714d418943cf879e110a190c45d06410b0e183836109c60b0c21685368aff01fc2bf45918a6a163e18f89ce8a7f0e3c1d4853f0b1b013c1d34585805a265a2bfc265006509c613882b2845308a407b82308abb1e0c456829d115d155e22d8535088515560b581e9036d0c4e22e83128a7f0e3c1fa8947075114d61028207006514c60f1818e8a5b015c395452386c60c1c1c2451988ba0c8c10384428a2b117447c4507889a1144355450581360264127448188ce11a437641b989f206e21cdc4810735140e03f895689e309e40214389888e0e2200ac0150b6d09a6222826886430c8422144e384ee0c1c19382c30a6a14fa270c27700850c5e18b845e89bf03b427144dd8dd60ff433744cf88d611a437044cb83d2094a12bc46b08d21a3a105c44504ad0826104820b006512fe2208439049a08aa1c8c2090722110a256c6fb07fa19f2247c48f07f60ff433444a180aa249a24dc3fd0cc112560b5820c89270bd418a41fd82d607f2248c56f08c9123e36d84030ced0ca61948423085e155a246c8d70ada10cc38c44818852141223ec17102de18fa194c44506511186222846088e711cc1b183650c2d11ce36b836b0c59118e231868706d617e2231c36306ca17d2225c44b06b20d7c30f444b8dbe0d9430e443d86d20d6c1b08626886f0da4203441988ba175220bc44908e50e661cc846283fb07f4106440781b20a1a1f4c3e9080e18441b1861e880f0d941b586d087d30d9c1b083690c290a1e28382868777093422b8488876b112c23043ad87f215421c4c46907120fe41cfc55507350e660fe89f6847308e41d64387849a0e1a1c5c45907ad0e1e22b848a850f117c2b685010a7a0a1a1c0c0bf06290cc64fb8464865715b423243298aa2125c2b685030b46117a125c24b04550c6e019820b06270c8c221431181b218a2068c32301a10c2e1b7828e859b0e2c20383e88597167c23142c98c6e036437742c780aa0e02153c1490d710a3631983f90c610a1e1948435041d09a6233844d08c1095e49c8464844f119c234869c842f04a427841f985d626e201fc03f132904fe0e481a6814f013c0534083827e020a0d9c1e3136505e60a28584806f0ee401b41778762041a0a7c171037105360ac818c828f0e3c1d4411f808a24d2084c1af12e5041e4b4848e81930c040a2848306f9031e0ab89d48097012c06e40a986b60da41b38612814f0e940ad817681170ef44f0408782ba23c2041c2f9069e0df2028c141049d00e620b80af083100de21b843d11f607540c740239296042a00ac015004602a404b803704e60a7418a81f8806f042407f805d00b6005401180370152025c01c872f0e6a014439d8311028e0adc16387070e7200fc08b82e304c2137425584cf0a320a9c1a184930e5a032408f810680a3016c00a805d00a214b43834051806e045c2cc403981fe017402f8039053e27ac028883d104e05e4411881f124a1284256808313e220a2041c05d010614b43ea4083822e020a028c05d03f20a7414f883480870d6c18c8326808300fc043402582a6176200ac023006e0424113808b03660b7407f805f00b600543a787730b7601dc01289f10ed1009602d805f01fe1d3c09080c71266242c49081c30b92137c3b6814d022208ec3a14015804600dc08482270086022c0d982dd01fe031c0288015024216ec49985910b96248418e890b09be07040a780178936119200ac025002e0a1c15b82dd018e02a4053805b00a21d6c3b0807704c205e44f8874d0ea201040a981c1002a242c2948531025e04b44dd829705521d7c3aa8763075e0f8c4ee41b393d603fc02d875d036627c43c141b380b61e9c171807700be0a343ba408b8086009400b828713e2010c1658257044e042407f805b011601c438a870b0b761642045c04305960adc12b8227021203fc011803700b6022c3ae87510e160b743b081b3025e049c3af8741069e124a0d9c03f00b6017c3a781c100a213840d981790e99022e02182cb056e095c1138037018e008c02f805b01161c54386870f05ba085a045c121006e031c0454257858e095a045c11704d2022a146c0c7042f048410b42198242242a021c9eb0046089c02d89f10616042407f855d024200dc06382cd008616ec4e14043851a070407f855d018e010c4c482150297132c28789928087016c3cd804304ba125407f855d051a1e6409080c700b601442c6892902960b2410c877b092212d2166c05b044e27c4011830b092a042407f855d04a20b3416e82190f310b3602d822713e2008c1858109006e03fc2ae828d038204842c989f28593016c088823b0e91) (q (ReplayFast.packedGroup 6 0x11d41d7841f0fa104264aa87cb02121edc16e85370c4d04264aa87cb05ba00343dd8133026e1ed42b387c281c70ba407187c681df0f0407040e385da0b943e887c904d6022a052c90700d9027e19b87b2813315043e4401d828204f438b87b2801b007400687050d3a12ea006c09f003a04d43db81410f86003404c80ab00ca129c27f80a5031a111c0ac87bd0f72042407140a58d3a007204fc01d0156029404f803b007a1ee43e28159031e063422d822301de099a00ec01d02720b1c3e34139897604e40558161031e02e422d83cb0f7e1f043e881c501fa1edc109800d023a087410d87c3088609440f784fb0a12091c23b83390f990b1e25d821301fa1edc09c87d10f6614940f6c6770f85032e0b083c5031d00763d98705003a032a09cc1ed0c420b1c00e87b281971edc09b87c302721f3409987b5058e07b43e882ed03a2032a163c7b7026e04cc0af815d04790076382800d003a1f440f6815902ba1ee43de803b00ca127c25384c309fe0b1c3e181090ad10b1e08e82c6803b1c1430f801d00761c643dc401d801a007408e854b00ca00244df454b80a6003408e801d0af623fc3da81d1027a1f0a25dc0ab031a02642a5400d8c420032163c933027a26b20e5c2eb0fa1003608e80ab0e0a0034290818f1382064c3dc85930f7a084c0ce854d0fa201d40e587bf0f661f0410e8981058e1f2c3db86ed026626b4072400d8f9e1c14029811d075e0efc1e287d10f8e0bac00687b3028204ec0a187c30f6a1f340e8847700e612ea006c7cf077e1f441e287c705d600343828099015606340ac87b9033a038e0fb87be801b1f1c3e883af023a084c07184cd0a520a5c006801101ca07440e586870f8507b605581ed031d164e3dc819d0ad31c743df406f866e1f1a00ec213088e1ef40e58075015606340ac87b9003a064c04c806f0e0a15a43e782eb078a1f1a163c7cf0e0a1f0c08e80ad013202ac02982c70426053422381930f721ef41e283bf0f8e1f4417581c90946164c14f8723862a1f2a163c7cf0e0a1f0c05587190f7206743df871d0fa2074429287c7078a063c4e087bd057201d43e682ed058d1c7604c84c68a4b04740e882eb0a4a0b1c03a871b801a1ef414b83af13811c663e78705015605644ef85210f8e0ebc1df87d105d622344ce87c48e2f24543da45a589621ee225bc44700ea1ef2065c0cb00e6047405584b682f7084c0c6400582f612cc00285a489d3072c3e881bf0f7e07b427446878d0e1ef238ac1c303a21efc3e880c105ea258a389c4470f7902e605c893c8e1f05643f6441b83c60bfc20d470d8fa20b841d781bd066e1ecc02a812d0e161eec0ed87bd137a152420884770c2d1c2e0968055042a15e449780e509ca003c0c345798012002c2bc433f83c218a43dd402580ea055c01289e50f72066c19f47078fa2026c17082ed0f961bbe47387cc83db0efc3e741af837e06bc0f644e981721c1405e87b701821f2c04d84e90f761bbc376818e8df7241c4a646ef81721c1406087cb017a1edc27487bb01361bec3e386ef031d1bee05e87b701721c1406085370f951bbe05c870501821f2c05e87b709d205843dd46ed85ba0b7c3e382b90f9913a603a8121038e06642c3856909d2084c16f82e10f861f340bc87d08da306fc0d781a681e304bc09287b30f6e03c436887048dc31f0448c87b88dbf003c0c2405b80b602e405841c980ea0724497454d83321f0410f87ba84cf099c2a646d18d561efc0ce803b00d6127c28f86d10f76045c36f46d18d561efc0ce803b00d6129c27f849f0a3e1b441d786db0dbf1f4417d82910f911b6e3df819d038a27040f686d7835e1ef2368c9590f920bec34b87d0816f02dc05987050d56067401d806a82c305840af82bc8d570a7c07e87048abf18a43dd81590abe24ac2a482eb00b21a5c1d789c10a421ef40f089bd0f8604b43d981910d3b087c3e04697853e0bac14a468f829a1ee2343c4470cef08743e0464580ea1c7231fc3330f65065e0cb819b0f721c1431489770f9518a608b86278e0a188608087c0822f073c0cd829f022d187e17582ed0f8e185e19787cc8c2b01d403987bd0c2708ec3da44fd838205ec0ab82350f790cfe491870485271ecc19f87cc82530004005890480a30b74028855f0a5624ac29c82930612097415b84fd0f8901460e282dd082211d404187b50252049c3e187b303c2089402844fd89fa0d3c3da81270baf0cf43d9441d833a1ee21aac92b05290cf607b87c082571ed409583330f990afe1d8825d05d60a5a15ec335065a110a15cc339067a23ea06ec0dd102e0af43e540dd857e0ae43e4404d809a037211bc443046e0fd2169c46708d2175a03cc07b00fe0d5403c897905a50fde03f807d07ed0b1604082c487e710741f945c985c6272a262c4c50fcd0c1618285c887af0e341eb45d988d20fec1b585508bab0d941b086208b9b01f403f895e8b970d942a8439b88020e6a2d2c49f00c90f5e22383d682c7058c0d6439b82e20e6a189c16f073500ce189803288bb0c0422e447988f216943b2447988f2066c0cc887c88f321d40ce889083d712c40ce81ea84bf0dbc23c417784be0aa44f1827e822f0bac0bb40398072106c1808488822b045c08a81110fb5045e3eb8117107d17263e387f502261fc22e2c6550c8a05c431f45c382d6) (ReplayFast.packedGroup 6 0x7940ef87c30f7a04b410a896a805b006c3dd80930f9a03443da80e70f6604dc062834f0f9201dc01687d103ca1f0c0968960805b03443da80930f9a0d3c3e4834300361eec04587c701ce1ecc09b83b10e160aac3e183e503ba1ef200dc01b03b61ef403a813701ce1ecc0f087c3025a041200dc0d10f6a033c017801b0042009c016818d031e155c1dc87ce812700b409e87bb012607840bd809301ce1ecc09780d10f6a04dc06280e500ea0502049c7c301161f1c06280e70f66024c2d884cd0a52248409e87bb025e015409b80e503921c6a049c13d0f76084c073808b06da03443da80cf005a024c0c8413d81ce1ecc09e8215028a1f0a09ec08b0f8e04f43e883b101ce1ecc0978137018a15e4072414581a21ed407387b3026e031411d87bd00ea04bc485413d81ce1ecc0978137018a242c086c0d10f6a00bc086413b8762065c009410d80ea01dc3de87c905f60fb408682b4820b031448540138a4e004c14b40d1804e00840738105005e006c10480d0814b19dc0c6408b81ce1ecc09d808b0f7602940f987be814b04dc0a2813d075e1884382819b0c8a1ef407387b3014a08543e184fd00e6184a045c0a5042600b4223818d0f7a078404587c2828b04f4017801b0042009c016861f0fa20f341e3831a827b00bc09e8298828308ec3de413d81ce1ecc09b80c505b20bf417b87cd0f9204bc08ec0771215029607387b3026e031405282d905fa0bdc3e687c9025e01dc07240a5803605043e580a511b61c12052c0a50f7e00bc191829901ce1ecc062832f0f9a04bc06f83c1075e039c3d981370a3a1eec09e83d1019a1f443da82ed09c502960a087cb0042009c006811d0182159405287068283185c0178299075e0c8c07387b3026e031409782df01ca01cc2bc87b50f76033409e413f8b661f3a09dc12f0c2d047607387b3018a00bc08e81d503ae074c3dd87c30f7a0a641d783790992031a08ec0e70f6604dc062802f0042009c00680b1017a1edc09080e500e61ed406680cf076e1f3a045c07501ce1ecc09b80c5005a0034096808b0f7e04ec3dd81d5027e039408e87d107a2063a09fc1d5005a05ea09dc0e70f6604b403a8055026e085409d82d905fa0bfc4b887cd0fa214344a9413b81ce1ecc10a815701161efc096807500aa04dc062843b09e6142c49781a904920f8c23a84090fa2076421083bd0f9d022e07387b3025a01d402a8137018a04ec3e4808b0f76085421d850b125e264c16d82e50f6e1f2c4bc87cc8117022c3da80cf019a039c3d9812d00aa00b409e813f015e0b6417e82ff032a26f43e687d10426143c4a9413f81161ed406680cf027a00bc14c413b81161ed406780cd005e0bdc09d87bb027a0a6209dc0e70f6604b409b80c502ae085421d84f30a16069c12281e91202139c1e083788117039c3d9812d034a0154062802f020a04ec085834302821eec0ab81450f9223b41f18217027e022c3e74145818a039c3d9812d0276042c09b8075068605043dd821502ae039448a82a50ae1050e17e82f70f9a0d143e4414180ea04dc07387b3025a01540d28105028625c41e089bd0a9200b40a087d1028a0ebc1e589af0f920f94206414581ce1ecc0968137018a00b40728213032105060f183d10281050e073802d027e06cc10380d0827f1f4417682e70f9a1f244d7843f11dd04ee07387b3025a01d402a813709a6245c4908971027e1eec09d81e30e0d04ee16c80e70f6603140108027005a0034058814107a21f4417087cb016604ec3db80e10e0905060ca8213122904fe26b850f09ee134c2728157042a04fc0c181e912f504f61e583d3088504ee0108027017625b209bc135037a00b40c68135026e1f440e881ec82730a7c3134137804e06f40108135005e006c01682090646063c1e483ce826b1eec099c1c70f7a073411a87c2823b0b8417582e70f961f1c3e4807f0ac9018e23a87b70242084c04a87bf03c6003403180c30f8208743e1871504a2091c3e7850b077e128c084c5210b4902e609684a300aa07243de849f0a3e002400884b3039a070c3dd87bf01721c144e083af07a215843e340f5825a001c37d803780ce0a7c3e387cf006e0af2003c12d00aa000400380030076037c3dc84cd1242059429483af0ac21f1c1e887d105c2074449740eb8f8604b4055c0f70f6502960ec8936803b0a6c496400d8c4e00744aa87cb01561f1c00687bb015a0a843e287cf11be0cbc1d783bd066e1f343e887b301c6073c38584e30f8604f43da401d92aa1f2c00e82df0f9a02ac02bc32f0f8d00764aa87cb023a015c3db801d0f86050409e81450f6626b43e68933099a14ec186401d803a02ac3e3809f001a1eec0e6870a80af00343dd811d026a04cc09b87b30f6a26b43e18073039a258200ec3af003a1c1407e87b701561f1c4aa87cb001a1eec05682990a82098c13687c905a201dc15d80eb0f660c743e1813d028a1ed41ab87cd068a1af200ec3af01561f1c4aa87cb001a1eec02b811d015a007414c854104b6098c3e487c500ee0aec01e892f0a3609fc3e7839707c1007600687bb039a06040bf87c3014a0072055c00d0f7604243d981410f86073408e813b0f6a01cc4aa87cb026a1edc0a187cd00ae03d4382829f05ba25c42a3892f12560dfc05680ab02720dda07ac10901ea1eca09cc29503f2)))) (q (q (ReplayFast.packedGroup 6 0x22c00e87bb0336027c1d788e10f8a00f400285830a5d001601587c705e2027c1d7829904b600943e487d1001a0184002806f13621ef41f2805b12ce0aa204fc0250f921f4401587c705e20034030800500de26c43de83e5003a1eec0ab808b03821884382819b045e177a002c0250f9201dc002808b003a1eec0e080250f9201dc310870500a6016c01587c703360ebc47087c5007a23fa002c05b011600743dd81c10c421c140cd8053000901be3e1812d02620a4a012c02b0f8e15041d7801d00561f1c04580250f86016c3dd81c10e16027a012c02b0f8e0bc402d8061011600743dd800d13621ef42a083af004a018e19b805d865e1ecc09787cc80b70b6402d87cd05be1c8a02dc02b00ad0146037802b805601443d9833301e6016c3e6405180560484049402d80421f42015c08b003a1eec0e0802b0fa20bac09d402b805600843e5402b8516022c00e87bb03821884382819b001a045c031829f05ba1f4408383af00561ef403e81df016201743d980510b1600b2028c12d014a1f0a015c01d0f761884382808b0336070416e829f020e0ebc08b87d10516018c01587c303ca014405287b312fe01ec09540a5825e246c3e64051803a1eec03a82dd0c421c1414f808b0382066c016c053128100ae00e87bb00ea0b743108705053e022c0e0819b00a6250409685d6803b022c310870500a600ac0de81e303b607843e887bd0f8601d405587cb05c202943e3829f018a1f3c3dc81590abe00b41d78411081a11dc1f287cd0f922674028801d0f89029605587cb0056076c3de81e30fa202bc31087050f9e16cc1e287c50a8202943e440c58076067403584a709fe06ba055c02b015e0c52049c7b700ab03fc3e0402b80be003402a87cb05de1f2401580930f8d00ae02a87cb00be003417880b100561f3c1e28984812701543e586ef00aa1f2c04580210fa2024c0e2826105c601dc310870500a624bc4958297038a188438280531332127c1d78108812703743e040558f9e022c3108705001a032c3e382dd00aa0ebc1df83c307721f440e28093015606743dc87c10abe24640a6821f082210343e1821b0f660f8c23b8443025a1f3424c87c905f20d3428140ab8c421c140628035007a00ec3e2870f0f71024e3108705093e147c34b405581961f1c04581e70c421c1400685210f7200ec0ce80c5094e13fc36d818f00aa274a045c7bf0f9e033404587bb03aa032a045c0d10f961efc0668061001a032404582e105b61f443e481d900fe02c2045c7bf0116131c3e8408b8f7e024c04587bd038e18843828053019e01d449784e5018e03243e080cd00c2003407387c900fe02c40eb87c3042a02aa073c08b0f7a071c310870500a6033c03a858909ee055c071c3e50351033e3e080cf0f7d032606487be81bb03dc09787b281a31efc46e80cd819a032418a40cf92de03aa066c7c70f960b743108705053e03240498053019a1ef40fb87c103ae1f0c07583550391033600689f112c9032605781f4818b0a7c03540a587ca0c0c173803d054203740bb839707b9024e1d7802c81171efc0e981f481070b7414d890880c71f1c3dd81c100b20b6431487d105f60c043e487cd00ee098409c8911024a1edc07e8705052214a4254806c80b704943db405583ce1f4417d87c906021f3409c826100ee016416c815902ba1ee43de81bf01e22442017c509132500a63e08213043e087410d87b301ea1f0a011c38f0755008624980bb0e0a00843df87cf05ea1f0401180290f76066c0e0802d075e0ef43e383e1005e041c14e87c5074a1ee40a981851226127c258402f81c61f3400c863e805b0f7c3e7402981360efc0c9841f043e018c3d94023817e124a010c2f501820c5200dc1d5014900663db8705003200844f887be80330064006801b03b2254200cc01300520064015807f0f921f3c17187c7077a23aa010c05f00c21eec3e380f905c61f0c3e484830106008200dc7b70e0a1efc00d82d9001a02c401687bb00aa016c03182130f6e1c1400d808f05b200341be802f068626b43da80231299016e3e182510e0a006c048814d0f9e1ee41df81eb119a1b5a02ac7b70e0a00b43dd801b09060084017c0830f920b8c3e383d10572063a016c56301f2084c0bc87c2804326b43da808f01920d0c01180e08037078c0f287bb01f21f0a009c02f01161f1c06887b5019a033c00982d905d60ba417187d10f9a1f241a782b507d6110c23f80828027039c3d98137018a0084013800d01261f3401680130fa2043418080b1003602cc10c87b68037006c02d87b68037022c3e3801b0f761aac013802100261f4404987cd08ba1efc08280fd0e0a16dc1d780e70f6604dc02a810d128204b448d87c2820b004c3e8801b0f76024c3e68021004e016c3db80fd08ba1c140cd87be80b7004c3e8810d01ce1ecc09b80c50431004e04987cd005a03443da808b0f8e039c3d98137018a0084013800d00261efc1ba87cb020a1edc09085370e0a016c17c811d0f9104160168013127e1efa009c08b0f8e006c3dd83b101261f3401680e70f6604dc0108027032e004c09087b701fa0bcc38281170f9500b600d87bb01161f1c07387b3026e00b408287d107621c2c3e181d703ba1efc3de8197067e177c3e584eb0a5226ec15f87c911b21f12082c01b0f76039c3d98137018a) (q (ReplayFast.packedGroup 6 0x188402a8001000a000c003c7bf01860714016400380121eec000833d0f66001400387c300061ef427487b902b2006a001c0070f8600243dd8003067a1ecc310870502ba08ec3da857b006a00ec0b987b8800f001406087cb00121eec001833d0f6618843828001012202340e880070fa2019424f80b903e1002609980008007000409a80010122001404a86210e0a003400187c303861c543df87cb0052003a001c00101220072000c005000200643e3800900060094059400980561efc3108705033600243dd40038002188401580050186002c3e487b700321f1c19e87b30e0a00843dd8003093e130c4898541075e1b7c070400b867a1ecc31082e705ca004a001c7b700421eec19e87b30c421c14015800501861efc00080190f8e019400580030f8a23841d780ef0a39008601b800501361a3c310870500561efc258849f09de00f401087bc807b129c27f849f0a5600ac3df8037000200643e38005119a234c1d787d103de1f0c282808708ea0f8c205400980561efc00086210e0a002420e402b80020014060802b0f9500de0008213006e1eec015833d0f66001431087050f9602cc06087b70ac61efa01bc213011e0cf43d980050c421c1400487b900561f2c06087bf13ce12c2015c0190f8e009616f861680330cf43d980050c420b7417582e90f9602cc009c7d100321f32004c159000a026c0c787cf13be0efc0e587c68003000400487bb0026007633b833d0f66001404d86210e0a064c46887b9033a1efc3e780c1017a0f143e587b70a6e1f1a009c01d0056127c277833d0f66049c3da800100121eec30a80130f7e08ec3de86e100430554368401d800200243dd8615067a1ecc310870500a623fc001803b01ca1ee4109801c801300843df800900020cf43d980050c421c1430a8025024e04bc09087b50f9a1edc059802b093e244c03187c7022e1f440bc821312020502015c005067a1ecc09087b7016604bc3e686210e0a01b43558056804b00843df833d0f661884296870480430024000861500270cf43d98005017a1edc09086210e0a014c38f400980020cf43d980050c421c14029819b03321efc3e787b9018202f43e587b702421854259849f0012000c48540098c421c142cc80670f8a0a7c1d2804f0afa1f1a000c33d0f66001404e86210e0a014c3e1812d00021efc06087cb00121eec10a85870f9e00943dc400980021efc00487c3001f1884382847b0f7200ec002833d0f6603043e5812d00a624ec223815f0f7a07242518036800300243108705000206740cd80210f7205643dd40018c421c14029833d0f661f0c0968001125e139449080130f760854015800f06f1004e00486210e0a004c01d87b9003b0564002809b0319004e19e87b30f8604b4310870500a6000447f400b8c421c1401e801c800300243e1833d0f66001404d80750002002c3de80130f72056c010801d093e244c015814d0f7500ae10a81828043001404d86210e0a066c0c687ba803b188403287048027002419e87b30f861884382819d00261eec10a859c802712dc004c33d0f661f0c0968005012e18843828013042600743dd802100ea01dc00487bd0f92057402e87c50afe1ee401587cb018201843df402b802601d43de815d00ee1f2400280970afe1ee40048213067a1ecc310830300561efc061805b093e130c1bc405b800a027402d406181be241c258405d804200240008213067a1ecc09680050c421c1402e87bf01821f2c15089bf00cd017601080730f6a01dc3e480750f7a0024109833d0f6604b4002805d01661edc0a580de80bb084c19e87b303e2188438282a1000a027429c87cf13821f041dc845b0436110c1848351056e09c2010c213067a1ecc0968005013618843828053096624bc24f892b00c200ac02e87bf0f8a00840ce87cf0f72277c29087c7075e020a030c0050c421c1402987cb016603043db81230f7d017619e87b3025a18843828053000a12cc24f809d012e0254009830300561efc06187c10436088402887b900b702dc09f87c680a30564133402b8c4200a43824025804a12cc49780e5093e1394001800f0b32019c0c387c5053e0ebc46f87c6804b001406087cb067a1ecc310870500ea00243de80df014e0f043e284a50b31007619e817d0b7d0016002802b0f8e014402e4005800a1f2c02d802b0f8e022c00e87bb03821884382819b004a1f1401e82a100d204a403b83af0131009601287bd00fa00143e5805b00561f1c030808b003a1eec0e086210e0a014c006826300d624bc03b87c905ee26c405887c303be1c3401587c700ee1f2417b88de80d700943de807d000a1f2c01587c700c2022c006806b053226c405887c303be1c32035c4e50c421c14029808b00b600743dd81c100561f1c17b87c900ee12d4268819b015e00943de800d00d61f0c0378475049e084c11d81830f6a003c0a1810a80df022c00e87bb03821884382805300b600ac3e382f70f9201dc25e851105fe1f4405780250f7a103c1f1832d066a058a035c08b003a1eec0e086210e0a014c01587c705ee1f240cd82fd0f9a26dc27d81ef0125009600287cb00b600ac3e3808b003a1eec0e086210e0a066c029807502ae19144de892f075e13dc25180210f8a098c2a089e10f92038c3e84021807a0a840354005804200ac3e386210e0a) (ReplayFast.packedGroup 6 0xf84049888301fe0404426847904a20874442406f822e023c0368175023a1a040378092823b0e6c08b408f811e190a08bc08302ea045c04940af866a0cb4057411b85921a7a08bc5c5022e170c23e865e822f19542e1867481f303e40064115880a11dc4d082a30695044e126848681cf039c35b4065888210e4032404d8ada15ac2a288cf0099043633781e90d65042e3f38711053a1f9202cc05300b21e2a083c8070e420a7440240e78ca607a433940e3856214fa005c159001502661418285013102b61ed887c812707cc1f0887c812305bc1c4406f83d21972036c06d123a18f2036c16d02e2190a02ec28d086e1baa02ac1070cde101c2f9404d84be01341a34025804a00342398054805b017447a402587d20094006806d005a01bc1cd832901b2199a037c06f0c8100b604985f4804b0fa401283ff07360c4c016827d0c75009623183ff004a00b2037c65b012201ba016c445005a1094211858081270e6c2f5409188020ffc32d402b872a00aa045c1270115023e1cd863c80df05b41cf402584fa1a32006c00d004a01bc247838d01a6023a012c023001a0094209806904ca1212012c4650aea153c2b6853d0a020fa401182730126042c0128435092a02b2026c4050b3d00360378063001a0fa402680e2801b01341f4800c809b11c4026402980521a0a047c44508ca023c04840e381220dec1dd40918122082c235846904ae0c44267400d801a11841348469044e1204203863480cb0624118404d80ca017c07180d90099038e032828700bd00ae102802a81a7080c2c740bd8cba100c344406f80de038433f806f80de1144055c45f0ada140405581fd0cde12742f940ab8c9e12742f4406f88a2117c2b6853d0d0a1a2432e80d30d19009622284650ada0094231853300de082c234869b004609cc34985fb0cba1a2418382c4804b11b434985fb0cba0094344406f80de02ac105409388ca15b429e80e30125027e22c809e812702f404980e6815b02b4334410b864e03bc13486f0815b17cc3388663015a1992084c3bd11ca2682083c67106c219ba041c0830cad041620985a28107020c35c40f9850608e2077c6d5080619ba071c63d08061922067c0e306be0da432540cb8aba03bc06740a9850a0eaa047c0cb015215b42b7808e81ef03dc1b4835f0cd503de2f6835b0bdd008615682b10041027604e838081e30b5416b40e58ea603c442c40dd823e0392068c0dd01a103d61e2803681e30a7442d406d80da19cc20186d881d70af41ea4001860a1c2414e8115000203ac08987ee81df0a8414f88aa81d71fcc14e87f481d3229c452829d0ef9039e1348650819f1dfc14d8780806f00dc06782890f1d03963c988c9053e230a067c8cb05361e22047c08f019e1842071c5e506b6178a068c5ff06be1ac2066c0cd0d52038c06680d081c711a410580cd0935038606386a2819b033434d845108be15b428080e103fa038c066869b08a2117c2b6850101c207f42f340e3893a1932070c5f1086e19b2066c45108d2032407083fd019a1972070c0c908c103761b480dc811f0fec04740df87fa1972066c469076a0ff406685f281bb0d6c30040d388060d9c13b809280270164009403d84ee00f2048c20b0122133a068c6a506c21a8a067c35f0d9d033626e83fd01b20b2c33040cb8196188c1b3861881970da41b586d28193032431283650dc903261b083690c5d031e21b85fc8127024c216832680bf017c34d405b80b617dc1b2868a818b0e8c00a40bd817a193a060c38f0a31002e4e0800a815b0524291409d813a02b40a840bd86c20d9c32340b981fe03cc116408f8bb2023c30e40b7889a0d641b7831680b70da402d40b38dce01542ea83690c5902c60be819e815f09bc1db40ab81560dac1b286be8157182c1b1860880670ac40344015802a00ca046c0150119029e00a82ee814b0054133409f802a0c6a04dc0150b21026600a8534812f1b0c365860f086e1a12049c417084e1182037c4670d9a01bc23486c10c1a1a6c06c809880df024c037837b012d01be049845506f61224049837b08aa0c7c04d838f00de08dc07b89cc8137024c1bd80930136025e2298413012e122a04dc3d908aa0d4c07b8702813311bc234846d0d360ca43644097849a08cc037c6850d5a08fc217809701a6083c280851300de095204bc6ff0d860364307409388d61b12048c423085a112a047c46b06b902361c8831a811701cc25040898cfa07a435d408383d219ea019c3210065013631983fb0c35012e025804d075501be356860f02921b1a036c40107fe19a202ec05d0ad901ae244854f06da0e0a034c4131321019e21983b280cb1bac1fd86d480c70f7c0a3406185f60aca02fc3fb0d11017629e854280b70d842fc40578dea0a9c31b40558c621a5437384070ded01461b4811a809f0f4420d403d88920b0a01dc401029d00de4fa88be805b118422f842b13a100ae0c4816680531ad406c8606804b100c2e5402187ea0fbc0ef841e803b0dec18f899e803712340424019871e001c0118005918a056c0248004802701dc2e4400f81d2080c125400d8846082a005c53107e1002602f8050800f0ac41fa40058112026c05a82cf0359000e15789908003000c10980090f760cf43d98001000a001c23d87b909d21c4a003c62100aa000400380048007))) (q (ReplayFast.packedGroup 6 0x140400081fb0132008c0b4809c800300ec0198003074a05a41c9858f001e116c22181f301da00042e68097000a137c032811f002a012407f80c301e1001600384650aee145c2b984ed0ada14f4280808d047e0014185828f00621b9434980690b2e0dcc1b88039005a010c13d8275041a03540ff8010800b017c37882530052150a001c033005600ea000c03b006600ac01d80330726000410182bc800300ec01980070182000c18a80b5000a238c00783a502d200fc1c0895500a20c0c04b84650ae613b404689a5088203ec023817d033e017c08780b70002023c3014047807600cc00383930716101423285770a2e137c11f803100be094c35d401f803e03e201fc009006500ee01d808109ba10dc2f983fd0c6500ee01d80c904d100ee232856d0a02001c0468445095a00ec0648550807710bc2348679092a089a017c3a1138e007c04d401b80a6006a015c38f0b9a018c07c802f0056027a01cc1c5039e067a019c08101c2001c28380aa804f07a43344025812e00dc187894f01b9003e379804f0d21002e2b685770a02145c10881111285001e22a800b019a001c126820309be02240f18038801701b400784650ada1404003806302d200641c7820d03f6002c12684de801f001c031816900320e64063803a800f1154003838d001e104c1fb81051342006401283d704d60bdc0d5809f005e016c0b4833103f602ba012c027001f020406684650aee145c2ba854f0426032423a802500d210dc3598149070623cc12c83850262070c2dc84f5001d009631984650ada032422284690aa20ff402a400781660094232856d01921114003802508aa00cc37286b300d6032431180910bc500ce01284650ada025c06489a708da00fa012c097019211942b685530a7a02cc00c804704f213c421b832708620e740b4816f004a00cc2f24047814219ba01fc0c9088a15441fc805d010100ee1cc86a2806f0e3401d894f074d00d64a38060801f0b7c007402f81520032013c45b049a171a004c00900ed007601e86dc8037007426d4011803a243a007c01d0b11002622d8203078a01cc1f081f3012e003c0048074801f0f841df808300e60ee4101800d0472004403d807d004e025403f85ab047a011c02582d3047e0894232820b0aee145c0078079020500461f08073001a08e414283b901f2062404f400f819e03dc26580d080130e5c1df83c5031606240be845b0406084c0b48585138e251408f800902e6041c01b88bd006a0124085801b00b2003c01f85a31342004405380bf005d00fe1e2810b03e6021c26283c5020e084c038802f81ca040c01f8225095600bc45a407188b6080c0494059878a0efc45e845b0406084c175829d00e201644508225036220ac25c809301c9006e232857309da06840464011836a004437e87890f16082c12e83250582046400d8280802306d403887011172082c19282c10232021425784c10a360a0400880da80e30714101821305d60a7402c8225047620ac045807080b3007402c8213045622cc079812301c901d64e380748107080c041841880e7025c33d820300e60202041c387067612fa03bc2030a2901d62c2811f001203a2039c08300da07cc2ee808d02d601cc43b86f90b0a056408f845b071a029415e80e880e70ebc1ef88a880e32114421829d0e89014605d88fd124608e2027c6e3086e18aa01dc45913d900762ed832b0bb611942b588cf007600740b48051009e05a427c85b500e201d405881b680a313e42da807100ea16a40db81e90b4100ee27c85b500e2173c01d85a90376168201dc5cf09f216d40388075009e00ec0dd859a809f169c03984d900e2014200ec4d900e601c405c84f90b6a01c403a801d0b5a15542d0401d809e176c006854500e601dc48180a3003a1702051c5e100ee01cc2a289030bb6003402785bb0b81013e02785db0ba60f9c248855a809f174c02785db0146156c2b788f50bc1028e2ed80cd009e02f42e8807300ee173c2f088f50ada15141018419063e028a05ec07700ea0b342f0404f817a15b42ed80cd08ae03b4101824d09be03141bd8341009e0e1a062c54500e601dc051c0a30b8102f623285da8173169c2d4805180a21652058c1e90119028e48185bc81430e6c040407f80fa01fc05080a307e501861f8806107e902b604c80c480cf113c22f856d0ae614042ac8067041902761068080812703f405c809d01e9023e0f48670811b190c32b864f086e17a2044c4570225020600c869e8007105400140698192101c37240078d3611a41d64005871e001c0ad80e3133a001202fc0890cb100ae0d5802a80b716341d4403d8806125a00cc5fb00da00f434d838f0d1a0064348869308ca01bc350868108aa01aa01ec3e300b5006601e869b08d2006402f868d0d120d9c105403d8d1a00643448367007a1a8405e8268807b01b400c800d02d21a2405e865d007a257c03481a50d3223dc2fd856d010206e201ec019017a1a4c3468689054600f404b401980b6007402d806d071e16bc00c828505060c7c01084590119016e02d869b08d2037c105406f86320132035c1491336119411f806b0ae901b608b801782ea07cc03680e70ce61adc329869502d60e6405686a708b6119419880170ae607ec11f822909da02c2036c11702ea07cc036808f00de197433183990cc2) (q (ReplayFast.packedGroup 3 0x7a42658943034609041218041003606dc26a88d4800b02340b5856d0a0208340ff8201086a08442bb85170a8a000401d80d901ae1ba435986f10996002c120824306920454009806680070154046816b08ca15b42808211000e0834217856f088a0fa400e8269007a03bc06c861a800301b401d85cd0066116c1c98001028e25f402d8003015a02640c480ea8007116c0128987043600da000c03b00660e4c0698001001a000c02283a500760e4c0078109061e025c232856d0a7a00ec046800703e6032c086805f09c201bc01386ae80070004006803b00660e4c00f802f0069000601980090076173401984650ada) (ReplayFast.packedGroup 2 0x40800100060234002816b04221404289800712850006000811a800f000402b400580021ae2001c67b0003006400b8055011a05ac232856d0a02084410681ff040210a421a85770a2e15ac467857309da151427c803b071e00041f1800700060adc010800f087a001431c8605009a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15107 : (runProg 6 (evenMask 217) (s15107,get4 s15107 0) p15107).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h8 h28 h30 h52 h56 h64 h76 h84 h90 h93 h94 h107 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have good : Claims4 f s15107 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z7121,(R u1 Z4 1),(R u1 Z4 1)⟩,(R u57 Z1245 57),(R u62 Z2790 62),(R (R Z4983 u78 78) u96 96)⟩,⟨⟨Z267,(R Z7526 u28 28),Z267,Z267⟩,Z1737,Z3256,(R (R (R (R Z5349 u56 56) u90 90) u96 96) u120 120)⟩,⟨(R u108 (R u76 Z592 76) 108),(R u71 Z2023 71),Z3564,(R Z6543 u28 28)⟩,⟨Z935,(R (R Z2475 u44 44) u64 64),Z3876,Z6832⟩⟩,⟨⟨⟨(R u65 Z25 65),Z7208,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1376,Z2877,(R (R Z5015 u78 78) u106 106)⟩,⟨⟨(R u71 Z325 71),(R Z7644 u28 28),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1831,Z3352,(R (R (R Z5416 u56 56) u90 90) u120 120)⟩,⟨(R u7 Z710 7),(R u121 (R u107 Z2123 107) 121),Z3644,(R Z6738 u28 28)⟩,⟨(R (R Z994 u28 28) u52 52),Z2590,(R (R Z4151 u84 84) u106 106),Z6866⟩⟩,⟨⟨⟨(R u1 Z43 1),Z7300,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1562,(R u121 Z2963 121),(R (R Z5077 u84 84) u90 90)⟩,⟨⟨(R u71 Z370 71),(R Z7751 u28 28),(R u71 Z370 71),(R u71 Z370 71)⟩,Z1942,Z3415,(R (R Z5668 u100 100) u106 106)⟩,⟨(R u71 Z748 71),(R u107 Z2241 107),Z3713,Z6764⟩,⟨(R u7 Z1135 7),Z2647,(R (R Z4639 u56 56) u120 120),(R Z6891 u28 28)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z7461,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u1 Z1672 1),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z5219 u56 56) u86 86) u120 120)⟩,⟨(R (R Z515 u12 12) u43 43),(R u7 Z1987 7),Z3498,(R Z5764 u106 106)⟩,⟨(R u65 Z853 65),(R u62 Z2360 62),Z3823,(R Z6791 u52 52)⟩,⟨(R u71 Z1172 71),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R Z4727 u56 56) u120 120),Z6964⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z7132 u28 28),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u121 (R u93 Z1279 93) 121),Z2839,(R (R Z4991 u78 78) u100 100)⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z7547,(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,(R (R Z1762 u100 100) u106 106),(R (R Z3260 u125 125) u128 128),(R (R (R Z5370 u56 56) u90 90) u120 120)⟩,⟨Z621,(R (R Z2053 u8 8) u56 56),Z3606,Z6715⟩,⟨Z958,(R u57 Z2512 57),Z3881,(R Z6840 u28 28)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z7243,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1389,(R u57 Z2941 57),(R Z5032 u78 78)⟩,⟨⟨(R u71 Z329 71),(R (R Z7695 u28 28) u52 52),(R u71 Z329 71),(R u71 Z329 71)⟩,Z1894,Z3359,(R (R Z5503 u56 56) u120 120)⟩,⟨(R u7 Z719 7),(R Z2159 u44 44),Z3651,Z6743⟩,⟨(R Z1049 u29 29),(R (R Z2608 u118 118) u122 122),(R (R Z4215 u86 86) u106 106),(R Z6872 u52 52)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7404,(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1579 u29 29),(R u62 (R u57 Z2971 57) 62),(R (R (R Z5145 u56 56) u84 84) u120 120)⟩,⟨⟨(R u1 Z392 1),(R (R Z7761 u28 28) u52 52),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1954,Z3427,(R (R Z5703 u100 100) u124 124)⟩,⟨Z774,Z2320,Z3756,Z6774⟩,⟨(R u7 Z1143 7),Z2652,(R (R (R Z4662 u56 56) u112 112) u120 120),Z6895⟩⟩,⟨⟨⟨(R Z164 u8 8),Z7471,(R Z164 u8 8),(R Z164 u8 8)⟩,(R u65 Z1695 65),(R u62 (R u57 Z3129 57) 62),(R (R (R Z5265 u56 56) u86 86) u120 120)⟩,⟨(R u76 Z525 76),(R u7 Z1995 7),Z3505,(R (R (R Z5780 u56 56) u106 106) u120 120)⟩,⟨Z864,(R u62 Z2367 62),Z3854,Z6807⟩,⟨Z1193,Z2745,(R (R (R (R Z4918 u56 56) u78 78) u84 84) u120 120),Z7046⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z7152,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R Z1314 u28 28) u30 30),(R Z2850 u56 56),(R (R Z5002 u78 78) u106 106)⟩,⟨⟨(R u7 Z316 7),(R Z7586 u52 52),(R u7 Z316 7),(R u7 Z316 7)⟩,(R Z1787 u43 43),Z3319,(R (R (R Z5394 u56 56) u90 90) u120 120)⟩,⟨Z653,(R (R Z2078 u100 100) u112 112),Z3613,(R Z6721 u28 28)⟩,⟨(R Z967 u84 84),(R u121 Z2542 121),(R Z3947 u112 112),(R Z6845 u28 28)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z7258,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1393,(R u57 Z2945 57),(R (R (R Z5044 u56 56) u78 78) u120 120)⟩,⟨⟨(R u71 Z333 71),(R Z7725 u52 52),(R u71 Z333 71),(R u71 Z333 71)⟩,Z1905,Z3380,(R (R Z5609 u96 96) u106 106)⟩,⟨(R u7 Z725 7),(R u108 (R u107 Z2221 107) 108),Z3670,Z6751⟩,⟨Z1079,Z2632,(R Z4342 u112 112),(R Z6881 u52 52)⟩⟩,⟨⟨⟨Z88,Z7418,Z88,Z88⟩,Z1614,(R u57 Z3022 57),(R (R Z5156 u84 84) u106 106)⟩,⟨Z436,(R Z1973 u118 118),Z3443,(R (R Z5710 u106 106) u112 112)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z2339,Z3763,Z6782⟩,⟨(R u7 Z1149 7),Z2658,(R (R Z4699 u56 56) u120 120),Z6900⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z7494,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u65 Z1703 65),(R u62 Z3191 62),(R (R (R (R Z5295 u56 56) u86 86) u112 112) u120 120)⟩,⟨(R u76 Z577 76),(R u71 Z2010 71),Z3519,(R (R (R Z5787 u56 56) u106 106) u120 120)⟩,⟨Z882,Z2415,Z3861,Z6811⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R Z2767 u118 118) u125 125),(R (R Z4933 u78 78) u86 86),Z7061⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7165 u52 52),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1368,(R Z2873 u120 120),(R Z5008 u78 78)⟩,⟨⟨(R u71 Z320 71),Z7607,(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1814 u100 100),Z3328,(R (R (R Z5409 u56 56) u90 90) u120 120)⟩,⟨Z670,(R u57 Z2089 57),Z3620,Z6732⟩,⟨Z973,(R Z2581 u52 52),(R (R Z4094 u78 78) u112 112),Z6851⟩⟩,⟨⟨⟨(R u1 Z37 1),Z7275,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u93 Z1485 93),(R u121 Z2956 121),(R (R (R Z5055 u56 56) u78 78) u120 120)⟩,⟨⟨(R u71 Z366 71),(R Z7741 u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,Z1925,Z3386,(R (R (R (R Z5650 u56 56) u96 96) u120 120) u124 124)⟩,⟨(R u71 Z740 71),(R u107 Z2226 107),Z3689,Z6758⟩,⟨(R Z1101 u30 30),Z2643,(R (R (R Z4577 u56 56) u106 106) u120 120),Z6887⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z7445 u28 28),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u121 (R u107 Z3058 107) 121),(R (R (R Z5191 u56 56) u84 84) u120 120)⟩,⟨Z459,Z1977,Z3452,(R (R Z5740 u56 56) u120 120)⟩,⟨(R u65 Z840 65),(R u62 Z2351 62),Z3789,Z6786⟩,⟨(R u71 Z1165 71),(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z4722 u56 56) u120 120) u124 124),Z6925⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z7515,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1726,(R Z3232 u64 64),(R Z5309 u86 86)⟩,⟨(R u108 (R u76 Z585 76) 108),(R u71 Z2018 71),Z3528,(R (R (R Z5866 u56 56) u120 120) u124 124)⟩,⟨(R (R Z914 u84 84) u90 90),(R u107 Z2438 107),Z3866,Z6822⟩,⟨(R (R (R (R Z1234 u84 84) u86 86) u96 96) u120 120),(R u62 Z2777 62),(R (R (R Z4945 u78 78) u90 90) u112 112),Z7090⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z7123,(R u1 Z5 1),(R u1 Z5 1)⟩,(R u121 (R u93 Z1274 93) 121),(R u62 Z2792 62),(R (R (R Z4984 u78 78) u96 96) u112 112)⟩,⟨⟨(R Z268 u8 8),(R (R Z7529 u28 28) u52 52),(R Z268 u8 8),(R Z268 u8 8)⟩,Z1744,Z3257,(R (R Z5351 u90 90) u96 96)⟩,⟨(R u76 Z593 76),Z2030,Z3566,(R (R Z6563 u28 28) u52 52)⟩,⟨Z938,(R (R Z2477 u44 44) u64 64),Z3877,Z6834⟩⟩,⟨⟨⟨(R u65 Z26 65),Z7210,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1381,(R u57 Z2938 57),(R (R Z5017 u78 78) u106 106)⟩,⟨⟨(R u71 Z326 71),(R Z7645 u28 28),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1871,Z3353,(R (R (R Z5470 u56 56) u106 106) u120 120)⟩,⟨(R u7 Z713 7),(R u121 (R u107 Z2125 107) 121),Z3645,Z6740⟩,⟨(R (R Z996 u28 28) u52 52),Z2596,(R (R Z4162 u84 84) u112 112),(R Z6867 u52 52)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z7354 u28 28),(R u1 Z44 1),(R u1 Z44 1)⟩,Z1563,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120)⟩,⟨⟨Z386,(R (R Z7752 u28 28) u52 52),Z386,Z386⟩,Z1945,Z3422,(R (R (R (R Z5669 u56 56) u100 100) u106 106) u120 120)⟩,⟨(R u71 Z749 71),Z2295,Z3715,Z6766⟩,⟨(R u7 Z1137 7),Z2648,(R Z4650 u112 112),Z6892⟩⟩,⟨⟨⟨Z141,Z7463,Z141,Z141⟩,(R u65 Z1689 65),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R (R Z5244 u56 56) u86 86) u96 96) u120 120)⟩,⟨(R (R Z518 u12 12) u43 43),(R u7 Z1990 7),Z3500,(R (R (R Z5765 u56 56) u106 106) u120 120)⟩,⟨(R u65 Z854 65),(R u62 Z2362 62),Z3824,Z6792⟩,⟨(R u71 Z1174 71),Z2719,(R (R (R Z4911 u78 78) u84 84) u106 106),Z6985⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z7138,(R u1 Z13 1),(R u1 Z13 1)⟩,(R u121 (R u93 Z1280 93) 121),(R Z2847 u56 56),(R (R (R Z4995 u78 78) u100 100) u112 112)⟩,⟨⟨(R Z295 u78 78),(R Z7550 u52 52),(R Z295 u78 78),(R Z295 u78 78)⟩,Z1765,(R Z3263 u125 125),(R (R (R Z5375 u90 90) u106 106) u112 112)⟩,⟨(R Z625 u29 29),(R (R Z2054 u8 8) u56 56),Z3609,Z6716⟩,⟨Z961,(R u57 Z2518 57),(R Z3903 u84 84),(R Z6841 u28 28)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z7249 u28 28),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1390,(R u57 Z2942 57),(R (R (R Z5033 u56 56) u78 78) u120 120)⟩,⟨⟨(R u71 Z330 71),Z7705,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1897,Z3372,(R (R Z5507 u56 56) u120 120)⟩,⟨(R u7 Z720 7),(R u108 (R u107 Z2216 107) 108),Z3661,(R Z6746 u52 52)⟩,⟨(R u93 Z1067 93),(R (R Z2611 u118 118) u122 122),(R (R (R Z4244 u56 56) u86 86) u120 120),Z6875⟩⟩,⟨⟨⟨(R u65 Z69 65),Z7406,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u93 Z1591 93),(R u62 (R u57 Z2972 57) 62),(R (R Z5149 u84 84) u106 106)⟩,⟨⟨(R u1 Z398 1),(R Z7830 u52 52),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1957,Z3428,(R (R (R (R Z5705 u56 56) u100 100) u120 120) u124 124)⟩,⟨(R (R Z779 u8 8) u12 12),Z2321,Z3759,(R Z6777 u52 52)⟩,⟨(R u7 Z1145 7),Z2655,(R (R Z4666 u112 112) u124 124),Z6896⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z7472 u52 52),(R Z165 u12 12),(R Z165 u12 12)⟩,(R u65 Z1698 65),(R u62 (R u57 Z3130 57) 62),(R (R Z5269 u86 86) u106 106)⟩,⟨(R u107 (R u76 Z526 76) 107),(R u7 Z1996 7),Z3506,(R (R (R Z5783 u56 56) u106 106) u120 120)⟩,⟨Z875,(R u62 Z2368 62),Z3858,(R Z6808 u28 28)⟩,⟨(R Z1203 u8 8),Z2757,(R (R Z4926 u78 78) u86 86),Z7048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z7153,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1341,Z2862,(R Z5004 u78 78)⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R Z7590 u28 28),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,Z1788,Z3322,(R (R (R (R Z5400 u56 56) u90 90) u112 112) u120 120)⟩,⟨Z654,(R (R Z2079 u100 100) u120 120),Z3615,Z6724⟩,⟨(R Z968 u84 84),(R u121 Z2544 121),(R (R Z3963 u56 56) u120 120),(R (R Z6846 u28 28) u52 52)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z7265,(R u65 Z34 65),(R u65 Z34 65)⟩,(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R u57 Z2946 57),(R (R (R Z5051 u56 56) u78 78) u120 120)⟩,⟨⟨(R u71 Z362 71),(R Z7733 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,Z1919,Z3382,(R (R (R (R Z5614 u56 56) u96 96) u106 106) u120 120)⟩,⟨(R u71 Z733 71),(R u108 (R u107 Z2222 107) 108),Z3672,(R Z6754 u28 28)⟩,⟨Z1088,(R Z2634 u52 52),(R (R Z4442 u96 96) u112 112),Z6884⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z7427,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u121 Z3055 121),(R (R (R Z5180 u56 56) u84 84) u120 120)⟩,⟨Z440,(R (R Z1974 u110 110) u118 118),Z3445,(R Z5713 u106 106)⟩,⟨(R u1 Z814 1),(R (R Z2342 u110 110) u125 125),Z3776,(R Z6783 u28 28)⟩,⟨(R u71 Z1158 71),Z2659,(R (R Z4711 u56 56) u120 120),Z6910⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z7496,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1712,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R (R Z5300 u56 56) u86 86) u120 120)⟩,⟨(R u108 (R u76 Z579 76) 108),(R u71 Z2012 71),Z3521,(R (R (R Z5835 u56 56) u120 120) u124 124)⟩,⟨(R (R (R Z911 u84 84) u86 86) u90 90),Z2417,Z3862,Z6812⟩,⟨(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120),(R (R Z2769 u118 118) u125 125),(R (R (R (R Z4934 u56 56) u78 78) u86 86) u120 120),Z7074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z7181,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1369,(R Z2874 u120 120),(R (R (R Z5009 u56 56) u78 78) u120 120)⟩,⟨⟨(R u71 Z321 71),Z7613,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1819,Z3333,(R (R (R Z5412 u56 56) u90 90) u120 120)⟩,⟨(R Z677 u30 30),(R u57 Z2091 57),Z3635,Z6733⟩,⟨Z976,(R Z2582 u52 52),(R (R Z4127 u84 84) u90 90),Z6858⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z7276 u52 52),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u93 Z1487 93),(R u121 Z2957 121),(R (R (R Z5063 u84 84) u86 86) u106 106)⟩,⟨⟨(R u71 Z367 71),(R Z7743 u28 28),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1928,Z3388,(R (R (R Z5651 u56 56) u96 96) u120 120)⟩,⟨(R u71 Z742 71),(R u107 Z2228 107),Z3696,Z6759⟩,⟨(R Z1102 u30 30),Z2644,(R (R (R Z4578 u56 56) u106 106) u120 120),Z6888⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z7446 u28 28),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1659,(R u121 Z3059 121),(R (R Z5197 u86 86) u90 90)⟩,⟨(R Z462 u12 12),(R u7 Z1981 7),Z3469,(R (R Z5747 u56 56) u120 120)⟩,⟨(R u65 Z843 65),(R u62 Z2354 62),Z3805,Z6787⟩,⟨(R u71 Z1167 71),(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z4723 u56 56) u120 120) u124 124),Z6938⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z7517,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1727,(R Z3233 u64 64),(R (R (R (R Z5310 u56 56) u86 86) u120 120) u124 124)⟩,⟨(R u108 (R u76 Z588 76) 108),(R u71 Z2019 71),Z3545,(R (R Z5870 u56 56) u120 120)⟩,⟨(R (R (R Z916 u84 84) u86 86) u90 90),(R u107 Z2439 107),Z3868,Z6824⟩,⟨Z1235,(R u62 Z2780 62),(R (R (R (R Z4949 u56 56) u78 78) u90 90) u120 120),Z7100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z7129 u28 28),(R u1 Z6 1),(R u1 Z6 1)⟩,(R u121 Z1276 121),Z2825,(R (R (R (R Z4988 u56 56) u78 78) u96 96) u120 120)⟩,⟨⟨(R Z269 u8 8),(R Z7537 u52 52),(R Z269 u8 8),(R Z269 u8 8)⟩,Z1757,(R (R Z3258 u125 125) u128 128),(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120)⟩,⟨Z599,Z2035,Z3568,Z6713⟩,⟨Z940,(R (R Z2480 u44 44) u64 64),Z3878,(R Z6837 u52 52)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z7220,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1384,(R u57 Z2939 57),(R (R (R (R Z5018 u56 56) u78 78) u106 106) u120 120)⟩,⟨⟨(R u71 Z327 71),(R Z7689 u28 28),(R u71 Z327 71),(R u71 Z327 71)⟩,Z1885,Z3355,(R (R (R Z5491 u56 56) u112 112) u120 120)⟩,⟨(R u7 Z714 7),Z2154,Z3647,Z6741⟩,⟨Z1023,Z2602,(R (R Z4182 u84 84) u124 124),Z6868⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z7355 u28 28),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1574 u29 29),(R u62 (R u57 Z2966 57) 62),(R (R (R Z5086 u84 84) u90 90) u124 124)⟩,⟨⟨Z387,(R Z7753 u28 28),Z387,Z387⟩,Z1950,Z3424,(R (R (R Z5684 u56 56) u100 100) u120 120)⟩,⟨(R u71 Z751 71),Z2310,Z3735,(R Z6769 u28 28)⟩,⟨(R u7 Z1139 7),Z2649,(R Z4654 u112 112),Z6893⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z7468,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,(R u65 Z1692 65),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z5255 u56 56) u86 86) u100 100) u120 120)⟩,⟨(R Z519 u43 43),(R u7 Z1992 7),Z3501,(R (R (R (R Z5771 u56 56) u106 106) u112 112) u120 120)⟩,⟨(R u65 Z856 65),(R u62 Z2364 62),Z3825,(R Z6804 u52 52)⟩,⟨(R u71 Z1175 71),Z2735,(R (R Z4913 u78 78) u84 84),(R Z6993 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z7145,(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R Z1310 u28 28) u30 30),(R Z2848 u56 56),(R (R Z4998 u78 78) u100 100)⟩,⟨⟨(R u7 Z314 7),Z7581,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1768,Z3317,(R (R (R (R Z5379 u56 56) u90 90) u106 106) u120 120)⟩,⟨(R u93 Z644 93),(R (R Z2055 u8 8) u56 56),Z3610,Z6718⟩,⟨(R Z964 u84 84),(R u121 Z2535 121),(R Z3923 u96 96),(R Z6842 u28 28)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z7250 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1391,(R u57 Z2943 57),(R (R Z5036 u78 78) u112 112)⟩,⟨⟨(R u71 Z331 71),Z7707,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1899,Z3373,(R (R (R (R Z5595 u56 56) u96 96) u100 100) u120 120)⟩,⟨(R u7 Z722 7),(R u108 (R u107 Z2217 107) 108),Z3663,Z6748⟩,⟨(R Z1072 u86 86),(R (R Z2612 u118 118) u122 122),(R (R Z4275 u90 90) u106 106),(R Z6876 u52 52)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7409 u52 52),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u93 Z1592 93),(R u57 Z3019 57),(R (R Z5153 u84 84) u106 106)⟩,⟨(R u65 Z430 65),Z1963,Z3430,(R (R (R Z5706 u56 56) u100 100) u120 120)⟩,⟨(R (R Z780 u8 8) u12 12),Z2332,Z3760,Z6779⟩,⟨(R u7 Z1146 7),Z2656,(R Z4670 u112 112),Z6898⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z7474,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,(R u65 Z1700 65),(R u62 Z3181 62),(R (R Z5273 u86 86) u106 106)⟩,⟨(R u107 (R u76 Z529 76) 107),(R u7 Z1997 7),Z3512,(R Z5785 u106 106)⟩,⟨Z877,Z2401,Z3859,Z6809⟩,⟨(R (R Z1205 u8 8) u56 56),Z2761,(R (R (R Z4927 u78 78) u86 86) u106 106),Z7050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z7156 u52 52),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1358,Z2863,(R (R Z5005 u78 78) u112 112)⟩,⟨⟨(R u71 Z318 71),(R Z7592 u28 28),(R u71 Z318 71),(R u71 Z318 71)⟩,(R Z1790 u43 43),Z3326,(R (R (R Z5405 u56 56) u90 90) u120 120)⟩,⟨Z657,(R (R (R Z2081 u100 100) u112 112) u120 120),Z3616,Z6726⟩,⟨Z969,(R u121 Z2548 121),(R (R Z4055 u78 78) u86 86),(R Z6847 u28 28)⟩⟩,⟨⟨⟨Z35,Z7267,Z35,Z35⟩,(R u94 (R u93 Z1475 93) 94),(R u57 Z2947 57),(R Z5053 u78 78)⟩,⟨⟨(R u71 Z364 71),(R Z7734 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1923,Z3384,(R (R Z5616 u96 96) u106 106)⟩,⟨(R u71 Z736 71),(R u108 (R u107 Z2223 107) 108),Z3675,Z6756⟩,⟨Z1092,Z2640,(R (R (R Z4459 u56 56) u96 96) u120 120),Z6885⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z7437,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u121 (R u107 Z3056 107) 121),(R (R Z5181 u84 84) u124 124)⟩,⟨Z450,(R (R Z1975 u110 110) u118 118),Z3446,(R (R (R Z5714 u56 56) u106 106) u120 120)⟩,⟨(R u1 Z817 1),(R (R Z2345 u110 110) u125 125),Z3778,Z6784⟩,⟨(R u71 Z1161 71),Z2663,(R (R Z4712 u56 56) u120 120),Z6912⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z7499 u52 52),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1714,Z3211,(R (R Z5301 u86 86) u124 124)⟩,⟨(R u108 (R u76 Z581 76) 108),(R u71 Z2013 71),Z3522,(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124)⟩,⟨(R (R (R Z912 u84 84) u86 86) u90 90),(R Z2423 u43 43),Z3863,Z6813⟩,⟨(R (R (R Z1231 u84 84) u86 86) u120 120),(R (R Z2770 u118 118) u125 125),(R (R Z4941 u78 78) u90 90),Z7075⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z7195,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1372,(R Z2875 u120 120),(R (R Z5013 u78 78) u106 106)⟩,⟨⟨(R u71 Z322 71),(R Z7616 u52 52),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1822,Z3337,(R Z5414 u90 90)⟩,⟨Z705,(R u57 Z2093 57),Z3641,Z6735⟩,⟨Z982,(R Z2584 u52 52),(R Z4131 u84 84),(R Z6861 u52 52)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z7285 u52 52),(R u1 Z39 1),(R u1 Z39 1)⟩,(R (R u93 Z1499 93) u125 125),(R u121 Z2961 121),(R (R (R (R Z5070 u56 56) u84 84) u86 86) u120 120)⟩,⟨⟨(R u71 Z368 71),(R Z7747 u28 28),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1931,Z3390,(R Z5655 u100 100)⟩,⟨(R u71 Z745 71),(R u107 Z2232 107),Z3708,Z6761⟩,⟨Z1129,Z2645,(R (R (R Z4579 u56 56) u106 106) u120 120),Z6889⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z7448 u28 28),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u1 Z1663 1),(R u121 (R u107 Z3060 107) 121),(R (R (R (R Z5205 u56 56) u86 86) u90 90) u120 120)⟩,⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R u7 Z1984 7),Z3470,(R (R Z5751 u56 56) u120 120)⟩,⟨(R u65 Z849 65),(R u62 Z2356 62),Z3818,Z6788⟩,⟨(R u71 Z1169 71),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z4724 u56 56) u120 120) u124 124),Z6939⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z7520 u52 52),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1729,(R Z3234 u64 64),(R (R (R Z5311 u56 56) u86 86) u120 120)⟩,⟨(R u108 (R u76 Z590 76) 108),(R u71 Z2021 71),Z3547,(R Z5991 u28 28)⟩,⟨Z917,(R Z2451 u112 112),Z3874,(R Z6829 u28 28)⟩,⟨(R u57 Z1239 57),(R u62 Z2781 62),(R (R (R Z4963 u56 56) u78 78) u120 120),Z7102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z7130 u28 28),(R u1 Z7 1),(R u1 Z7 1)⟩,(R u121 Z1277 121),Z2836,(R (R Z4990 u78 78) u96 96)⟩,⟨⟨(R Z270 u8 8),Z7539,(R Z270 u8 8),(R Z270 u8 8)⟩,(R (R Z1760 u100 100) u106 106),(R (R Z3259 u125 125) u128 128),(R (R Z5366 u90 90) u112 112)⟩,⟨(R Z620 u29 29),Z2041,Z3570,Z6714⟩,⟨Z943,Z2507,Z3880,(R Z6839 u28 28)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z7222,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1388,(R u57 Z2940 57),(R (R Z5029 u78 78) u112 112)⟩,⟨⟨(R u71 Z328 71),(R Z7690 u28 28),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1893,Z3357,(R (R Z5496 u56 56) u120 120)⟩,⟨(R u7 Z716 7),(R Z2157 u44 44),Z3649,Z6742⟩,⟨(R Z1044 u29 29),(R (R Z2607 u118 118) u122 122),(R (R Z4191 u86 86) u90 90),Z6869⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z7357 u28 28),(R u65 Z65 65),(R u65 Z65 65)⟩,Z1578,(R u62 (R u57 Z2970 57) 62),(R (R Z5141 u84 84) u112 112)⟩,⟨⟨(R u1 Z389 1),(R Z7760 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1951,Z3425,(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120)⟩,⟨Z758,Z2316,Z3754,Z6772⟩,⟨(R u7 Z1141 7),Z2651,(R Z4658 u112 112),Z6894⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z7469,(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,(R u65 Z1694 65),(R u62 (R u57 Z3125 57) 62),(R (R Z5258 u86 86) u106 106)⟩,⟨(R u107 (R u76 Z523 76) 107),(R u7 Z1993 7),Z3503,(R (R (R Z5776 u56 56) u106 106) u120 120)⟩,⟨Z859,(R u62 Z2365 62),Z3830,Z6806⟩,⟨Z1182,Z2744,(R (R Z4917 u78 78) u84 84),(R Z6994 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z7147,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R Z1311 u28 28) u30 30),(R Z2849 u56 56),(R (R (R (R Z4999 u56 56) u78 78) u100 100) u120 120)⟩,⟨⟨(R u7 Z315 7),Z7583,(R u7 Z315 7),(R u7 Z315 7)⟩,Z1771,Z3318,(R Z5393 u90 90)⟩,⟨(R Z647 u78 78),(R (R (R Z2077 u100 100) u112 112) u120 120),Z3611,Z6720⟩,⟨(R Z966 u84 84),(R u121 Z2538 121),Z3931,(R Z6843 u28 28)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z7252 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1392,(R u57 Z2944 57),(R (R (R (R Z5039 u56 56) u78 78) u112 112) u120 120)⟩,⟨⟨(R u71 Z332 71),Z7713,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1900,Z3375,(R (R Z5601 u96 96) u112 112)⟩,⟨(R u7 Z723 7),(R u108 (R u107 Z2220 107) 108),Z3665,Z6749⟩,⟨Z1077,Z2613,(R (R (R Z4304 u56 56) u90 90) u120 120),Z6877⟩⟩,⟨⟨⟨(R u65 Z71 65),Z7416,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1604 u96 96),(R u57 Z3020 57),(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120)⟩,⟨(R u65 Z431 65),(R (R Z1971 u110 110) u118 118),Z3441,(R Z5709 u106 106)⟩,⟨(R (R Z783 u8 8) u12 12),Z2336,Z3762,Z6780⟩,⟨(R u7 Z1148 7),Z2657,(R (R Z4683 u56 56) u120 120),(R Z6899 u52 52)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z7481 u52 52),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R u65 Z1701 65),(R u62 Z3182 62),(R (R (R (R Z5274 u56 56) u86 86) u106 106) u120 120)⟩,⟨Z531,(R u71 Z2007 71),Z3517,(R (R (R (R Z5786 u56 56) u106 106) u120 120) u124 124)⟩,⟨Z879,Z2404,Z3860,Z6810⟩,⟨(R (R Z1207 u8 8) u56 56),(R (R Z2766 u118 118) u125 125),(R (R Z4929 u78 78) u86 86),Z7060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z7158,(R u65 Z19 65),(R u65 Z19 65)⟩,Z1361,(R Z2872 u120 120),(R Z5006 u78 78)⟩,⟨⟨(R u71 Z319 71),Z7605,(R u71 Z319 71),(R u71 Z319 71)⟩,(R Z1791 u43 43),Z3327,(R (R Z5406 u90 90) u124 124)⟩,⟨Z663,(R (R (R Z2082 u100 100) u112 112) u120 120),Z3619,Z6731⟩,⟨Z971,Z2560,(R (R Z4093 u78 78) u112 112),Z6849⟩⟩,⟨⟨⟨(R u1 Z36 1),Z7273,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u93 Z1484 93),(R u121 Z2955 121),(R (R (R (R Z5054 u56 56) u78 78) u120 120) u124 124)⟩,⟨⟨(R u71 Z365 71),(R Z7736 u28 28),(R u71 Z365 71),(R u71 Z365 71)⟩,Z1924,Z3385,(R (R (R Z5640 u56 56) u96 96) u120 120)⟩,⟨(R u71 Z739 71),(R u108 (R u107 Z2224 107) 108),Z3677,Z6757⟩,⟨(R Z1097 u30 30),Z2642,(R (R (R Z4502 u56 56) u100 100) u120 120),Z6886⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z7439,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1631 u28 28) u64 64),(R u121 Z3057 121),(R (R (R (R Z5190 u56 56) u84 84) u120 120) u124 124)⟩,⟨Z457,(R (R Z1976 u110 110) u118 118),Z3447,(R Z5732 u112 112)⟩,⟨(R u1 Z823 1),(R Z2347 u125 125),Z3780,Z6785⟩,⟨(R u71 Z1163 71),Z2665,Z4720,Z6924⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z7512 u28 28),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1723,Z3231,(R (R (R Z5307 u56 56) u86 86) u120 120)⟩,⟨(R u108 (R u76 Z582 76) 108),(R u71 Z2016 71),Z3524,(R (R (R Z5860 u56 56) u120 120) u124 124)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z2426 u43 43),Z3864,(R Z6816 u52 52)⟩,⟨(R (R (R Z1233 u84 84) u96 96) u120 120),(R Z2771 u125 125),(R (R (R Z4942 u78 78) u90 90) u106 106),Z7088⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z7197,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1375,(R Z2876 u120 120),(R (R (R Z5014 u78 78) u106 106) u112 112)⟩,⟨⟨(R u71 Z324 71),(R Z7625 u52 52),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1825,Z3351,(R (R (R (R Z5415 u56 56) u90 90) u120 120) u124 124)⟩,⟨(R u7 Z707 7),(R u121 (R u107 Z2121 107) 121),Z3642,Z6737⟩,⟨(R (R Z992 u28 28) u52 52),Z2589,(R (R Z4150 u84 84) u106 106),Z6864⟩⟩,⟨⟨⟨(R u1 Z40 1),Z7299,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1553,(R u121 Z2962 121),(R (R (R Z5071 u84 84) u86 86) u124 124)⟩,⟨⟨(R u71 Z369 71),(R Z7749 u28 28),(R u71 Z369 71),(R u71 Z369 71)⟩,Z1937,Z3413,(R (R Z5656 u100 100) u112 112)⟩,⟨(R u71 Z746 71),(R u107 Z2233 107),Z3712,(R Z6762 u52 52)⟩,⟨(R u7 Z1132 7),Z2646,(R (R Z4638 u56 56) u120 120),Z6890⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z7454,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u1 Z1666 1),(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z5206 u86 86) u90 90) u124 124)⟩,⟨(R Z514 u12 12),(R u7 Z1986 7),Z3471,(R (R Z5761 u106 106) u112 112)⟩,⟨(R u65 Z851 65),(R u62 Z2358 62),Z3821,Z6790⟩,⟨(R u71 Z1171 71),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R Z4726 u56 56) u120 120),Z6941⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z7524 u28 28),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1735,Z3254,(R (R (R Z5324 u56 56) u90 90) u120 120)⟩,⟨(R u108 (R u76 Z591 76) 108),(R u71 Z2022 71),Z3550,(R Z6131 u28 28)⟩,⟨Z924,Z2463,Z3875,Z6831⟩,⟨(R u57 Z1244 57),(R u62 Z2789 62),(R (R (R Z4981 u78 78) u96 96) u106 106),Z7111⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15107 ok15107)
