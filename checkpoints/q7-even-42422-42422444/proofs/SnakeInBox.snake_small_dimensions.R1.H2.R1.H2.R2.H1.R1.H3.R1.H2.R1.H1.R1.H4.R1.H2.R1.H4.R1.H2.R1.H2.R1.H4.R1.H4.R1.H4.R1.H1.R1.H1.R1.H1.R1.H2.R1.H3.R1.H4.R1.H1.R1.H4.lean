import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s37221 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539327) (lf 122058139484248) (lf 90117)) (node (lf 12013854883) (lf 9150539918246993887276) (lf 12013854883) (lf 12013854883)) (node (lf 125907840311429) (lf 134700912214048) (lf 125907840311429) (lf 125907840311429)) (node (lf 13503584176538450182190) (lf 6051252713483388846100) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 79791760605869320014209030) (lf 15301640203) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8633913991695749628042) (lf 139653010145376) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 112713566560397) (lf 5460866824533992112136) (lf 112713566560397) (lf 112713566560397)) (node (lf 2089087) (lf 7453205264187376533526) (lf 2089087) (lf 2089087))) (node (node (lf 10134659219) (lf 900803493189976088) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 8412670162993851039802) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900403601361141784) (lf 8191093033839028895752) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3309863) (lf 7453376403172240179226) (lf 3309863) (lf 3309863))) (node (node (lf 3959644179) (lf 14227767336) (lf 3959644179) (lf 3959644179)) (node (lf 106115691405471) (lf 9150593983432754987092) (lf 106115691405471) (lf 106115691405471)) (node (lf 15772475619) (lf 7231817308207136849932) (lf 15772475619) (lf 15772475619)) (node (lf 3490125) (lf 999889283538681892) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1204359) (lf 327691) (lf 1204359) (lf 1204359)) (node (lf 94569074278532) (lf 126456051843126) (lf 94569074278532) (lf 94569074278532)) (node (lf 12027736546106338197510) (lf 1103475378334548006) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 111830139851395718072385586) (lf 7231862348601457147924) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5167521805) (lf 1008906381418037302) (lf 5167521805) (lf 5167521805)) (node (lf 103915460059277) (lf 9150422830154240180278) (lf 103915460059277) (lf 103915460059277)) (node (lf 1827023) (lf 5903624711100845686792) (lf 1827023) (lf 1827023)) (node (lf 3318163) (lf 82469278056470) (lf 3318163) (lf 3318163))) (node (node (lf 954846693886673028) (lf 112160387203096) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115288719513) (lf 8265096213702441074752) (lf 106115288719513) (lf 106115288719513)) (node (lf 761941) (lf 101164196954120) (lf 761941) (lf 761941)) (node (lf 3211569) (lf 7453250305681208459296) (lf 3211569) (lf 3211569))) (node (node (lf 2214846487) (lf 1053952271081603112) (lf 2214846487) (lf 2214846487)) (node (lf 9371810785588751548574) (lf 1103458883646619656) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 15369543845) (lf 7231862344203410636812) (lf 15369543845) (lf 15369543845)) (node (lf 3490145) (lf 7453340380972290916390) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2483134469) (lf 11543085067) (lf 2483134469) (lf 2483134469)) (node (lf 127005875364007) (lf 116561118134336) (lf 127005875364007) (lf 127005875364007)) (node (lf 1646791) (lf 12348989488) (lf 1646791) (lf 1646791)) (node (lf 8121147495) (lf 7010528441314304147476) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 1008918476045942860) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 8412634131997808754742) (lf 7449468967) (lf 7449468967)) (node (lf 5704933395) (lf 828744803935240200) (lf 5704933395) (lf 5704933395)) (node (lf 3162383) (lf 6125039693076896153626) (lf 3162383) (lf 3162383))) (node (node (lf 12282224791) (lf 7822320290746845429784) (lf 12282224791) (lf 12282224791)) (node (lf 105016045559987) (lf 8265096218100487585864) (lf 105016045559987) (lf 105016045559987)) (node (lf 15101321375) (lf 7305793433487435923464) (lf 15101321375) (lf 15101321375)) (node (lf 3244351) (lf 891800693055733792) (lf 3244351) (lf 3244351))) (node (node (lf 12819095703) (lf 112161729380396) (lf 12819095703) (lf 12819095703)) (node (lf 106115624304800) (lf 1103464381473275916) (lf 106115624304800) (lf 106115624304800)) (node (lf 2040039) (lf 76971719917580) (lf 2040039) (lf 2040039)) (node (lf 3441003) (lf 7453340383171314171946) (lf 3441003) (lf 3441003)))) (node (node (node (lf 73735) (lf 12885426187) (lf 73735) (lf 73735)) (node (lf 90067113590792198824411146) (lf 123158993305676) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 15772262603) (lf 16443179118) (lf 15772262603) (lf 15772262603)) (node (lf 1693419988264583256) (lf 882786896731209748) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1140957193) (lf 1053965465221333003) (lf 1140957193) (lf 1140957193)) (node (lf 3691405347) (lf 7527136375461634375738) (lf 3691405347) (lf 3691405347)) (node (lf 16510599366) (lf 6125039683181291503624) (lf 16510599366) (lf 16510599366)) (node (lf 3522841) (lf 7305658335394219212826) (lf 3522841) (lf 3522841))) (node (node (lf 84122774184073) (lf 8634085116382599184408) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953559213) (lf 8412670172889455689804) (lf 12953559213) (lf 12953559213)) (node (lf 1585320401457348640) (lf 7305577262904345001996) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3227975) (lf 101166076002340) (lf 3227975) (lf 3227975))) (node (node (lf 864779649745617040) (lf 7822257251347178405932) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 46734412161093) (lf 1103473178103300116) (lf 46734412161093) (lf 46734412161093)) (node (lf 129207851638955) (lf 6272568606372032331796) (lf 129207851638955) (lf 129207851638955)) (node (lf 3539321) (lf 107758045659184) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 155659) (lf 83571943735320) (lf 7453376422963449479230) (lf 155659)) (node (lf 8338730055520019054755) (lf 9371954890327439704108) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412634141899923931268) (lf 1103489671583268896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 110621361574202983892762670) (lf 828750302298767380) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 900803497552822404) (lf 15435874315) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 59926672416811) (lf 139653278580836) (lf 59926672416811) (lf 59926672416811)) (node (lf 14832738445) (lf 6051162634893771505672) (lf 14832738445) (lf 14832738445)) (node (lf 14093884496544902398014) (lf 828752501456273430) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12013723795) (lf 1035911484024356888) (lf 12013723795) (lf 12013723795)) (node (lf 135802505339063) (lf 9372062984415078187066) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832722075) (lf 828753600028393480) (lf 14832722075) (lf 14832722075)) (node (lf 3457321) (lf 738678303040503840) (lf 3457321) (lf 3457321))) (node (node (lf 837756402512576650) (lf 15704342568) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200686117047) (lf 9150639019429028773972) (lf 140200686117047) (lf 140200686117047)) (node (lf 15772442787) (lf 693631315811188748) (lf 15772442787) (lf 15772442787)) (node (lf 3539285) (lf 7453250308979743342630) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1335435) (lf 102263641554984) (lf 1335435) (lf 1335435)) (node (lf 1026915284114751620) (lf 105565599039546) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15503843527) (lf 101166210834470) (lf 15503843527) (lf 15503843527)) (node (lf 2023651) (lf 8191093040436098662420) (lf 2023651) (lf 2023651))) (node (node (lf 112711552868493) (lf 1116992772206690358) (lf 112711552868493) (lf 112711552868493)) (node (lf 103365704237196) (lf 7822284278442500816950) (lf 103365704237196) (lf 103365704237196)) (node (lf 1695949) (lf 828743704423596040) (lf 1695949) (lf 1695949)) (node (lf 3547567) (lf 7305766419586253045782) (lf 3547567) (lf 3547567))) (node (node (lf 30238650343447) (lf 126454038577176) (lf 30238650343447) (lf 30238650343447)) (node (lf 105565532897432) (lf 8634085138372831739968) (lf 105565532897432) (lf 105565532897432)) (node (lf 1810637) (lf 74772696662024) (lf 1810637) (lf 1810637)) (node (lf 3359031) (lf 855785095008075808) (lf 3359031) (lf 3359031))) (node (node (lf 4228112411) (lf 1008918473160097832) (lf 4228112411) (lf 4228112411)) (node (lf 1581121) (lf 1103475376321282056) (lf 1581121) (lf 1581121)) (node (lf 13208400242012121219142) (lf 828753600296828940) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3424613) (lf 882796792335859750) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630814725) (lf 1008900880973791243) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981531652230) (lf 128655746220096) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490495625) (lf 134703462531120) (lf 13490495625) (lf 13490495625)) (node (lf 7986798647) (lf 101165002260500) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695889) (lf 1008922873824018516) (lf 1695889) (lf 1695889)) (node (lf 12819226791) (lf 8634031089679745056822) (lf 12819226791) (lf 12819226791)) (node (lf 102762974726248130400632900) (lf 7453160220494521352200) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3293455) (lf 7231844337501482516506) (lf 3293455) (lf 3293455))) (node (node (lf 13745439023113) (lf 9150485864056349065240) (lf 13745439023113) (lf 13745439023113)) (node (lf 103916399648923) (lf 9371900862525073948744) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202833862815) (lf 999873890375893000) (lf 140202833862815) (lf 140202833862815)) (node (lf 3375425) (lf 6272640672762163413028) (lf 3375425) (lf 3375425))) (node (node (lf 4362346527) (lf 126455380754476) (lf 4362346527) (lf 4362346527)) (node (lf 4765294659) (lf 1103472078054785036) (lf 4765294659) (lf 4765294659)) (node (lf 1876169) (lf 101164465717260) (lf 1876169) (lf 1876169)) (node (lf 3285391) (lf 909820589123387434) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122439) (lf 13690830859) (lf 1122439) (lf 1122439)) (node (lf 102816082665643) (lf 136353133035596) (lf 102816082665643) (lf 102816082665643)) (node (lf 1679437) (lf 1103492972534120516) (lf 1679437) (lf 1679437)) (node (lf 16712130745) (lf 909808494495481876) (lf 16712130745) (lf 16712130745))) (node (node (lf 3288473609) (lf 1144037459983581280) (lf 3288473609) (lf 3288473609)) (node (lf 12282388627) (lf 9150449853951027707962) (lf 12282388627) (lf 12282388627)) (node (lf 135254830006422) (lf 7453205256490795139080) (lf 135254830006422) (lf 135254830006422)) (node (lf 3490077) (lf 7010528444612839030810) (lf 3490077) (lf 3490077))) (node (node (lf 101715094462601) (lf 837764092583575592) (lf 101715094462601) (lf 101715094462601)) (node (lf 69823350956091) (lf 8412724216084984234060) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025212065) (lf 666609718046916620) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408201) (lf 855785095276511268) (lf 3408201) (lf 3408201))) (node (node (lf 8265006124671624741008) (lf 7379562415175108132908) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 55531042086981) (lf 1103486372243030036) (lf 55531042086981) (lf 55531042086981)) (node (lf 129207784521898) (lf 675621313871790100) (lf 129207784521898) (lf 129207784521898)) (node (lf 3391869) (lf 111056580591664) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 548883) (lf 954846693215076376) (lf 891820484265033796) (lf 548883)) (node (lf 55528357437477) (lf 9371981911925203976236) (lf 55528357437477) (lf 55528357437477)) (node (lf 1630279) (lf 134701180649508) (lf 1630279) (lf 1630279)) (node (lf 974947) (lf 7453205263087864905748) (lf 974947) (lf 974947))) (node (node (lf 221195) (lf 15704612970) (lf 221195) (lf 221195)) (node (lf 59926672416805) (lf 136355146301546) (lf 59926672416805) (lf 59926672416805)) (node (lf 5302214727) (lf 828739306377019400) (lf 5302214727) (lf 5302214727)) (node (lf 140204243140798) (lf 828753600967917590) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1677893651) (lf 7379472332187444281368) (lf 1677893651) (lf 1677893651)) (node (lf 105015642742935) (lf 8412616123096857378880) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060556288154) (lf 7453232278088559411208) (lf 122060556288154) (lf 122060556288154)) (node (lf 3244331) (lf 738678307201253408) (lf 3244331) (lf 3244331))) (node (node (lf 1812111373) (lf 1035927976698888232) (lf 1812111373) (lf 1812111373)) (node (lf 105015911309471) (lf 9371981940512506298464) (lf 105015911309471) (lf 105015911309471)) (node (lf 13134604257418382426180) (lf 828750301761896460) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3211615) (lf 91265371078694) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597603) (lf 116557561364520) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 123157785346106) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 1103492970520854566) (lf 40136939708425) (lf 40136939708425)) (node (lf 991349) (lf 828753600833699860) (lf 991349) (lf 991349))) (node (node (lf 7527046280383705464964) (lf 1026922978950807610) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 7527172402059630149686) (lf 3288719403) (lf 3288719403)) (node (lf 1679561) (lf 7453151213295266594824) (lf 1679561) (lf 1679561)) (node (lf 3227913) (lf 882787996242837526) (lf 3227913) (lf 3227913))) (node (node (lf 10256632915856673923078) (lf 7527091320773662916632) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1116998273120780440) (lf 9371972915721065496640) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1826911) (lf 891813890416492552) (lf 1826911) (lf 1826911)) (node (lf 3522871) (lf 101165807894560) (lf 3522871) (lf 3522871))) (node (node (lf 6375858207) (lf 1144030862041055272) (lf 6375858207) (lf 6375858207)) (node (lf 1441187619047604256) (lf 1103489669972656136) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007335) (lf 828755799320117260) (lf 15504007335) (lf 15504007335)) (node (lf 3359079) (lf 8191264187117543702566) (lf 3359079) (lf 3359079)))) (node (node (node (lf 13221568645) (lf 1116987274916986924) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663433) (lf 116561655005256) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175202411205714526218) (lf 16442572848) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16712130743) (lf 81369766428692) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302663) (lf 1053958868151468043) (lf 1302663) (lf 1302663)) (node (lf 26941055115281) (lf 9150593966940080570422) (lf 26941055115281) (lf 26941055115281)) (node (lf 134155184283844) (lf 6051225685288554807304) (lf 134155184283844) (lf 134155184283844)) (node (lf 3162391) (lf 6125057707475405668378) (lf 3162391) (lf 3162391))) (node (node (lf 48929945346057) (lf 9150503878454858579992) (lf 48929945346057) (lf 48929945346057)) (node (lf 102816351084699) (lf 9371954905720602493000) (lf 102816351084699) (lf 102816351084699)) (node (lf 17114587343) (lf 5903624713299868942348) (lf 17114587343) (lf 17114587343)) (node (lf 3522881) (lf 747687704002871332) (lf 3522881) (lf 3522881))) (node (node (lf 6509830161) (lf 6863008545114027376684) (lf 6509830161) (lf 6509830161)) (node (lf 13624713411) (lf 134702523580428) (lf 13624713411) (lf 13624713411)) (node (lf 1925227) (lf 7453367388276404027404) (lf 1925227) (lf 1925227)) (node (lf 3391859) (lf 108863999754288) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1122313) (lf 14227767307) (lf 1122313) (lf 1122313)) (node (lf 129205167038635) (lf 126458065109076) (lf 129205167038635) (lf 129205167038635)) (node (lf 12249052438445024641036) (lf 1103492972668338246) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1007675) (lf 6272586621870053474326) (lf 1007675) (lf 1007675))) (node (node (lf 1187981) (lf 1117019160485757030) (lf 1187981) (lf 1187981)) (node (lf 1499191) (lf 8265042167208377647162) (lf 1499191) (lf 1499191)) (node (lf 66526426865737) (lf 6272631650169745866760) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277089) (lf 909811792090628122) (lf 3277089) (lf 3277089))) (node (node (lf 101715631349897) (lf 1008900880973791272) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823350956063) (lf 8634103159368411021388) (lf 69823350956063) (lf 69823350956063)) (node (lf 1859683) (lf 7305586270103599759372) (lf 1859683) (lf 1859683)) (node (lf 3162443) (lf 101166076330020) (lf 3162443) (lf 3162443))) (node (node (lf 2885984291) (lf 8265042159511796252716) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289283) (lf 134702523662358) (lf 117111747289283) (lf 117111747289283)) (node (lf 7315742765) (lf 6272586620770541846548) (lf 7315742765) (lf 7315742765)) (node (lf 3506557) (lf 104465953390654) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1138821) (lf 1143997877296545816) (lf 999907975236354118) (lf 1138821)) (node (lf 10773348921001831055364) (lf 112162400469046) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12027628456416746422278) (lf 1103490771363348516) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1007699) (lf 6272631656766815633428) (lf 1007699) (lf 1007699))) (node (node (lf 1269899) (lf 17046683659) (lf 1269899) (lf 1269899)) (node (lf 11068532857727317475340) (lf 7527109351664846848054) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 7449731143) (lf 630578720528236552) (lf 7449731143) (lf 7449731143)) (node (lf 3195139) (lf 765694403246637078) (lf 3195139) (lf 3195139))) (node (node (lf 117108257235077) (lf 100065759117336) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653869361651925142) (lf 8265060184905422045248) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321749) (lf 828755799051681800) (lf 6510321749) (lf 6510321749)) (node (lf 3391789) (lf 7453232291282698944544) (lf 3391789) (lf 3391789))) (node (node (lf 1279072873453092876) (lf 1008911876090232872) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 140200551833775) (lf 9150639028225121796196) (lf 140200551833775) (lf 140200551833775)) (node (lf 13134604257418382180388) (lf 7453205258689818394636) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3342687) (lf 909828290939273254) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1409359877) (lf 128651921014824) (lf 1409359877) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 136351925076026) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1477229061188665352) (lf 134702523826218) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 2007269) (lf 747678907909849108) (lf 2007269) (lf 2007269))) (node (node (lf 647185) (lf 1116998269764829248) (lf 647185) (lf 647185)) (node (lf 3154468903) (lf 9150485880549023481910) (lf 3154468903) (lf 3154468903)) (node (lf 1646737) (lf 5903633718300100444168) (lf 1646737) (lf 1646737)) (node (lf 3178765) (lf 909809595483504662) (lf 3178765) (lf 3178765))) (node (node (lf 10671562903) (lf 8633941001194523066392) (lf 10671562903) (lf 10671562903)) (node (lf 11585104751532957909034) (lf 8265060189303468556360) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 12913288357932668928030) (lf 7231979435594699227144) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3473723) (lf 7305793446681575456800) (lf 3473723) (lf 3473723))) (node (node (lf 14966595743) (lf 100067101294636) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389089) (lf 134699302109192) (lf 106115691389089) (lf 106115691389089)) (node (lf 1108012517094375590) (lf 765688908372852748) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3506535) (lf 909820588183650346) (lf 3506535) (lf 3506535)))) (node (node (node (lf 11074183301) (lf 12214951990) (lf 11074183301) (lf 11074183301)) (node (lf 1333091880732508168) (lf 128656283091016) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 13893214411) (lf 134703329247300) (lf 13893214411) (lf 13893214411)) (node (lf 2023655) (lf 101165002588180) (lf 2023655) (lf 2023655))) (node (node (lf 1695903) (lf 1144030862913814612) (lf 1695903) (lf 1695903)) (node (lf 11215908654132681342992) (lf 9371981917422762115126) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16577716423) (lf 828747002958528520) (lf 16577716423) (lf 16577716423)) (node (lf 3293463) (lf 7305649328194964455450) (lf 3293463) (lf 3293463))) (node (node (lf 48930482233353) (lf 8634031073187070640152) (lf 48930482233353) (lf 48930482233353)) (node (lf 846779546229620890) (lf 9371981927318366765128) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690051105) (lf 666609713886167052) (lf 53332690051105) (lf 53332690051105)) (node (lf 3227973) (lf 7305676355290286866468) (lf 3227973) (lf 3227973))) (node (node (lf 106113677910169) (lf 8633895976193365557292) (lf 106113677910169) (lf 106113677910169)) (node (lf 15235375299) (lf 134699570364428) (lf 15235375299) (lf 15235375299)) (node (lf 109412288176133265261609034) (lf 999876089399148556) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424633) (lf 909831583300042800) (lf 3424633) (lf 3424633)))) (node (node (node (lf 79790579942186610048679940) (lf 15033171979) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6862972516324592599178) (lf 125359358771296) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13758980293) (lf 134703731114058) (lf 13758980293) (lf 13758980293)) (node (lf 2007261) (lf 6051252714582900473878) (lf 2007261) (lf 2007261))) (node (node (lf 1204243) (lf 774702701744554008) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 8486421110491804434490) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287234073) (lf 7231862342004387381256) (lf 53332287234073) (lf 53332287234073)) (node (lf 3162407) (lf 101165405241370) (lf 3162407) (lf 3162407))) (node (node (lf 828746454143238280) (lf 12482723880) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 96114251527134608856825886) (lf 9150639015030982262860) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15504023779) (lf 6125012663782550487052) (lf 15504023779) (lf 15504023779)) (node (lf 3342667) (lf 855774095059959844) (lf 3342667) (lf 3342667))) (node (node (lf 11476967587) (lf 8633995055385167888428) (lf 11476967587) (lf 11476967587)) (node (lf 125908377215173) (lf 765696606900404250) (lf 125908377215173) (lf 125908377215173)) (node (lf 69826438324327) (lf 7231817312605183361044) (lf 69826438324327) (lf 69826438324327)) (node (lf 3408255) (lf 108863999901766) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 155653) (lf 83571943604235) (lf 7305793463174249873470) (lf 155653)) (node (lf 15235080355) (lf 9371900847131911159852) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182341) (lf 134702523744288) (lf 125908377182341) (lf 125908377182341)) (node (lf 13503516619794991923246) (lf 6125039689778361270292) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 684626317392527492) (lf 15301959780) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1417261) (lf 126459138850916) (lf 1417261) (lf 1417261)) (node (lf 121509793849485) (lf 5534653800828964536328) (lf 121509793849485) (lf 121509793849485)) (node (lf 69826438225983) (lf 720658409657204758) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403094675) (lf 918817891967893528) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 9371900854828492554298) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900407449987383320) (lf 738665113061720072) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3326247) (lf 891797394520850458) (lf 3326247) (lf 3326247))) (node (node (lf 10404224882845061103626) (lf 15033172008) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 140200686117051) (lf 9371954912317672259668) (lf 140200686117051) (lf 140200686117051)) (node (lf 15504007363) (lf 7305604284502109274124) (lf 15504007363) (lf 15504007363)) (node (lf 3391829) (lf 90167336173604) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1335431) (lf 1138728) (lf 1335431) (lf 1335431)) (node (lf 125355869642914) (lf 128655075131446) (lf 125355869642914) (lf 125355869642914)) (node (lf 15503794375) (lf 134701314867238) (lf 15503794375) (lf 15503794375)) (node (lf 2023669) (lf 7305649324896429572116) (lf 2023669) (lf 2023669))) (node (node (lf 5167751181) (lf 1026920777309929483) (lf 5167751181) (lf 5167751181)) (node (lf 103915460010125) (lf 9371783759039157452854) (lf 103915460010125) (lf 103915460010125)) (node (lf 13893198023) (lf 6051198663690790535176) (lf 13893198023) (lf 13893198023)) (node (lf 3350935) (lf 891813891356016662) (lf 3350935) (lf 3350935))) (node (node (lf 116558232961156) (lf 116558433779736) (lf 116558232961156) (lf 116558232961156)) (node (lf 136902151184567) (lf 9150539929242110165056) (lf 136902151184567) (lf 136902151184567)) (node (lf 761933) (lf 882780298319101960) (lf 761933) (lf 761933)) (node (lf 3244337) (lf 891800691847594016) (lf 3244337) (lf 3244337))) (node (node (lf 4228128799) (lf 1117002666804314152) (lf 4228128799) (lf 4228128799)) (node (lf 9371810785588751483038) (lf 1103463281693196296) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1099004218327990436) (lf 7453223273088327909388) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3514795) (lf 855775194571587622) (lf 3514795) (lf 3514795)))) (node (node (node (lf 4630618117) (lf 11543863340) (lf 4630618117) (lf 4630618117)) (node (lf 819750800901554310) (lf 123158187999296) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 13490512009) (lf 16443179056) (lf 13490512009) (lf 13490512009)) (node (lf 8121147447) (lf 7231889370199221420052) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187975) (lf 1026932871938015243) (lf 1187975) (lf 1187975)) (node (lf 7449600047) (lf 8265096208204882935862) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 7010438362724686807048) (lf 1744981) (lf 1744981)) (node (lf 3211535) (lf 6272613645666841002010) (lf 3211535) (lf 3211535))) (node (node (lf 6715326495144419672198) (lf 8265042148516679974936) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105016045559979) (lf 8412670170690432434248) (lf 105016045559979) (lf 105016045559979)) (node (lf 15101321423) (lf 882780299661443080) (lf 15101321423) (lf 15101321423)) (node (lf 3277119) (lf 909815091565248544) (lf 3277119) (lf 3277119))) (node (node (lf 14966579351) (lf 116559775957036) (lf 14966579351) (lf 14966579351)) (node (lf 106115624272032) (lf 1103466580496564236) (lf 106115624272032) (lf 106115624272032)) (node (lf 1892553) (lf 855785093665898508) (lf 1892553) (lf 1892553)) (node (lf 3457387) (lf 855777393594843178) (lf 3457387) (lf 3457387)))) (node (node (node (lf 188423) (lf 13422878792) (lf 188423) (lf 188423)) (node (lf 90068884478223274941366282) (lf 125358016593996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15772278987) (lf 1103492972131467326) (lf 15772278987) (lf 15772278987)) (node (lf 206716307161204) (lf 882786898207604756) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 2214731789) (lf 1053965467436007520) (lf 2214731789) (lf 2214731789)) (node (lf 3691405331) (lf 7822284280641524072506) (lf 3691405331) (lf 3691405331)) (node (lf 14899789974) (lf 720650710391455752) (lf 14899789974) (lf 14899789974)) (node (lf 3277083) (lf 7453232287984164061210) (lf 3277083) (lf 3277083))) (node (node (lf 101715094462613) (lf 9150593950447406153752) (lf 101715094462613) (lf 101715094462613)) (node (lf 105565801365676) (lf 8634031101774372962380) (lf 105565801365676) (lf 105565801365676)) (node (lf 1585320401457315872) (lf 7453151215494289850380) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260743) (lf 891802890870849572) (lf 3260743) (lf 3260743))) (node (node (lf 1008894837821472912) (lf 8264979109117012951084) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 55530505183301) (lf 134700106907668) (lf 55530505183301) (lf 55530505183301)) (node (lf 15772434634) (lf 675621311187435540) (lf 15772434634) (lf 15772434634)) (node (lf 3187075) (lf 909835981346619440) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 286731) (lf 774702701744422923) (lf 891817185730150462) (lf 286731)) (node (lf 1351717) (lf 8634103141776224976940) (lf 1351717) (lf 1351717)) (node (lf 8412670170696942895236) (lf 1103492970118201376) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 974965) (lf 7010483405318030360596) (lf 974965) (lf 974965))) (node (node (lf 900803498022609030) (lf 15704342535) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 24741897609229) (lf 128658296356966) (lf 24741897609229) (lf 24741897609229)) (node (lf 121509793800333) (lf 6124949611188743929864) (lf 121509793800333) (lf 121509793800333)) (node (lf 140204310257855) (lf 7305649325995941199894) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 12013756563) (lf 1053925882802274328) (lf 12013756563) (lf 12013756563)) (node (lf 101717107859607) (lf 7527172407557188288576) (lf 101717107859607) (lf 101717107859607)) (node (lf 14966939803) (lf 7010510420318724866056) (lf 14966939803) (lf 14966939803)) (node (lf 3522857) (lf 828752502127362080) (lf 3522857) (lf 3522857))) (node (node (lf 2214813717) (lf 16643981352) (lf 2214813717) (lf 2214813717)) (node (lf 140200686117039) (lf 9372062998708729348180) (lf 140200686117039) (lf 140200686117039)) (node (lf 8634112179769926238370) (lf 6051252709085342334988) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3277145) (lf 101166210220070) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597579) (lf 102263909990440) (lf 1597579) (lf 1597579)) (node (lf 125355869642884) (lf 109963645616186) (lf 125355869642884) (lf 125355869642884)) (node (lf 8486430125394151096454) (lf 1103486373450989606) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2023603) (lf 738671710131486740) (lf 2023603) (lf 2023603))) (node (node (lf 112711552835717) (lf 1144014370239397942) (lf 112711552835717) (lf 112711552835717)) (node (lf 846771849111306380) (lf 8265006136212335362102) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1695945) (lf 7010429355525432049672) (lf 1695945) (lf 1695945)) (node (lf 3383707) (lf 7453340372176197894166) (lf 3383707) (lf 3383707))) (node (node (lf 84022336846697872777953286) (lf 128653061865496) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136352328261814) (lf 9150593972437638709312) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101305045) (lf 74774173057032) (lf 15101305045) (lf 15101305045)) (node (lf 3408183) (lf 882806692772347936) (lf 3408183) (lf 3408183))) (node (node (lf 6375596059) (lf 1026932871938015272) (lf 6375596059) (lf 6375596059)) (node (lf 35738356162593) (lf 134699301601288) (lf 35738356162593) (lf 35738356162593)) (node (lf 13208400242012121219110) (lf 7305658327697637818380) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3457381) (lf 7453376409769309945894) (lf 3457381) (lf 3457381)))) (node (node (node (lf 9463472261) (lf 1026915279751708683) (lf 9463472261) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 136352327729216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490495625) (lf 134703730999344) (lf 13490495625) (lf 13490495625)) (node (lf 17114800375) (lf 882786895388868628) (lf 17114800375) (lf 17114800375))) (node (node (lf 1302667) (lf 1008922874092453972) (lf 1302667) (lf 1302667)) (node (lf 104465350082726) (lf 9150539923744552026166) (lf 104465350082726) (lf 104465350082726)) (node (lf 102762974726248130400632852) (lf 675614716802023432) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3326223) (lf 7305631313796454940698) (lf 3326223) (lf 3326223))) (node (node (lf 48929945346069) (lf 9371846792941266337816) (lf 48929945346069) (lf 48929945346069)) (node (lf 103916399583387) (lf 8412724213885960978504) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827023) (lf 74774173384712) (lf 1827023) (lf 1827023)) (node (lf 3408193) (lf 828753601907441700) (lf 3408193) (lf 3408193))) (node (node (lf 4362346521) (lf 128654404042796) (lf 4362346521) (lf 4362346521)) (node (lf 5033730115) (lf 1103473177566429196) (lf 5033730115) (lf 5033730115)) (node (lf 16711983305) (lf 7305766414088694906892) (lf 16711983305) (lf 16711983305)) (node (lf 3309935) (lf 8191264189316566958122) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1237127) (lf 13691347020) (lf 1237127) (lf 1237127)) (node (lf 129204361732267) (lf 139651667968076) (lf 129204361732267) (lf 129204361732267)) (node (lf 42336231399437) (lf 134703328460868) (lf 42336231399437) (lf 42336231399437)) (node (lf 136905708437688) (lf 909808495971876884) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 3288604689) (lf 1053967664244621323) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 9371810782835944980538) (lf 12550824099) (lf 12550824099)) (node (lf 53332287332425) (lf 720650713075810312) (lf 53332287332425) (lf 53332287332425)) (node (lf 3522845) (lf 7305676349792728727578) (lf 3522845) (lf 3522845))) (node (node (lf 88520954912905) (lf 900814488306286632) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738356211743) (lf 9150593979034708475980) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101321377) (lf 6051207673089068548108) (lf 15101321377) (lf 15101321377)) (node (lf 3424585) (lf 882806693040783396) (lf 3424585) (lf 3424585))) (node (node (lf 1008911880453030032) (lf 9371810775139363586092) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 97926090784102505085681668) (lf 1103489670777962516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 129207784521898) (lf 675621315348185108) (lf 129207784521898) (lf 129207784521898)) (node (lf 3416479) (lf 122052099637296) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548899) (lf 1008889888475185176) (lf 8191246189211708604484) (lf 548899)) (node (lf 55528088969221) (lf 102266795671606) (lf 55528088969221) (lf 55528088969221)) (node (lf 56629748359235) (lf 134702523777060) (lf 56629748359235) (lf 56629748359235)) (node (lf 974931) (lf 720657310145576980) (lf 974931) (lf 974931))) (node (node (lf 352267) (lf 16644104312) (lf 352267) (lf 352267)) (node (lf 59926403915789) (lf 139653681234026) (lf 59926403915789) (lf 59926403915789)) (node (lf 6375989323) (lf 7231754255613330292744) (lf 6375989323) (lf 6375989323)) (node (lf 17114579134) (lf 7305658333195195957270) (lf 17114579134) (lf 17114579134))) (node (node (lf 5704458261) (lf 7822194189957278826520) (lf 5704458261) (lf 5704458261)) (node (lf 135802505322663) (lf 9150485886046581620800) (lf 135802505322663) (lf 135802505322663)) (node (lf 14765605018) (lf 747672310840082440) (lf 14765605018) (lf 14765605018)) (node (lf 3260715) (lf 747685502295261216) (lf 3260715) (lf 3260715))) (node (node (lf 2214764557) (lf 954865381221548072) (lf 2214764557) (lf 2214764557)) (node (lf 140200551866551) (lf 9150639026026098540640) (lf 140200551866551) (lf 140200551866551)) (node (lf 13134604257418382426148) (lf 7010483400919983849484) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3277151) (lf 855785095410728998) (lf 3277151) (lf 3277151)))) (node (node (node (lf 7158066364012550996100) (lf 123154362794024) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 125356808634426) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166964745) (lf 134701315194918) (lf 48933166964745) (lf 48933166964745)) (node (lf 958565) (lf 7231871355800711905300) (lf 958565) (lf 958565))) (node (node (lf 918828891648401546) (lf 1035930178205564986) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288719399) (lf 7822320307239519846454) (lf 3288719399) (lf 3288719399)) (node (lf 1843405) (lf 666607517547266056) (lf 1843405) (lf 1843405)) (node (lf 3260681) (lf 891795195497594902) (lf 3260681) (lf 3260681))) (node (node (lf 10256632915856606773254) (lf 7527136356769936703512) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136352328261784) (lf 9150639008433912496192) (lf 136352328261784) (lf 136352328261784)) (node (lf 69825498701903) (lf 909828288926007304) (lf 69825498701903) (lf 69825498701903)) (node (lf 3359035) (lf 7305766425083811184672) (lf 3359035) (lf 3359035))) (node (node (lf 10805829787) (lf 1026943867054456872) (lf 10805829787) (lf 10805829787)) (node (lf 175926222913568) (lf 1103490769484300296) (lf 175926222913568) (lf 175926222913568)) (node (lf 16577781959) (lf 7010528436916257636364) (lf 16577781959) (lf 16577781959)) (node (lf 3408231) (lf 909818391576526886) (lf 3408231) (lf 3408231)))) (node (node (node (lf 10000375941) (lf 1144008871808172043) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 123158724870216) (lf 26940786647049) (lf 26940786647049)) (node (lf 99740291179273090748661770) (lf 104465953628222) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114783975) (lf 81371242823700) (lf 17114783975) (lf 17114783975))) (node (node (lf 1433735) (lf 1053958870366240852) (lf 1433735) (lf 1433735)) (node (lf 35737416572945) (lf 8634103147273783115830) (lf 35737416572945) (lf 35737416572945)) (node (lf 134155184283796) (lf 6125012661583527231496) (lf 134155184283796) (lf 134155184283796)) (node (lf 3211543) (lf 6272631660065350516762) (lf 3211543) (lf 3211543))) (node (node (lf 18143619751945) (lf 9371864807339775852568) (lf 18143619751945) (lf 18143619751945)) (node (lf 855787295844221098) (lf 8634103157169387765832) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 17114587343) (lf 6051198665889813790732) (lf 17114587343) (lf 17114587343)) (node (lf 3547567) (lf 765702099828031524) (lf 3547567) (lf 3547567))) (node (node (lf 6510092321) (lf 7084369473998944649260) (lf 6510092321) (lf 6510092321)) (node (lf 15235326147) (lf 1103489670241091596) (lf 15235326147) (lf 15235326147)) (node (lf 61030211084331) (lf 7453376395475658784780) (lf 61030211084331) (lf 61030211084331)) (node (lf 3252619) (lf 111063023042608) (lf 3252619) (lf 3252619)))) (node (node (node (lf 40133852274697) (lf 14228217940) (lf 40133852274697) (lf 40133852274697)) (node (lf 102816082649251) (lf 128657088397396) (lf 102816082649251) (lf 102816082649251)) (node (lf 12249124504285601153036) (lf 134703462678598) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1007725) (lf 7305604289999667413014) (lf 1007725) (lf 1007725))) (node (node (lf 10805715081) (lf 1117021359777448042) (lf 10805715081) (lf 10805715081)) (node (lf 34638307581975) (lf 8412616119798322495546) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972287513) (lf 738665108900970504) (lf 48933972287513) (lf 48933972287513)) (node (lf 3359011) (lf 84668301312026) (lf 3359011) (lf 3359011))) (node (node (lf 6789122479188201341064) (lf 1026915279751708712) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823216705591) (lf 9150611993433217990732) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913040483) (lf 7453160222693544607756) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 101166076510244) (lf 3195211) (lf 3195211))) (node (node (lf 2886000675) (lf 8412616112101741101100) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311491) (lf 1103490770423824406) (lf 125907840311491) (lf 125907840311491)) (node (lf 7315693645) (lf 693635709696950292) (lf 7315693645) (lf 7315693645)) (node (lf 3539325) (lf 891820490707484740) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204357) (lf 1143997876691730443) (lf 999910174259609674) (lf 1204357)) (node (lf 10773348923200854310916) (lf 116560447045686) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 98531217785703672605851654) (lf 1103492970386636836) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811091) (lf 738671705970737172) (lf 811091) (lf 811091))) (node (node (lf 1400971) (lf 837769595577647158) (lf 1400971) (lf 1400971)) (node (lf 11068532859376786243596) (lf 7822257256844736544822) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449862223) (lf 630578722004631560) (lf 7449862223) (lf 7449862223)) (node (lf 3227907) (lf 7453250300183650320406) (lf 3227907) (lf 3227907))) (node (node (lf 83572884127876) (lf 102264782405656) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076626847213796245654) (lf 8486421113790339317824) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321741) (lf 7231889363602151653384) (lf 6510321741) (lf 6510321741)) (node (lf 3457325) (lf 747685504979615776) (lf 3457325) (lf 3457325))) (node (node (lf 1279072873855746060) (lf 918844280247222312) (lf 1279072873855746060) (lf 1279072873855746060)) (node (lf 140200551833759) (lf 9371999957110039068772) (lf 140200551833759) (lf 140200551833759)) (node (lf 15369789637) (lf 720652912099065868) (lf 15369789637) (lf 15369789637)) (node (lf 3375457) (lf 101166210547750) (lf 3375457) (lf 3375457)))) (node (node (node (lf 2483101701) (lf 128652189450280) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952419553286) (lf 139650460008506) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1477229061188648968) (lf 1103492970789290026) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2007253) (lf 747678909386244116) (lf 2007253) (lf 2007253))) (node (node (lf 253963) (lf 1144019867797536832) (lf 253963) (lf 253963)) (node (lf 4228243499) (lf 9371846809433940754486) (lf 4228243499) (lf 4228243499)) (node (lf 1843345) (lf 6051207670890045292552) (lf 1843345) (lf 1843345)) (node (lf 3195149) (lf 999881586957287446) (lf 3195149) (lf 3195149))) (node (node (lf 12282175639) (lf 9150449835259330035736) (lf 12282175639) (lf 12282175639)) (node (lf 11585104751532957909018) (lf 8412634141893413404744) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1576329145188204574) (lf 7305766411889671651336) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3522875) (lf 7453367399271520305184) (lf 3522875) (lf 3522875))) (node (node (lf 10671579287) (lf 102266124582956) (lf 10671579287) (lf 10671579287)) (node (lf 106115557171361) (lf 666609718516678668) (lf 106115557171361) (lf 106115557171361)) (node (lf 1892581) (lf 101164465389580) (lf 1892581) (lf 1892581)) (node (lf 3539303) (lf 93464394334250) (lf 3539303) (lf 3539303)))) (node (node (node (lf 13221666949) (lf 12483354682) (lf 13221666949) (lf 13221666949)) (node (lf 1333091880732491784) (lf 136352864600136) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 129206509478091) (lf 134703463465030) (lf 129206509478091) (lf 129206509478091)) (node (lf 16577781943) (lf 7453340371076686266388) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695919) (lf 1026943867054456839) (lf 1695919) (lf 1695919)) (node (lf 11215908654132681310224) (lf 9150639002936354357302) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 14966907031) (lf 7305604282303086018568) (lf 14966907031) (lf 14966907031)) (node (lf 3326231) (lf 7453223280784909303834) (lf 3326231) (lf 3326231))) (node (node (lf 10330573015638421454868) (lf 9150539907251877609496) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 855786745484361882) (lf 9150639012831959007304) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 53332690018337) (lf 828743704692031500) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260741) (lf 7453250307880231714852) (lf 3260741) (lf 3260741))) (node (node (lf 123705863954585) (lf 9371765739143089799212) (lf 123705863954585) (lf 123705863954585)) (node (lf 1017924579749298371) (lf 1103503963892465676) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 109412288176133265261609002) (lf 5682272796012252938260) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3449251) (lf 104459510726704) (lf 3449251) (lf 3449251)))) (node (node (node (lf 79791760533807327459983364) (lf 15033524320) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 8633859947400709554314) (lf 126458870415456) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 14832738507) (lf 134703731294282) (lf 14832738507) (lf 14832738507)) (node (lf 2007229) (lf 6125039690877872898070) (lf 2007229) (lf 2007229))) (node (node (lf 1543675923) (lf 10200875032) (lf 1543675923) (lf 1543675923)) (node (lf 11437512780695877238806) (lf 8633995063081749282874) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769369) (lf 7305649318299359805448) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211559) (lf 7453340374375221149722) (lf 3211559) (lf 3211559))) (node (node (lf 828750302635278472) (lf 12885426216) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 96114251522628260181950494) (lf 9371999943915899535436) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772459235) (lf 6272586616372495335436) (lf 15772459235) (lf 15772459235)) (node (lf 3391821) (lf 7305793448880598712356) (lf 3391821) (lf 3391821))) (node (node (lf 12013838499) (lf 9150503889449974857772) (lf 12013838499) (lf 12013838499)) (node (lf 117111478853765) (lf 1103492969715548186) (lf 117111478853765) (lf 117111478853765)) (node (lf 69826438324303) (lf 7305604288900155785236) (lf 69826438324303) (lf 69826438324303)) (node (lf 3441023) (lf 999907981276201030) (lf 3441023) (lf 3441023)))))) (node (node (node (node (node (lf 286725) (lf 9060024331) (lf 7453367415764194721854) (lf 286725)) (node (lf 12013887651) (lf 8486511174787770613804) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172896167502018) (lf 855771897982861344) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13503584176538449985582) (lf 6272613642368306118676) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 7379382255801213173892) (lf 15435874311) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055131685) (lf 128658162139236) (lf 26941055131685) (lf 26941055131685)) (node (lf 14832738501) (lf 5682227753418909384712) (lf 14832738501) (lf 14832738501)) (node (lf 14093884496544902529118) (lf 6272631657866327261206) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12013707411) (lf 1008889885857480728) (lf 12013707411) (lf 12013707411)) (node (lf 105015777091751) (lf 9371972912422530613306) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967087307) (lf 6272640657369000624136) (lf 14967087307) (lf 14967087307)) (node (lf 3408169) (lf 6125057710773940551712) (lf 3408169) (lf 3408169))) (node (node (lf 12550660251) (lf 15301640232) (lf 12550660251) (lf 12550660251)) (node (lf 106115691372719) (lf 9150611997831264501844) (lf 106115691372719) (lf 106115691372719)) (node (lf 15504007331) (lf 7453178237092054122508) (lf 15504007331) (lf 15504007331)) (node (lf 3473749) (lf 765703199339659302) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597575) (lf 100059182333963) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 136351656640566) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893165251) (lf 101166210785318) (lf 13893165251) (lf 13893165251)) (node (lf 2007267) (lf 7453223277486374420500) (lf 2007267) (lf 2007267))) (node (node (lf 81000834017446539126980612) (lf 1026920779927552054) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103365704237220) (lf 7379562420672666271798) (lf 103365704237220) (lf 103365704237220)) (node (lf 14966972619) (lf 6124985639985762959368) (lf 14966972619) (lf 14966972619)) (node (lf 3449251) (lf 909828289865531414) (lf 3449251) (lf 3449251))) (node (node (lf 116558434312324) (lf 123155503644696) (lf 116558434312324) (lf 116558434312324)) (node (lf 136901614297241) (lf 9371900858127027437632) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843421) (lf 891787497708060680) (lf 1843421) (lf 1843421)) (node (lf 3260721) (lf 909815090625511456) (lf 3260721) (lf 3260721))) (node (node (lf 6375612447) (lf 1144024264971190312) (lf 6375612447) (lf 6375612447)) (node (lf 9371810785588483047582) (lf 1103472077786349576) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892455) (lf 738667310608580620) (lf 1892455) (lf 1892455)) (node (lf 3375461) (lf 7305793449980110340134) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483200005) (lf 837764098019508268) (lf 2483200005) (lf 2483200005)) (node (lf 1035923583015338118) (lf 125357211287616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13490512009) (lf 134702925594672) (lf 13490512009) (lf 13490512009)) (node (lf 8523800679) (lf 7453250299084138692628) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302673) (lf 1053954470104891403) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 8412670160794827784246) (lf 11745452199) (lf 11745452199)) (node (lf 46734814781461) (lf 7231799291609604079624) (lf 46734814781461) (lf 46734814781461)) (node (lf 3244303) (lf 828750302701420570) (lf 3244303) (lf 3244303))) (node (node (lf 1253401) (lf 8412616101106624823320) (lf 1253401) (lf 1253401)) (node (lf 105016045559963) (lf 8634031099575349706824) (lf 105016045559963) (lf 105016045559963)) (node (lf 17114603743) (lf 891787498916200456) (lf 17114603743) (lf 17114603743)) (node (lf 3309887) (lf 8191264183819008819232) (lf 3309887) (lf 3309887))) (node (node (lf 14966841503) (lf 123156845821996) (lf 14966841503) (lf 14966841503)) (node (lf 106115490054304) (lf 720652914045222924) (lf 106115490054304) (lf 106115490054304)) (node (lf 16711999689) (lf 882806691430170636) (lf 16711999689) (lf 16711999689)) (node (lf 3539307) (lf 882798991359115306) (lf 3539307) (lf 3539307)))) (node (node (node (lf 319495) (lf 13690830855) (lf 319495) (lf 319495)) (node (lf 90068884532267570048622602) (lf 126457528238156) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15772246211) (lf 134702925807678) (lf 15772246211) (lf 15772246211)) (node (lf 1693419988264583256) (lf 7453376399873705295892) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 3288473613) (lf 1117015861950873696) (lf 3288473613) (lf 3288473613)) (node (lf 12550856883) (lf 8265006138411358617658) (lf 12550856883) (lf 12550856883)) (node (lf 16510599318) (lf 828750301493461000) (lf 16510599318) (lf 16510599318)) (node (lf 3375389) (lf 747682206444732442) (lf 3375389) (lf 3375389))) (node (node (lf 88520954929289) (lf 9371954879332323426328) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564735) (lf 9150539935839179931724) (lf 1564735) (lf 1564735)) (node (lf 1585320401323098144) (lf 666609716570521612) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3293511) (lf 909817289648767012) (lf 3293511) (lf 3293511))) (node (node (lf 1008911880453079192) (lf 8633913990591875072044) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 55531042054213) (lf 134702523645972) (lf 55531042054213) (lf 55531042054213)) (node (lf 15772434602) (lf 7010438369321756573716) (lf 15772434602) (lf 15772434602)) (node (lf 3219847) (lf 108857557303344) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 548875) (lf 10201653272) (lf 909831584239665214) (lf 548875)) (node (lf 24741763391523) (lf 9150611975841031946284) (lf 24741763391523) (lf 24741763391523)) (node (lf 8412670172895966150788) (lf 134700912541728) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 958515) (lf 7231844334202947633172) (lf 958515) (lf 958515))) (node (node (lf 1138699) (lf 15704580202) (lf 1138699) (lf 1138699)) (node (lf 59926403964965) (lf 136354877866086) (lf 59926403964965) (lf 59926403964965)) (node (lf 990904631520952460) (lf 6272523563778688778248) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17114775774) (lf 7453223278585886048278) (lf 17114775774) (lf 17114775774))) (node (node (lf 801725406134829203) (lf 1116976278524985368) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 105015642841239) (lf 7822320312737077985344) (lf 105015642841239) (lf 105015642841239)) (node (lf 14899970250) (lf 7231871349203642138632) (lf 14899970250) (lf 14899970250)) (node (lf 3162411) (lf 7453223284083444187168) (lf 3162411) (lf 3162411))) (node (node (lf 2214813709) (lf 17046683688) (lf 2214813709) (lf 2214813709)) (node (lf 140200686117023) (lf 9150612004428334268512) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876069) (lf 6125039685380314759180) (lf 1876069) (lf 1876069)) (node (lf 3342681) (lf 891803990382477350) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1335443) (lf 112159246352424) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 112162668904506) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1103489671985922086) (lf 1646665) (lf 1646665)) (node (lf 1859763) (lf 6272640663966070390804) (lf 1859763) (lf 1859763))) (node (node (lf 774698310208405636) (lf 918836583665713163) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103365704188044) (lf 8412580088802280210486) (lf 103365704188044) (lf 103365704188044)) (node (lf 1843407) (lf 7231790284410349322248) (lf 1843407) (lf 1843407)) (node (lf 3178761) (lf 855766398478565398) (lf 3178761) (lf 3178761))) (node (node (lf 10256524826167014998022) (lf 136349643374616) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1116998273120780440) (lf 9371954901322555981888) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 15101305037) (lf 855785093397463048) (lf 15101305037) (lf 15101305037)) (node (lf 3424567) (lf 891813892027105312) (lf 3424567) (lf 3424567))) (node (node (lf 4228112407) (lf 1026937269984591912) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028272) (lf 134702523547656) (lf 175926223028272) (lf 175926223028272)) (node (lf 13208400238163494748198) (lf 7453232280287582666764) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3506533) (lf 891803991590617126) (lf 3506533) (lf 3506533)))) (node (node (node (lf 10000343173) (lf 1053936879865249836) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663461) (lf 139650862661696) (lf 26940786663461) (lf 26940786663461)) (node (lf 1646729) (lf 16442392624) (lf 1646729) (lf 1646729)) (node (lf 16712130791) (lf 891794094777827348) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433739) (lf 1026937269984591883) (lf 1433739) (lf 1433739)) (node (lf 35737416622121) (lf 9371900852629469298742) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400518164) (lf 675614718278418440) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3277077) (lf 7453205266386399789082) (lf 3277077) (lf 3277077))) (node (node (lf 18143619768329) (lf 7822338305145354944536) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911276715) (lf 8634085142770878251080) (lf 105015911276715) (lf 105015911276715)) (node (lf 2089183) (lf 5534689831825006821388) (lf 2089183) (lf 2089183)) (node (lf 3440961) (lf 7305658340891777351716) (lf 3440961) (lf 3440961))) (node (node (lf 6509830169) (lf 136350985551916) (lf 6509830169) (lf 6509830169)) (node (lf 5033746499) (lf 134699570036748) (lf 5033746499) (lf 5033746499)) (node (lf 2040009) (lf 7453340366678639755276) (lf 2040009) (lf 2040009)) (node (lf 3342703) (lf 104465953177648) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1368199) (lf 14227767303) (lf 1368199) (lf 1368199)) (node (lf 102815948431523) (lf 123159530176596) (lf 102815948431523) (lf 102815948431523)) (node (lf 59928551661581) (lf 1103503967650562116) (lf 59928551661581) (lf 59928551661581)) (node (lf 1040507) (lf 999880487445659668) (lf 1040507) (lf 1040507))) (node (node (lf 9731940489) (lf 1053967666459263076) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 7527172404258653405242) (lf 12550824083) (lf 12550824083)) (node (lf 66526963769429) (lf 720650714552205320) (lf 66526963769429) (lf 66526963769429)) (node (lf 3211553) (lf 7453250302382673575962) (lf 3211553) (lf 3211553))) (node (node (lf 101715631349909) (lf 918828887084204072) (lf 101715631349909) (lf 101715631349909)) (node (lf 69823350956087) (lf 9371954907919625748556) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101304993) (lf 6272568601973985820684) (lf 15101304993) (lf 15101304993)) (node (lf 3457353) (lf 891813892295540772) (lf 3457353) (lf 3457353))) (node (node (lf 1335331) (lf 7527172396562072010796) (lf 1335331) (lf 1335331)) (node (lf 97926681115943859833552900) (lf 1103490770289606676) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315742821) (lf 6051225691885624573972) (lf 7315742821) (lf 7315742821)) (node (lf 3441021) (lf 891817192172601406) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035911486239457304) (lf 999906875724726340) (lf 77978150488493595035746308)) (node (lf 10773096719422698307588) (lf 105565330604086) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 56630151028807) (lf 1103486373316771876) (lf 56630151028807) (lf 56630151028807)) (node (lf 974899) (lf 720657311621971988) (lf 974899) (lf 974899))) (node (node (lf 614411) (lf 16643981323) (lf 614411) (lf 614411)) (node (lf 11068262641749675245580) (lf 139654620758136) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 7449731147) (lf 7305541231908302716936) (lf 7449731147) (lf 7449731147)) (node (lf 3162371) (lf 7453232285785140805654) (lf 3162371) (lf 3162371))) (node (node (lf 10182981044251920580612) (lf 8264916047727113371672) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 7010591510958326464662) (lf 9371846814931498893376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14899822746) (lf 747672312316477448) (lf 14899822746) (lf 14899822746)) (node (lf 3309867) (lf 828753601639006240) (lf 3309867) (lf 3309867))) (node (node (lf 1279072873855795220) (lf 1008908577555300392) (lf 1279072873855795220) (lf 1279072873855795220)) (node (lf 140200551866543) (lf 9372063005305799114848) (lf 140200551866543) (lf 140200551866543)) (node (lf 13134604253569890156580) (lf 7231844329804901122060) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3293535) (lf 882806693175001126) (lf 3293535) (lf 3293535)))) (node (node (node (lf 1089541) (lf 123154631229480) (lf 1089541) (lf 1089541)) (node (lf 30239724199971) (lf 126456320278586) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933166948361) (lf 134701315375142) (lf 48933166948361) (lf 48933166948361)) (node (lf 958549) (lf 7305658332095684329492) (lf 958549) (lf 958549))) (node (node (lf 918828891447050372) (lf 1053944574500093963) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 4228259887) (lf 8265042165009354391606) (lf 4228259887) (lf 4228259887)) (node (lf 1679505) (lf 8191020976244990836744) (lf 1679505) (lf 1679505)) (node (lf 3293449) (lf 909809594007109654) (lf 3293449) (lf 3293449))) (node (node (lf 100615582834835) (lf 7822284261949826400280) (lf 100615582834835) (lf 100615582834835)) (node (lf 1531963) (lf 9372062987713613070400) (lf 1531963) (lf 1531963)) (node (lf 69825498701855) (lf 101164197281800) (lf 69825498701855) (lf 69825498701855)) (node (lf 3391803) (lf 7453340377673756033056) (lf 3391803) (lf 3391803))) (node (node (lf 10805829783) (lf 1117015860944044072) (lf 10805829783) (lf 10805829783)) (node (lf 106115691421881) (lf 1103492968507588616) (lf 106115691421881) (lf 106115691421881)) (node (lf 16577781927) (lf 7305676342096147333132) (lf 16577781927) (lf 16577781927)) (node (lf 3424615) (lf 999890383050309670) (lf 3424615) (lf 3424615)))) (node (node (node (lf 11074117765) (lf 12214919222) (lf 11074117765) (lf 11074117765)) (node (lf 1333091880732508196) (lf 125357748158536) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12175328513094859710474) (lf 134702926594110) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 2089207) (lf 855785094202769428) (lf 2089207) (lf 2089207))) (node (node (lf 1695879) (lf 1117009264881107028) (lf 1695879) (lf 1695879)) (node (lf 91880723694654925561987088) (lf 9150611981338590085174) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 134154714382484) (lf 6272586614173472079880) (lf 134154714382484) (lf 134154714382484)) (node (lf 3227927) (lf 738675004505620506) (lf 3227927) (lf 3227927))) (node (node (lf 48930482233365) (lf 8265096191712208519192) (lf 48930482233365) (lf 48930482233365)) (node (lf 855787295844221082) (lf 9150611991234194735176) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 17114587295) (lf 6124985642184786214924) (lf 17114587295) (lf 17114587295)) (node (lf 3178821) (lf 828755800930730020) (lf 3178821) (lf 3178821))) (node (node (lf 53330676293657) (lf 8264961094718503436332) (lf 53330676293657) (lf 53330676293657)) (node (lf 13624729795) (lf 1103490769752735756) (lf 13624729795) (lf 13624729795)) (node (lf 61030076801099) (lf 8191246158425383026700) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375481) (lf 12348751920) (lf 3375481) (lf 3375481)))) (node (node (node (lf 40134926016521) (lf 15033171975) (lf 40134926016521) (lf 40134926016521)) (node (lf 129205167055019) (lf 136353669906516) (lf 129205167055019) (lf 129205167055019)) (node (lf 100344827939107644646129676) (lf 1103503967784779846) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 893021) (lf 7453178242589612261398) (lf 893021) (lf 893021))) (node (node (lf 1187977) (lf 1144042956669141003) (lf 1187977) (lf 1187977)) (node (lf 11437260579116744491030) (lf 9150485882748046737466) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526426865689) (lf 828752500516749320) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195173) (lf 855785094605422618) (lf 3195173) (lf 3195173))) (node (node (lf 720660063086346376) (lf 1053936877918584872) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823216705567) (lf 9371972922318135263308) (lf 69823216705567) (lf 69823216705567)) (node (lf 7181475939) (lf 675616915825278988) (lf 7181475939) (lf 7181475939)) (node (lf 3244363) (lf 7305766427282834440228) (lf 3244363) (lf 3244363))) (node (node (lf 87650737709102135901454371) (lf 9371846803936382615596) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 125908377182403) (lf 134700241453078) (lf 125908377182403) (lf 125908377182403)) (node (lf 7315693613) (lf 828747003763834900) (lf 7315693613) (lf 7315693613)) (node (lf 3359103) (lf 107764488273988) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 1335429) (lf 1143997877564981272) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 123157516910646) (lf 125905692565667) (lf 125905692565667)) (node (lf 12027736542807803314182) (lf 134701180977188) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 811059) (lf 828752501322055700) (lf 811059) (lf 811059))) (node (node (lf 1663115) (lf 864791193341919286) (lf 1663115) (lf 1663115)) (node (lf 103915460059301) (lf 8264979114614571089974) (lf 103915460059301) (lf 103915460059301)) (node (lf 1695947) (lf 5534689829625983565832) (lf 1695947) (lf 1695947)) (node (lf 3252619) (lf 891795194289455126) (lf 3252619) (lf 3252619))) (node (node (lf 954846693886673028) (lf 105563317338136) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9076653869361651826838) (lf 9150503900445091135552) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794717) (lf 7305676339897124077576) (lf 794717) (lf 794717)) (node (lf 3522861) (lf 828755800662294560) (lf 3522861) (lf 3522861))) (node (node (lf 1302559) (lf 954873077803057192) (lf 1302559) (lf 1302559)) (node (lf 7084410014100092207262) (lf 9372063007504822370404) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15369789605) (lf 6272631652368769122316) (lf 15369789605) (lf 15369789605)) (node (lf 3408225) (lf 999900283486847014) (lf 3408225) (lf 3408225)))) (node (node (node (lf 4630585349) (lf 136348502523944) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 109964048269376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512069) (lf 134701583630378) (lf 13490512069) (lf 13490512069)) (node (lf 2023543) (lf 765693303735009300) (lf 2023543) (lf 2023543))) (node (node (lf 647199) (lf 1144024264971190283) (lf 647199) (lf 647199)) (node (lf 7449468971) (lf 7822338321638029361206) (lf 7449468971) (lf 7449468971)) (node (lf 1008919579920498832) (lf 6124994647185017716744) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 3244301) (lf 82470754779158) (lf 3244301) (lf 3244301))) (node (node (lf 100615985488019) (lf 9371810764144247308312) (lf 100615985488019) (lf 100615985488019)) (node (lf 11585104751532957843482) (lf 9150503904843137646664) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1843423) (lf 7453340364479616499720) (lf 1843423) (lf 1843423)) (node (lf 3162431) (lf 882793493800976416) (lf 3162431) (lf 3162431))) (node (node (lf 12819095707) (lf 105564659515436) (lf 12819095707) (lf 12819095707)) (node (lf 106115624304824) (lf 1103463281961631756) (lf 106115624304824) (lf 106115624304824)) (node (lf 16711999717) (lf 891789696731316236) (lf 16711999717) (lf 16711999717)) (node (lf 3359083) (lf 882806693443436586) (lf 3359083) (lf 3359083)))) (node (node (node (lf 13221798021) (lf 12482723851) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 139651399532616) (lf 1400875) (lf 1400875)) (node (lf 13758980291) (lf 134703731900490) (lf 13758980291) (lf 13758980291)) (node (lf 2023607) (lf 855765298966937620) (lf 2023607) (lf 2023607))) (node (node (lf 7600842271574581133446) (lf 1026943869671735392) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466419) (lf 9372062982216054931510) (lf 1466419) (lf 1466419)) (node (lf 16577716375) (lf 7453178234893030866952) (lf 16577716375) (lf 16577716375)) (node (lf 3424537) (lf 6272640667264605274138) (lf 3424537) (lf 3424537))) (node (node (lf 10330573015638421438472) (lf 9371900836136794882072) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 12953559227) (lf 9372062992111659581512) (lf 12953559227) (lf 12953559227)) (node (lf 1585320401457348696) (lf 7010429357724455305228) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3162439) (lf 765702102512386084) (lf 3162439) (lf 3162439))) (node (node (lf 106113677861009) (lf 7084387488397454164012) (lf 106113677861009) (lf 106113677861009)) (node (lf 1613893) (lf 720657312494387220) (lf 1613893) (lf 1613893)) (node (lf 109412288167125515646877738) (lf 5903633724897170210836) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3473785) (lf 891820483057057840) (lf 3473785) (lf 3473785)))) (node (node (node (lf 79791760605864921497911300) (lf 15301640199) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8633913991695816810634) (lf 128657893703776) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 13758980237) (lf 134705073340504) (lf 13758980237) (lf 13758980237)) (node (lf 1810621) (lf 828750302432985110) (lf 1810621) (lf 1810621))) (node (node (lf 1812111379) (lf 837753097467265048) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503480342) (lf 9371864826031473524794) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426767385) (lf 7453223270889304653832) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227943) (lf 7305793443383040573466) (lf 3227943) (lf 3227943))) (node (node (lf 828750302635262088) (lf 13422362664) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106115691405495) (lf 8412724220483030745172) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369789635) (lf 828747003226963980) (lf 15369789635) (lf 15369789635)) (node (lf 3440973) (lf 882795692824231972) (lf 3440973) (lf 3440973))) (node (node (lf 15235063971) (lf 9371864818334892130348) (lf 15235063971) (lf 15235063971)) (node (lf 125908377247941) (lf 1103472079396962336) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826438291535) (lf 7453178241490100633620) (lf 69826438291535) (lf 69826438291535)) (node (lf 3473791) (lf 108864000081990) (lf 3473791) (lf 3473791)))))) (node (node (node (node (node (lf 548869) (lf 102263909990407) (lf 882809986475393086) (lf 548869)) (node (lf 15235113123) (lf 9150593961442522431532) (lf 15235113123) (lf 15235113123)) (node (lf 7822338331541218279556) (lf 855771898385514528) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13503584176538181550126) (lf 720657307461222420) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 900799099506311300) (lf 15436144742) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 136354743648356) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758931085) (lf 5903588682303826657288) (lf 13758931085) (lf 13758931085)) (node (lf 14093884496544902529086) (lf 738672805482364950) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10403111059) (lf 1026904284635398168) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 9371999934020294885434) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967087259) (lf 747672308155727880) (lf 14967087259) (lf 14967087259)) (node (lf 3424553) (lf 6272631663363885400096) (lf 3424553) (lf 3424553))) (node (node (lf 12550627475) (lf 15435874344) (lf 12550627475) (lf 12550627475)) (node (lf 106115691372703) (lf 9371981933915436531796) (lf 106115691372703) (lf 106115691372703)) (node (lf 15772442819) (lf 693631314334793740) (lf 15772442819) (lf 15772442819)) (node (lf 3490133) (lf 828755801064947750) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1204363) (lf 100064886702120) (lf 1204363) (lf 1204363)) (node (lf 125355399856260) (lf 139650191573046) (lf 125355399856260) (lf 125355399856260)) (node (lf 15503777987) (lf 134702523793446) (lf 15503777987) (lf 15503777987)) (node (lf 2007219) (lf 738671708655091732) (lf 2007219) (lf 2007219))) (node (node (lf 95117487743109) (lf 1053942377691824182) (lf 95117487743109) (lf 95117487743109)) (node (lf 95119165653132) (lf 7527136373262611120182) (lf 95119165653132) (lf 95119165653132)) (node (lf 14966972615) (lf 666607514862911496) (lf 14966972615) (lf 14966972615)) (node (lf 3514795) (lf 101165136805910) (lf 3514795) (lf 3514795))) (node (node (lf 1237015) (lf 125354526933016) (lf 1237015) (lf 1237015)) (node (lf 136902151184537) (lf 8412724209487914467392) (lf 136902151184537) (lf 136902151184537)) (node (lf 1810645) (lf 909801896485978120) (lf 1810645) (lf 1810645)) (node (lf 3309873) (lf 87966836195360) (lf 3309873) (lf 3309873))) (node (node (lf 2080595991) (lf 954875276826345512) (lf 2080595991) (lf 2080595991)) (node (lf 9371806279240076607646) (lf 1103473177297993736) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 61029808136231) (lf 6272640659568023879692) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391845) (lf 7453367402570055188518) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630683653) (lf 900814488306286603) (lf 4630683653) (lf 4630683653)) (node (lf 1035927981061849222) (lf 126456722931776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646789) (lf 134703328297008) (lf 1646789) (lf 1646789)) (node (lf 8523800631) (lf 765693306419363860) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433745) (lf 1053954472319729740) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 8486457137089800208438) (lf 12819226795) (lf 12819226795)) (node (lf 48933972254741) (lf 7305586267904576503816) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260687) (lf 7010483408616565243930) (lf 3260687) (lf 3260687))) (node (node (lf 18143619768341) (lf 8633977029991542095896) (lf 18143619768341) (lf 18143619768341)) (node (lf 103916399648939) (lf 9150539933640156676168) (lf 103916399648939) (lf 103916399648939)) (node (lf 140202833862863) (lf 891787500392595464) (lf 140202833862863) (lf 140202833862863)) (node (lf 3350935) (lf 87968312918048) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 125355869110316) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 1103469879031496716) (lf 1597507) (lf 1597507)) (node (lf 2040037) (lf 909828289194442764) (lf 2040037) (lf 2040037)) (node (lf 3162479) (lf 891806190613872682) (lf 3162479) (lf 3162479)))) (node (node (node (lf 581639) (lf 13691314252) (lf 581639) (lf 581639)) (node (lf 90068884532267569981440010) (lf 128656551526476) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8634004080183119200394) (lf 1103490773510832196) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 206716307144792) (lf 8191246162823429537812) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 2214731785) (lf 1144037459110920203) (lf 2214731785) (lf 2214731785)) (node (lf 12282388643) (lf 8412580091001303466042) (lf 12282388643) (lf 12282388643)) (node (lf 16510402710) (lf 7305631303900850290696) (lf 16510402710) (lf 16510402710)) (node (lf 3391773) (lf 765696602269892634) (lf 3391773) (lf 3391773))) (node (node (lf 101715631349911) (lf 11543085096) (lf 101715631349911) (lf 101715631349911)) (node (lf 35738356244535) (lf 9371900864724097204300) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321437) (lf 8191020978444014092300) (lf 15101321437) (lf 15101321437)) (node (lf 3342663) (lf 90165859450916) (lf 3342663) (lf 3342663))) (node (node (lf 1008911880453079184) (lf 9371783753541599313964) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 55530236715013) (lf 101165002874900) (lf 55530236715013) (lf 55530236715013)) (node (lf 15772237994) (lf 7453160227091591118868) (lf 15772237994) (lf 15772237994)) (node (lf 3375485) (lf 108859033698352) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 286739) (lf 10201686040) (lf 8191264200311683235902) (lf 286739)) (node (lf 55528088969251) (lf 9371972904725949218860) (lf 55528088969251) (lf 55528088969251)) (node (lf 8412670172896167501956) (lf 1103473179177041956) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1007735) (lf 7305631310497920057364) (lf 1007735) (lf 1007735))) (node (node (lf 106507) (lf 15704342539) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 139653412798566) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 630578717843881992) (lf 1695823) (lf 1695823)) (node (lf 17114775742) (lf 738672808166719510) (lf 17114775742) (lf 17114775742))) (node (node (lf 1220629) (lf 94568200896536) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 8265042170506912530496) (lf 100617327796375) (lf 100617327796375)) (node (lf 14899970202) (lf 7305658325498614562824) (lf 14899970202) (lf 14899970202)) (node (lf 3195179) (lf 738678305724858400) (lf 3195179) (lf 3195179))) (node (node (lf 6241394715) (lf 954863182198259752) (lf 6241394715) (lf 6241394715)) (node (lf 105015911309487) (lf 9371972933313251541088) (lf 105015911309487) (lf 105015911309487)) (node (lf 59930162274341) (lf 6272613637970259607564) (lf 59930162274341) (lf 59930162274341)) (node (lf 3162463) (lf 909818389160394790) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1597587) (lf 116557292929064) (lf 1597587) (lf 1597587)) (node (lf 30239321546787) (lf 116560715481146) (lf 30239321546787) (lf 30239321546787)) (node (lf 48933166964805) (lf 1103490771497566246) (lf 48933166964805) (lf 48933166964805)) (node (lf 135256306630834) (lf 747678905225494548) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 918813498284261508) (lf 1026922976333217803) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1433647) (lf 9150449851752004452406) (lf 1433647) (lf 1433647)) (node (lf 15101173961) (lf 7305577260705321746440) (lf 15101173961) (lf 15101173961)) (node (lf 3211529) (lf 7305793441184017317910) (lf 3211529) (lf 3211529))) (node (node (lf 10256632912558071889926) (lf 139648178307096) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 136351858475160) (lf 9150611986836148224064) (lf 136351858475160) (lf 136351858475160)) (node (lf 14832804045) (lf 882806691161735176) (lf 14832804045) (lf 14832804045)) (node (lf 3473719) (lf 909828290536620064) (lf 3473719) (lf 3473719))) (node (node (lf 6375596055) (lf 1053958868151468072) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028256) (lf 1103486371437723656) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007367) (lf 747674509863337996) (lf 15504007367) (lf 15504007367)) (node (lf 3539301) (lf 909818390100131878) (lf 3539301) (lf 3539301)))) (node (node (node (lf 11074084997) (lf 1053936877918584843) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 112163608428616) (lf 22542605918217) (lf 22542605918217)) (node (lf 1663051) (lf 134705073340464) (lf 1663051) (lf 1663051)) (node (lf 2040055) (lf 909808493555744788) (lf 2040055) (lf 2040055))) (node (node (lf 1695883) (lf 1026937272601968724) (lf 1695883) (lf 1695883)) (node (lf 35737416605737) (lf 8412724203990356328502) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510330671253) (lf 5903651732698609958920) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293461) (lf 720660608680460314) (lf 3293461) (lf 3293461))) (node (node (lf 48930482233367) (lf 8265060162915189489688) (lf 48930482233367) (lf 48930482233367)) (node (lf 105015911211163) (lf 9150593976835685220424) (lf 105015911211163) (lf 105015911211163)) (node (lf 1826975) (lf 5682263784414951669772) (lf 1826975) (lf 1826975)) (node (lf 3506497) (lf 7453232293481722200100) (lf 3506497) (lf 3506497))) (node (node (lf 4362346513) (lf 139649520484396) (lf 4362346513) (lf 4362346513)) (node (lf 13356277955) (lf 76974068727820) (lf 13356277955) (lf 13356277955)) (node (lf 136354878750920) (lf 855760900920426508) (lf 136354878750920) (lf 136354878750920)) (node (lf 3482023) (lf 107764488110128) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1630343) (lf 14228185172) (lf 1630343) (lf 1630343)) (node (lf 129204227498147) (lf 125358553464916) (lf 129204227498147) (lf 129204227498147)) (node (lf 12249124504285601153092) (lf 134703328641092) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1007723) (lf 81371243151380) (lf 1007723) (lf 1007723))) (node (node (lf 10805715085) (lf 1144039658134208523) (lf 10805715085) (lf 10805715085)) (node (lf 837769598262853778) (lf 7822320309438543102010) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332287332377) (lf 6125057697579801018376) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244321) (lf 891797393312710682) (lf 3244321) (lf 3244321))) (node (node (lf 101715094446217) (lf 954857684640038952) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823350956079) (lf 8486529206778466173004) (lf 69823350956079) (lf 69823350956079)) (node (lf 123709958095008) (lf 675616913140924428) (lf 123709958095008) (lf 123709958095008)) (node (lf 3490121) (lf 909828290805055524) (lf 3490121) (lf 3490121))) (node (node (lf 2617548835) (lf 7822320301741961707564) (lf 2617548835) (lf 2617548835)) (node (lf 117111478853827) (lf 134700107235348) (lf 117111478853827) (lf 117111478853827)) (node (lf 7315742797) (lf 6125012668180596998164) (lf 7315742797) (lf 7315742797)) (node (lf 3473789) (lf 909831590682116158) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1106053) (lf 1116976279532273688) (lf 107759522218052) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 109963377180726) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630151012419) (lf 1103489671851704356) (lf 56630151012419) (lf 56630151012419)) (node (lf 1007715) (lf 6125057704176870785044) (lf 1007715) (lf 1007715))) (node (node (lf 1155211) (lf 16644137080) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786292772) (lf 7379535399074901999670) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6375989319) (lf 7453115184498247565320) (lf 6375989319) (lf 6375989319)) (node (lf 3187075) (lf 747680007421476886) (lf 3187075) (lf 3187075))) (node (node (lf 117108257235091) (lf 9150359763266782461976) (lf 117108257235091) (lf 117108257235091)) (node (lf 9076653869361651925158) (lf 7822338327135587500096) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810525) (lf 765686706665242632) (lf 1810525) (lf 1810525)) (node (lf 3326251) (lf 7305658338692754096160) (lf 3326251) (lf 3326251))) (node (node (lf 1279072873855795212) (lf 1144016568389681192) (lf 1279072873855795212) (lf 1279072873855795212)) (node (lf 140200551866527) (lf 9371981942711529554020) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076771388835266596) (lf 7305631306099873546252) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3318163) (lf 891813892429758502) (lf 3318163) (lf 3318163)))) (node (node (node (lf 872488965) (lf 126452897726504) (lf 872488965) (lf 872488965)) (node (lf 88858040197222780681601030) (lf 128655343566906) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1477229061188665412) (lf 134701583302698) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 2040053) (lf 7453232284685629177876) (lf 2040053) (lf 2040053))) (node (node (lf 253969) (lf 1116994971498381370) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 8412616117599299239990) (lf 7449485359) (lf 7449485359)) (node (lf 1843401) (lf 666607519023661064) (lf 1843401) (lf 1843401)) (node (lf 3326217) (lf 8191264178321450680342) (lf 3326217) (lf 3326217))) (node (node (lf 10268893331) (lf 8412580072309605793816) (lf 10268893331) (lf 10268893331)) (node (lf 34638576050203) (lf 7822338331533634011208) (lf 34638576050203) (lf 34638576050203)) (node (lf 1576312652513787934) (lf 101164197462024) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3440955) (lf 855771896036704288) (lf 3440955) (lf 3440955))) (node (node (lf 12819112095) (lf 1144037459110920232) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421857) (lf 134699301928968) (lf 106115691421857) (lf 106115691421857)) (node (lf 15503777959) (lf 7453250294686092181516) (lf 15503777959) (lf 15503777959)) (node (lf 3457383) (lf 891806189405732906) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221601413) (lf 12214255627) (lf 13221601413) (lf 13221601413)) (node (lf 1333088032240467976) (lf 126457259802696) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12175328513094792527882) (lf 104465953677374) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 17114783927) (lf 909828289731313684) (lf 17114783927) (lf 17114783927))) (node (node (lf 1433759) (lf 1144030862041055243) (lf 1433759) (lf 1433759)) (node (lf 11215841098488869093392) (lf 9371972910223507357750) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1098999269653250196) (lf 693629112627183624) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3277079) (lf 828752501724708890) (lf 3277079) (lf 3277079))) (node (node (lf 48929945329673) (lf 8412670144302153367576) (lf 48929945329673) (lf 48929945329673)) (node (lf 855787295844155546) (lf 9371972920119112007752) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1843297) (lf 6272559594774731063308) (lf 1843297) (lf 1843297)) (node (lf 3195205) (lf 7010528450110397169700) (lf 3195205) (lf 3195205))) (node (node (lf 87046201075363972919787536) (lf 8412535047308448284716) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235342531) (lf 1103492968776024076) (lf 15235342531) (lf 15235342531)) (node (lf 61030076604459) (lf 909804096448970764) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408249) (lf 891817184522125360) (lf 3408249) (lf 3408249)))) (node (node (node (lf 40134926082057) (lf 15033491552) (lf 40134926082057) (lf 40134926082057)) (node (lf 129205167022243) (lf 139652204838996) (lf 129205167022243) (lf 129205167022243)) (node (lf 12249124504285601103884) (lf 134703462858822) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1711434936395595868) (lf 693636811892932630) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 1319057) (lf 1144042957541720170) (lf 1319057) (lf 1319057)) (node (lf 11437512784544503578662) (lf 9371846811632964010042) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769417) (lf 7010501413119470108680) (lf 66526963769417) (lf 66526963769417)) (node (lf 3227941) (lf 909828290133966874) (lf 3227941) (lf 3227941))) (node (node (lf 828750302635278484) (lf 12214255656) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 96111964126363120197550110) (lf 9371981929517390020684) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 7181492323) (lf 6051225687487578062860) (lf 7181492323) (lf 7181492323)) (node (lf 3293515) (lf 7453340379872779288612) (lf 3293515) (lf 3293515))) (node (node (lf 11208532131) (lf 8412634126500250615852) (lf 11208532131) (lf 11208532131)) (node (lf 117111747322053) (lf 1103469879971020826) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315497005) (lf 7010456383720266088468) (lf 7315497005) (lf 7315497005)) (node (lf 3383707) (lf 107764488454212) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1597573) (lf 94567060045864) (lf 1597573) (lf 1597573)) (node (lf 125905692565637) (lf 125356540198966) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736546106405347334) (lf 1103503965503078436) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 679987) (lf 7010501419716539875348) (lf 679987) (lf 679987))) (node (node (lf 1155085) (lf 954863185889493046) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 8412553067204515938358) (lf 95119232770189) (lf 95119232770189)) (node (lf 1695943) (lf 5682263782215928414216) (lf 1695943) (lf 1695943)) (node (lf 3260675) (lf 909809593067372566) (lf 3260675) (lf 3260675))) (node (node (lf 116558434312338) (lf 109961363914776) (lf 116558434312338) (lf 116558434312338)) (node (lf 9076653868811560468630) (lf 9371864829330008408128) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241820749) (lf 7453250292487068925960) (lf 6241820749) (lf 6241820749)) (node (lf 3178801) (lf 7305676353091263610912) (lf 3178801) (lf 3178801))) (node (node (lf 2214846491) (lf 1026930672914726952) (lf 2214846491) (lf 2214846491)) (node (lf 9371810785588751548590) (lf 9372063010803357253738) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 125909316706469) (lf 828752500785184780) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440993) (lf 101166210727974) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1409392645) (lf 139646432772107) (lf 1409392645) (lf 1409392645)) (node (lf 127005338427555) (lf 112163071557696) (lf 127005338427555) (lf 127005338427555)) (node (lf 13490512069) (lf 134701583810602) (lf 13490512069) (lf 13490512069)) (node (lf 8523817079) (lf 828755799856988180) (lf 8523817079) (lf 8523817079))) (node (node (lf 81605370723245044590002182) (lf 954875280517398604) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 8265060179407863906358) (lf 4228243495) (lf 4228243495)) (node (lf 5704933443) (lf 675614714117668872) (lf 5704933443) (lf 5704933443)) (node (lf 3293453) (lf 6051252716781923729434) (lf 3293453) (lf 3293453))) (node (node (lf 12282159251) (lf 7527172385566955733016) (lf 12282159251) (lf 12282159251)) (node (lf 11585104749883086422042) (lf 9371864833728054919240) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 17114603743) (lf 855758701897170952) (lf 17114603743) (lf 17114603743)) (node (lf 3211583) (lf 7453376406470775062560) (lf 3211583) (lf 3211583))) (node (node (lf 14966579355) (lf 109962706092076) (lf 14966579355) (lf 14966579355)) (node (lf 869299194305118368) (lf 666609718919331852) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15504023753) (lf 909804095509233676) (lf 15504023753) (lf 15504023753)) (node (lf 3391851) (lf 909828291207708714) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1105927) (lf 12483387450) (lf 1105927) (lf 1105927)) (node (lf 58827831877675) (lf 116561923440716) (lf 58827831877675) (lf 58827831877675)) (node (lf 129206375243971) (lf 16443179096) (lf 129206375243971) (lf 129206375243971)) (node (lf 2039929) (lf 7453367392674450538516) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 1035951068658057312) (lf 1187857) (lf 1187857)) (node (lf 3959873587) (lf 7379562422871689527354) (lf 3959873587) (lf 3959873587)) (node (lf 16577519767) (lf 6051252706886319079432) (lf 16577519767) (lf 16577519767)) (node (lf 3490073) (lf 828753601236353050) (lf 3490073) (lf 3490073))) (node (node (lf 88520954929301) (lf 8412724187497681911832) (lf 88520954929301) (lf 88520954929301)) (node (lf 12685107373) (lf 8265096220299510841420) (lf 12685107373) (lf 12685107373)) (node (lf 12986944728738600517664) (lf 7231790286609372577804) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211591) (lf 765702103988781092) (lf 3211591) (lf 3211591))) (node (node (lf 123708011454617) (lf 7379535393577343860780) (lf 123708011454617) (lf 123708011454617)) (node (lf 46734412128323) (lf 1103472078591655956) (lf 46734412128323) (lf 46734412128323)) (node (lf 109412288176132714901618730) (lf 6124994653782087483412) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3506553) (lf 909834881834975280) (lf 3506553) (lf 3506553)))) (node (node (node (lf 79791760605869319544422404) (lf 15301927012) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 8633913990596238000266) (lf 136354475212896) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 121509793849541) (lf 16442572888) (lf 121509793849541) (lf 121509793849541)) (node (lf 16376365244) (lf 7305631311597431685142) (lf 16376365244) (lf 16376365244))) (node (node (lf 1812127763) (lf 864774695634141208) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091763) (lf 8265096210403906191418) (lf 105015777091763) (lf 105015777091763)) (node (lf 12691792317210304249880) (lf 738665111585325064) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260711) (lf 882790195266093082) (lf 3260711) (lf 3260711))) (node (node (lf 1269787) (lf 13690830888) (lf 1269787) (lf 1269787)) (node (lf 106115691405487) (lf 8634085149367948017748) (lf 106115691405487) (lf 106115691405487)) (node (lf 15369789603) (lf 7010456379322219577356) (lf 15369789603) (lf 15369789603)) (node (lf 3457357) (lf 891802892078989348) (lf 3457357) (lf 3457357))) (node (node (lf 11476983971) (lf 8265096202707324796972) (lf 11476983971) (lf 11476983971)) (node (lf 117111747289221) (lf 1103473178908606496) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438291503) (lf 693635712381304852) (lf 69826438291503) (lf 69826438291503)) (node (lf 3506559) (lf 111063023157322) (lf 3506559) (lf 3506559)))))))
set_option maxRecDepth 524288 in
private def p37221 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fa8d2c2b92195468e3af87738fca1dca360c061017e1b043f186ad00fa001411551a185e643528cfc037014946760b381e08d9302fc36487970f96181a8cdd13b0e211b1605f86c5227601f2365c6cb017d466638887d30daa465229dc6830a75465e341837aa32b01840a6812ca327175c22b5189818a032c8c4469d80c21a723e8c6c1017d08ae11582388c431fac3e886208e0308dc38087970db204ca35fc6bf0e01431614190c4a3230184127803b00f1463e19b8376a31b44ec391518b80c201ec876d0ed0d59462624380aea30f05340738251056643528c2c0e923070eac16d51218d06181a86ac061221e1e5c3808237001e001486a510f80c21ad436c91208477443c11d47438f921d0a872c015017e439434c51818f2e1c52873c09b21cd41de83b831e8eb31f4c3ac505580b241528bfc1f9055145f6080914a8ecf1d1c3b35105a20a02fa14fc055053e45ee0fc8220a2f31b0c05f50f583ee43d28bbc16d066545d689d86bca2e703fc0954261812609828b8c7090fb94576318915ca2df0b3c1d9516d86d20eb239ac7eb0e691afe3cb86bea2d706e40f3516985060b628b3c7d90e994596495811314e5458e33191618cee1f5c3f587e88e131f3c3845119818a034488c515fa10a157a8aec63f0cc5456e13190dfa1be1c428acc53109c9455e88987108fb31f6c3ec50718d9202fa3c1c7eb0f051c36386907105a944c60f99131219545560de83a6a2a70b7c1b9833aa2a303bc88047f58fee1fd4855514f81e60594041514d81da1a8a862c0c5019643128a5c06b03820c1c0a1513f82e244fa814c1712051452613180bf21ca1c3a8a3c7e30e1945160768082a28701a407a844d011545063e986fca27f0ee407981e0a27b03d4041513b8fa61ac2864c06504a2432289cc0630259442e031910a8e671fdc39951378e1e446c16b5067809a419a864c03900f11aee3f286baa173432416b4689a1721a2289ac631217242aa355c6ab0fea4262899c09300ca07cc892913184c644be37d912d8fca1c3a887d10f0df944ae0329124a20b1b043f186b8a1fb039437cc28f05ad1a8e04b90fc8d431d9c05f86a30d951a5e37c87010d2e1a84356876522091d8636280be8d3b02fc36086c50d2e1a743568761220b441403e51298fa61d82893c7010f2e1d92892c1f30471448e1e68420a24301e4001812aa23f013c824511d8d76446e3f28720a23301340415117813a445624e80dca223444405f510da21a02fa889c7d30da9444636a910f8fa61b12886c6c720c604aa885c0bf0d8a442634e86d50265441e05f86c905b21c9e3508726a20b001c20d51038bf22722880c097218943fe3f186d0a1fb012c05650e380c6438a87dc145010543e6031803b01ce053487bc079218f02fc86386aca1eb0b24036830504851b8e3e486e2a1e710f420450f182d2139a868d0d10df143be0d3812aa1db1a5c368812ca1d71f8c37c50e980d2020a873c1f905011d763f1875ca1cb1f9436150e381fe438605f86c521bf1a7436a812ca1bb015405650db8202050a86cc16f0105435e36b87c90dfd4356095807921a71b44868c7e30d59433e3508700a19b1fe43dfc7eb0f7d08ae38080bf0d421b22111c223003a08aa865c1f3046d432605f871f218f1f8c36050c580a602b2861c0c5018e0e9a860c06d059207dc121408980d20222858c63f21621a1a85fc01f0062088281dc051207542f632290bb8d0e42e63fa86ab0fcf1f9c33b502981e6020a1d0c63f20510e7e1d080d7073d42de31d83f70e6314bc26846a98d521cc285ac63b0cd542ce10082030c5d42c63fa86ab0faa1982849c51d212542be09d831aa15b190433050ab8c7e4262847d08f0e6542a607b81e6a13b19dc2b0909d0fd1429e3288637064619aa353c7a10d4e1d3c1d750a583f600ca851c6470d1142861d782f9213f1d24394c7f70e5142763f5879ca137074c1d750998cda1a2284bc6310c86198a84ac5290cfd424e0e6855ea123192c34746df8d4e1b7a847c7f70fa91a96352872d05f14236016802f0b15422e1638278a1130b1413d50878aba42163ec87db0f3d420e323836d05ed420600d802f080d41fe04d81f9058e09ea83ec1f9053a09e283dc4db021941e6082811aa0ef057c080811aa0eb046c0168226a0e70b5c37c90718fc61c7a837c35f06b11cf63f1873ca0db0d8433f506b819203640f1506980de1964215506780d203cc0b58084a0cb1d8c831c7c90dad418603784a320bf10ac82ec5af0b6618ba82dc6330b32416633b87a90fb61fb20fdc1fb03fa18ba82bc65909c601bc251842aa0ab05b408d505381e606d40b281e0a0a318a4272504f81e606d40b281e2a09b03cc034817101051e3e3f1878ea097030c0f5c0d103cd07960f580c503c94126034844d010d411e06b81e6a07301a481c50458ada19fa821c5670cfd15a60dc81e30ad219fa820c4e509c6196481fc49f207b01bc21e83cf085540ee03480f520731124043503780d2127c221842aa06b01a407a8449010940ce33b83ad0fd21fac3a550318c62198c2c9902f8fae1e9e3f587a6a05b0a5c38dc6770e361f3c3f7502b8a5a19fa814c6630d0e409e3ea90258fee1fd2811c63109ee199a332c6310c861992810c67105be0d9c19c501f83fe0b14125501d84660952330c6310cc1) (ReplayFast.packedGroup 6 0x2b40f181e10a5a0d8433f86250bd228da87dc6a3025a344477190fb2377059c7cc50fb836a03bc035814321f606d48dd50fb803630c487d825323d143ee00d80e9186203bc87d81f123d33d3c8d5c0ef012e02bc05681e3227b0a8c81550fb80360cdc04982b5012e099c38787e5015a1c848d546a3825a1a8c77890fb1b7e446489e91b1831a3c9289ec06b036a05940a151198202064472750fba1f63f4a351c12d0d46446477691b11e4244f48f3c18d1b6d44f687d8fbea2330ad4035809303e646c48ef91191b0a3b3414382630e1e1f9439091d1049a3bdc76d8169009e44f288cd1191b8e063479751e5850e371a88cd1e300d605a40a1911923c1478e08091e1a3c206340c58d62a3c336640c88e10a3a30ad48e851dfa3be43ec77b51df81da01ac87d91af1e5e475e0c58e56a3a303ac1d582d4a36301ac0da8165236146fe131870f0fca1c8416a91bb875207828d4c287050a368a351cee30d463c6488d91a7831a36b288dcf9921f7012c03591be8dab446c38746a380d606d40b28143004e006c0808e370d4606446d646a381e630c4829904f0d4602bc1b0902a825b04b436a8fa11fb23bec7e08eab20523cd487d915b831a373287dcefb01fe069c0489199009603b403490fb22b5466607691baa2b707cc159806522b540a68148dcd23323ddc027904d1fdd4666159809103e60a1c131870f0fca1c8407290ed849a0b5a814c069009640a47f746d58daa3bc47c78fb91d3e02440d4833701fe019415f81f305e6479a36ac2b50da2020c36a8eed1d3636dc0d480ff05e61c047ad90ed231f063479050ed809e43b2380c06503de093438046d5856a024c0f986d51cea35cc19b82670e1e1f943908ea5231e0634740518f850e03948de81711d1a093416a83a906511b560f98093056a442436a8d851d9a039414383ab04c61c3c3f2872105b11b5617981ad03e6024c15a833704ce1c4438787d30fca1b5439f90df231e05141d483ab22e70ca4797510985e607cc0498065056a45a46c2828704c61c443e986fd21960934884804f1db545a617981ad03e6024c03282b5066e47a2041c0691dc636b40c681911e3238dc079804d02d6020a86cc4431f551b4603480ed00961d0486c8eed1d3643ec02580ed056a437c36887e30e3e43b479080eb075645a435150eda09a3efa86cd0ed21b239d2898c04b01da01a487d50d985e606b40f9804b01da0ad48988ecd22e61f4c86c8ef6a2e7024c07687112376098a86cc06500d21b548e790d91bf944c6025910980d240a477b50ed83e6024c15a833704ce1c443e986d5009603b403490fb009603b403490df1d4a470c740818b21b2379a86fc1a900ca0bcc8b947418e823b8a86ec06321bd1d0602580ed00d243ec74a80ff00c606a47c4833701da0ad486f8714825b44240968fa11fb23bec7e08d3d01d207cc048825105661d0275cc0ff034e1ab43f186d123293ade07f81a71d6b03a403290ed21911d068ef809705060a147bb8055235104b68848eb51f1e3e246888ee31d2a0cdc0d480ff025a3c640c58e372332014c04982b504ce09940f681f1050608847a7412d80c20ad407787150e221f4c36a812c8e2b024c04b826704ca07c414190dd1e9d1b5e8eb81a901d2018419b8093056a45cc36886d70daa1f8c3e487d30d5a1c54389874104ca0b3c8c7471580c2024c88787970e2a469c1334eb5a212019415f913123a20bcc73a8e9f19923a6c04881a904a203a419b81f304ce1c4438787d30fca1ac436187211d723adc75a91831d013ad607480ef03723ad41d481e1028a05b48648de69d6b03a412882bf05aa0a0c8a88de71d6a055c8644eb981d202fc24d8eb8a3bb014c08d5131857e01948988cdd1de23bb473a80e904a2024c0f981ad230e432c86a8ecd0dfa05243e98dfd0e2245441418262a2630afc0328091035244c419b81f304ce1c4438787d30fca1b5437e873f2196463c8e983a923ba3a7c8b98145065147760d4806523c944c60d482bf23ba3ee2884d1e1221244c47c78f891a223b8c74a8dad056a024c19b81a901fe0a1c13287110fa61b54030812d825a475e0a88faea2630bcc8eb8e74a213478489891e1012206a48f18f8f1f12344474a8dad056a0cdc03080ff050e442413251e38352024403282bf23c63ee474f833703e647a607f91e784ce44268848710a3c70afc03281a90122478c19b81f304ce1c443e986d50dfa432c8f2c251199203fc09951e3857e06a48eece9b1a3e09448ee51e19f423f6477d8fc11a7a3734159809103e60944074828723bf44dc13151319dc633747788d851dda019415f8251011e0a1c89851dd81d2476e86a91d982a23f228ebc091057e0bcc74f8cc91d3635cc12880e9066e07cc143913704cd1d163cb8744a3ab19f41de51d39fa6094469951d19f320bcc75247798e8e1de28d7c04d235d473e07d81470255473603681b50616050a8e5c1f7044d04d609a810ca393108c27346c7817e1b1c3e487930a6d40d60289034a38f01a40278086a38b170c04351c3809641328e0c6c7017d46fe0b49144a37b013c82651bb85061a8a8dcc1b509c946de011801d236b111404351b389420372882d105014946c60a1801b229d46be0b080828d9b1f2436651ad8eba1ab28d5c28305a946a607880aca34f001403c423b8476)) (q (ReplayFast.packedGroup 6 0x19c20d4453812a114a20cc067083110860338420883f019c20f423d80ca08f211cc065047104ce0318132825f018c097413180c604c2095c0630255114604a845088ab025422a44cd8c6a1332265c6350995099e049826688af025422b46638c62198a342c66d0d090ce63388338867f19c419f433d8ce20cf219dc6710675199e3188666899318d426446878cda1a1a132c09304c9166631985988b2318cc2c845938c66164a3e5c06b235d1f260b391cc8f6b1f6c3da476b8fb61daa396c7db0e591c1e3ed87068dbb1f6c36e47a98fb61ea23e3c7eb0fd11dee3f5877a8e331fac38c46e78fd61b9a34dc7d30d351bde3e986f68f471f8c3e846958fc61a523b8c7e30f8d1d4e3f187708ea31d4c3a8473b8ea61cea38ec7530e391c2e3a9870a8dd71d4c37546e18ea61b823d0c7a30f411e1e3d187868f031e8c3c0476f8f461dba374c7a30dd11f0e3e787c28f6f1f3c3db477f8f9e1dfa3b6c7cf0ed91eae3e787aa83eb1fdc0fa47bd8fee1ef23d8c7f70f611d1e3a387cc8f331d1c3cc478d8e8e1e323cbc7970f951e4e3e487928f171f243c546f18f921bc234cc7e50d311d5e3f287568deb1f9437a46778fe619da3f6c7f10ced1fa63f486768de71fbc33b469f8fda19da0fac6f303e9005634f80148d371a6c00a46998d32005234ac6950029403e19b81a905760dda804c0652349401607f806321dd3ece076804b21d13ec6034914e98c706dc89f4bfb8c9e42d2387c09b21111c3604d908a8dfb016483c46ed813641f236ac05d207102d604b80b48163025c058424380da090a233c09d08cd092e036824a848f01b4123424580da0912124c06d04910a0604d828084f3026c13c427b813609ea13ec09b04f909fe04d827e89a718ec269442b80de10aa0a1c06b028502160348084811701a404540af812e02ba056c097015902ce04b80b28b4718e42d144d58c761352268c63b09a1135e31d84d6810f01a4043466b8c6e19aa0c4c09903111b0e0b1917c8d4703d488f412d80da407a088cfb30932436205fc12d02223e8477d86a31e6a456c7ec86a31e6a3bec0cf8fc101221b5469e818b1cb602fc0b18fee8d631c3413140bf820203ac03581430386403c862825103e60acc032826322661c4438785a50fa61f9435886c3017e125c804903f200a47d480646d58daa05a47f746d5809601ac8a246a39df61c9472d86a303223732351c6a302ce3fba351c1b518c62fea088c12d0d461bb40888ef11b7e44647e991b106d701ac0da81670285044615a811106d63b8c66e8d851dda3b34128808f050e07cc13186d523a10dae1b586fd231e36da37ec091056a01ac19b81f323e63ec48f182670e221c3c3e987e50d621c8420b82510dfa094407490cb224a0a1c16b51259b3205646eb50cb80ca01e401a811a8dfb38446b1828723a1105e674818d192d0dae8d38f18822304447768db70e4a064472241118e4a06d415a806b0126105c6fe8ee319ba361401c806503e603a4128828704c61c4438787d30fca1ac437e872123de432c16a814502220dac0a1802f23d9105e0498725036a0ad4035833721b607cc13387110fa6105c0a1814502ce47c220bc2b501260cdc0f982670e1e1f9436187110fa61bf4358869b00ca06a401780f921f603a412880bf224a123c2d291f9032200e400a807d082e10b42158dd2a3f316942478d63006e005403e8417085a10ac73250fb9962064464b50db9b5a3d160c88e368e4b06d4035815f21b51bb609686ed1de23ee47e987251e4a062c727816303163d14727472580d606d40b38143003604242f4c35b0bd11bb6351812d0dda3bb47c48d1f0352094487d8f210316391439291f782c63efa8c4c58700651c96080806b02861c947e5c1591f911c960e18fcb075603a439281d70ab63f22392c0e9056a1bc43e48725230543ee87d918582ce3efa87dc1b518762fee0358143003647aa398c6b10fa61c8c16d46ed8d4604b45fd86ed0e623ec466e8ecd1e7e37f4864c1631ded3ec60f98093056a01ac19b91f304ce1c3c3f287211f62058c7978d3323a646127d8c2b51f611cc67718f19031638dc0b18f988ddb1bb43988cdd1d9a3cfc6fe8f458202477279fc25101d20ad40a990c90d621f4c39191828e6307cc0328093056a01ac0d4833704ce1c4438787d30fca1ac437e86c30e4247cc87d81010286070c39880e904a202fc89285a523120eac7a284971e7e40fc7a18f3b23eb00f421a807ca3130ad416d4731818a04040298097176a047405791890e6147ce15a809303e60cdc133870f0fca1b0c38887d30dfa1ac434d81a900ca03f40c58ce901d2094401c80bf224a005403e848f0b4a0f1c209842d08563cfa87dc2b5012607cc19b82670e1e1f943908fb199623844074825123051bb604982b500d634447718f1901d206a419b83ab031638dc0808143018a070c7d886ed0fca1c3c38a46ed80c21b0c376873f017e0de429981d702b23eba5fdc093056a1a8c09690fb03e62fec0a2816702be47c43e9871104ce0cdc77b51f18d6234cc72b91ef81d243225fdc1b500d6050c00d810906b617a40da8bfb23d547b60f9806501261c4438787d30fca1a6c35886fd0d86005403e9125017e104c21685a5091e10ac78051eb81de025c05681e1235647a61b082a48bd303bc04b8337015e) (q (ReplayFast.packedGroup 6 0x3d3c86486ad00f2020401e842d08663e9c7d590cb8b42121c1e78408a19303fc862d0ff0fd142d624380b0a1630f3c205507780a63e8282ac1f10076414e131919b00f140a605f8f19234e3c640768fb31f3204460a280eb033e0ac404981691d2a018c07f90291e9e471c08890e0a0530ac414281f11e8b437413140bf810602fc6d68f99205205b47a25029877206dc07b81e0a01f03dc0f14fef856207c47ecd13704c53f0633b8f3f8ea20eba79ac52d03cd3bee1e9862e8df301e48699004817f020c61880bf1a221be41298f4f1f320ee402a80ef036e02b4057913d03cd1be67cc80bf1a2203a404181b718621be471b8dcd82da3cfa37cc74302ce1be474a4743877203bc0db81e08e2b1954389c5450d191be601c80fd034e052418ec079062b1ab487f9138817f470c7cc4083817e020c18e83151de23ee46df91b11fb207cc0c88e4f05760cdc17881a904ce1c4c3a1837707521c448a082370da2474c693816d049e3d948bb865100b21bf483b46d181e617a60b58417809a43a218ac31d062a105c6db8f21031a3bb220bc31501060acc18e81f30bd244b439084171df63b346c283ab01c60a1c16c4417810602fc17881f305660c742f48711228208dc128824d0e261d0c18a84170df23cbc3688fee8df31be438a818d1e691c5680783a907564784786816f009a1fcc19985cb01111be66cc8dcd0da30eac80745e984c617a41438d84862b020c3688315049a09447ad8fbf237a347a18ac0bf01061b44776831d1b6e0c5437c8fbe8e0303dc25e46f98e2a1c0407290eb0e3e0acc37c4f778f021fb238ac2b305e208dc0f787019eb6064438a8e44862b3f040d482f1062a3a6c07f87011a3e094417880e5056606a407f870123b6347a69ec6ff20c604ca380c2b3237a1c047ad46d181060acc18e80bf05e207cc3688d3d1b0a0a1c1318711228208dc12682511db63bdc8de8cdc9a7b07cc15985e90e221c4c8a08743046e093412890291a7a3ddc0278fb0a0530944126900f0752414c67e91d321f61c5608090548da3020c0f982b3063a02fc17883150da23bec6c28e75050e44241318cdd0e2209448a090088da307cc15985e90e22444c8a0823704a21b448148d3c8da3094412681a90da21c5466446d1a37a45a474645e984ce098c19b82871b990c7604180bf05e20c743688fd91de23ee469382bb066e07cc13387112226450411b824f1fa63d9402a85e91e4a062c7278e5b1d3e3f2e0808eab82c6046a72dc14d200917a669382f11f7207cc7ec82bb1de20cdc1338711228208dc1278f6500aa3f4c72d81b502ce0c0c2f44e5b83523ee419b82bb03e6099c38891130e2a3a7a368c31d010602fc17886d11dda347c72d8f210fca062c74d8e4523ee3f2c75550a385063e8607880ac9d570bc43f28e9b04a20acc7d0823703de3aaa7d0c2f10fca3a6c07490cf0d6a4644755cfa11eb5396e07482510566396c8c282b304a203a472d81b518760bc475581ef1eb6403602a91aa9d5730ec0da8f3f1c8a09441598237219e1ad47558fc982ae3f2279fc05323d53aae0748251187601e401a91ea9cb73f040d482f11d3643540a281491c8a4774174873f8cba0c7a368c08305660c7405f82f103e61b4439f8d3d1df63cd412887e5031640247558e5b0df644b413182851eee04ec7d0473f83e60acc1788f3f04a233a466e83ab066e403c133912d0e7d3cfe0f982b305e2402437d912d04ce098c19b828519ba3b3476d8f3f0fca37f473a90c91f43040402a811a8da307cc15982f10da234f412890090df6433c89686b504c60a0c8a88e5b23de055c80646d185e21b440da8fa1049a094467e91d3176a01540b391ea9f4303bc0f982b320121bec896826704c60cdc14182851db61d0602a80ac8da307cc15986d104a233746648337035203fc13387110daf444c09946d183e60acc80486fb219e44b41338263066e0a0c66e8e7522a203a40d6910f029237f218ec31d0da23c94778818b1c9e3ecc0b78fd28da30c748ef8083017e0bc43688eab1f823bec36b824d0d463dda36bd0090dfe418c8989004863b012c05f904d1f620c5618a862b06390996893841a810702fc1788ee31f423e247c78337057606a436b8dad21b60a1c07282650e221c4c89691130e861c8480783ab1e323e640418d110e2a3a5408090551e9e094c16b471581fe04ca36bcee31f4206a47c482bb066e3e3c05f82f10e82344436b8f1907560ddc39f912d01e21c5236bcee30dae3a548dd8ee30dae3a540da81a9066e03bc15d81e10e2a0ea4389874306ed1d067d08f8f22361d02845c49b224142260d590e28d630ac4358507d811e4412115c065045508ee032823a8d1319b4344505f80de417a34bc0670d2d41e60d090f8a0af415c272506187aa418283ac2b5230540e604a91928a77126c29d501f8926448a3fbc66d22690e8633683a08fe7016483a47f18342473a3f7c06923891fae03791b48fd306848ca47e58342461a3f1c08f233d1f6e15c91328fa719c48a947d180b208823e7c66d21611f3633690a280fb018403e407980c201e203fc06100fd01ee030807a8103018404045df8cde177a2eec66f0bb9176e33785da8bb319bc2ec45958c6616522cbc6330b2d08de0328236814b023c05242638126098a0c1c09103051076033841c8837) (ReplayFast.packedGroup 6 0x3896151867e8daf03c424480ae822303c472b8e8d02221b5c66e8ea51bfa302e0298c0a8fe71ccc3f346d781e2044472b86d71c4a014c3f94e259cca389402a87f381e23d0a088c1110fe53cbe86286ac9db700c42044e6582a605647344111828a395c746811119ba3b3482a816d1db6399402a911e9d4b07cc158815323de41543568edb228e015488c4e25a0aa062c71247f3810604443f98ecc9d1b012c07690489caf02fc7714cc98316393a605d11f0e8303ac7d846d781e2020c05f86d10dae067c6058741028a1b0c66480ff00a6447c0f982b11e891d0605f86d10dae302c0758bb50e8242d467e4c0b80a61d0e0b790e88daf302c3a186d7028a07cc158804b02d244640cf87112226062c8778de6981703b436b47439f661b5e0c58cb08da302fc0418111049a09443a186d1181633a47868f2f23c205bc33446d184a207cc1588e570da2474c1dc8e8d02da1b0c194826319920bc438881a701fe1b5a72bcea51b8e064472b4ea598c643ea746c287235246f464b474384a209343a1910f19d11d0e3a1824d23a61a8c7b7474387720944126874302e233f407781b7176a3a06864911a822302fc0f9811101d23a047468ea51b313a3607b8e8c9d4b0a1c78c4e8d9d02044407480bf03e60ac40418e8d1d4a05140b68dc71d6f0a1c01b90529d4b06dc0f98f3b1d4a371c3618d7302a2375a752c1f3036e3cec6e383b90d8635cc7528d109d1b3a0408880bf1fb20514746814502ce39941438d631d6e35ca732c1f305621f6c13185a50e2244ec7324fd9810606dc7408111017e07cc79d8d631fb20bc480490cf0d6a47bc6e38149060e35ca7ecc0bf03e6044404181b71e763a048718dc69e7703a41588093050e46fa746c1f30562371c72b828723de466c1314e81822203a405f8e8d1d023cec7088fb1050641da7a1c0e903e60ac405682831fb13cee0ab8f429d033a3408880bf0106403479790551e1a015407482b10d863a040d380ff21ba0a0c07886c31d0202c407f81a7090e3cec01e831ca1bb07cc7a250b580aa41dc05781250546428e297867ea01b3a3408890551e1a015405f81f3056238448f786ad228e428c1314e8d822202fc0418e8d224605140db80e918ba1d048068f6e845307ec1144eb9879e10aa746c1b701d2437474690c9216a44848a882831d720ea40778c5d2235448686e90b51d1a015407781f30562395c89291eea16b3a3402a80ef03e60ac40b691270df6433c89686b504c6448414190b4a24f03bc0f982b12256169473291258d5a451c88cd11f04c5399607491ef010244847348433207e3992746d0551ede41540b681671c4a3adc74650dd836e1d0c88c90dca24303a48f78079007a397a88cc05518ba46aa86ec7431ede415607482b1050a41523f9c1b72241044605f81f30562024c0418111028a44943f98d99050e039413186b10e220ea48a0823705e245ca3f9c1450fe6039464b8dc703e60ac41dc91bd2352098c388914122311fce0a281f30562024c86e8c97050e1fca86ec14501e6437402790e8a24b0444892913119d144960888083226234cc891c0ef036e0514890c3b903c1446611b8ea585e20ca23f9c2630d621c441d49141046e0bc41948d328223020c08880e50fe6366464b80e518c6371a3f9c111016e02fc7528ce90fe6443e3518f0c8fe707cc158828504c61c4479791131f6605bc0b48e110fe63a02752c0df017e020c752911900aa443c88fc2830159443e04180bf1d4a446405b80df03e60ac413187112226443c699511ba08a079a887cbb5036e0ee46e68cb101fa443c864904503d144665da81b703e60ac467e828504c61c448a0823705e244646588dcd1a6544661588cfd050a098c3889113016e03f469990e3221f059c89c8cc8a1c70ee41944ea5810606dc06f804b1d4a419c0b580af095e078a752d199017e07cc15882630e22444c05b8fb302ca05c472b8ea50fe703f489c4111817e07cc1588093010604443f98d9919d20a1c13186b10e220ea48a0823705e247848719172a2130704882c10102851fce0f982b10fe6325c14382630e22444c8a0823705e243ec3928cc921f3069c877c0ff22711fce36890dd237a43bc0b28dc7050e07cc15887f2a1df46f407981b703e6024c0f083a923ca1ac286ec1f323523c623f9c2630e22444c3f94111817e020c08890dd19d23ecc871c16f1e5d43760f98093036e03bc8a882830d620ea40f0816b02da34ca088c0bf03e6044467491991e31436e11081fd0bd51d060f982b1050a3f62088c0bf02221d0286cc3cf087e102a864c05501de0a8c056474181de3ec414182850e8233f2814d06322713ec60f98f1985623f62088d19902213a5682c85969a23402486b9004822302fc0f982b104c61c4488991c30096395c07e8fb102223a923f9ce571d4a03f4088c1a7227102fe05f8f191d2a469c0888d1104a61fca7a7c5a108151fce3f98f4e9f5f0ea41954fab887e417a3f9c055186203c405680af05461bf6244867e8cd31fcc37e859d0c5e0c24334832e82233e6408891a69f4f0cd41d4839c822303b40888fb29d2b02fc78c8083205234448d38e951f313ae6158809305aa1ac43918005227601e274ac0eb0562062c71b80530d863a540a68faf1f560a0c1428f4f1d7201e401e8fa70b42088a7d5c14d20aa)))) (q (q (ReplayFast.packedGroup 6 0x6446e451fd858a07fc12249ad80ae02c24cec9ad134e0f8c4ce51fb827613448fcc4e509ce129c81e50bd8cda17c42fc90bca3ef17c412f87e70e660ce28fac205040e18ba8f9c1f7048947c624883cd0842468c22b469580ca07bc34a51ed892a0f342d38420a3d7169c20f51e7812a124c3d151e582a204c28f1c1bd069e06228f0c5d104f5477e3228686a3bb06e406e51db83f209e23fac7f50fa94766817866285fb01ac17e51d78aea165a8e9d1b501ba02641ac4e6f9c8e175c73751cf9aca05446a651cd8292055c75042fd80de138a17ac2f50c2a0bf28e2c2b3056e38ea8e1c059024146fe2eb8452a37b1e843f651bb8bae18128dac09b058e037207fc0fb01fe353a870c06321c146c614381f304c146be02e91ab8b42089a8d4c05d0065469e0f8828b04c146962c1865b0c5d467e15881f1050a098a8cec0db0192091400e8086a2ef128c8bb511183424444098519b837a0d3c163839ca3330d3c38650db8a32436c2ae51958bb60d9412e8352a3270df41728352a31f0dcc33290272131462e0ef83c4a31315cc2c951878f621e928c2c7a10ffd460e295867ea2fb14ac26841258206062208fc1250036047a8bbc3d50855103e3d487c0880b101400f840ea2e7015c24083d1080d45a63c387eca2c3149c2694fdf8bda3f7a8adc7830f4e164430d84c8a2ab147c1f48474a2a70da419e51518af6453e23085e2a28b0ff426b513f827644f632e84e8a26f197418c51358de61f0c2ee513387fa168a898c4611cc9449e32e813b06314496138906ea24714c428751218af6178a88dc52908c2143288cc6e90fd9443e32e813b09c943ee8428660a1df18fc33050dd8fae198286dc79d0f3e1e0c3ec84cb0c261982865c3dd0b2143262bf857d006543160e38564a16b0d7c33f5055a2ce0eba829c3450cfd407e3e186f2a01b0d941d74fef84e217927f4c27106a53f8e0fc827a9fbf02540498f889fb31f643e04fd3a2c219827e4c51d0122023c7dfc1d3032d3ee63ec86609f6312847c7c4bb01b93e262ba85dc9ecb0b1c1a791549e8b01943b29129219e1d8400582389e87025c07780dc9e77006c1104f2f8a52144a792c057015d3c8602c82268da303dc3684f19883646b403e4ef7837203dc8d94ef180c6407c832813286ef0ad41d583769ddb16042f14ee3856a0eac838874506ed3b36072846b0086029275bd1ad00f536666748fe5086a3f72674c43108663f8264bcc9719d203846cc4c9781ce038c64b4eb5809602ba752c54b0a193a7e0dd810703113a6e32a868e9d1b058c0a14e81835a0bcc0954e7581d2094415c81f31d6d3996292853d0a1939160be81429bfb040c6ebc1b3031137461428fee9b9b00ec03e4dc78b1246226dfc58b0c5d368e1eb862e9ae71e4c29c4d27893e10aa68fc44d011534460f7919121a208da66ec06b03820372664c56b03d1318e32a85450d21302e0e181428fb7427c1d64743809a1d0a3a0c0db09791b462b581e68d630e0406e46698b0217aa041c3c9083101fe03f80831fa50c7602e8406810701fc0418fbe82233bec20540bf8af617aa041c07f1dee020c0c686d0810701fc77b807f1b8e1b4405f807f1d1a34cc8eb80f104a2302a03fc08300fe04447c78ef11b7e46c47788dbf18c6349c07080370322393c3618e9f034e19a418e81511fd119a60b68c4b049e19a47b2411180fe020c05f82b3022203ac3588eed1b0a07cc14382630e2244ec0c98dfd0d8639d43a08cdd04a200dc0a680788e8336140c98dfd009a05bc07a90e88d631ac48f3818d04a203ac0c58d630d8635cc07f814d20aa368c3ed803d1ba2168411182830e811f6e0a68f2f00f11ac68f386b1031a1f6c6b986c31ac605546eb47db831a053c6eb46b18fb61ac2485c0f520911f6e12687da91f314bc26947db831a325c3518da28d631ac40e3818d1ae61b0c8f046b19a220bc404880eb038e063464b91e103e601340b787db1b460ca448583a90d620a0c86d47db84160a1415388f8822302fc03f808302223bb46c28ecd03e60a1c0728c6319ba094478c4111817e01fc04186d11b6e3c846318d1f0222476474d86c31f923912088cc631a3e09441dc80e502223a6c18381670651044601b80790d5a43fc87c40bf9dc602fc7c4407f81063a340888f8f1de23ee4693806503e601fc79287db049e3d947328dcd1991399602a803d1fbe121c2d084470812395e01882269b9b03fc6e680e7033e462c048819f01fe373472b8f651fd210d42198fdf1fc6015486547db9b9a039c0cf80910fb6332418ec0ff06391f6e07882b903e6019401a803d1fbe121c058828304c61f6c388912d0b4a44ec8bc903f010210547f14dcd82a6053472786c31d3d332674f86c3199133f60fd822680ff3bc462581b701de0ee467e8dcd1d3e393c0a4803900fe093c7408f649caf11042238fe31fbe0f2489c8315a0c6005203fc1a701fe395c18a807e9caf399402b8e569ccb03bc05784871caf3fa421a8fde9877127c25e41119d1a020c0888f8918763bb468f80e91cae391402986c31d36069c07f8dcd1e4203c436b8ea51cca3d6a752c14d062a46426e6c1b71b99395e7768e5703163c8272bceed01fa33f474d81a702923ad267ec3b901de06dc8ce41119d1a395c0788111049a094467e80550dae01545da8e65815a) (q (ReplayFast.packedGroup 6 0x175c0f982d104721c0e71f870285a30b44720c2630e2e38fe3a3860285a30b44408c8110c05382e20180590b4537d682a86669bb71bcc3e185d89b8b0d748c94db1924e044c5374d9d804a005c25b84b308113416089886e91ef1f5c3d3859091db0d7433f48e98ca61a32471c65d0c5d232e2f988ca91bb013404448d987ca234e2ba8590919f197427248cb87c61642463c1b7236923061f2915a898b186c26285969167118424648b18af609ac2f2489b8bee028c422c6f30efe11da421c65d09c120ae2fa8211059e0a6a411c36d075d201e02b80b48cd3027404d86688fdf3fdc69b84311ff917566848f9508623e5a206cf871f32175c7cf42318c6213dc28e8fd280531754206884511360efc06680c1012e006401482431056210c118823311661fbc2dd88b1044a084467a8d9f01c23a2404c8ed7013a3dbc403889b019a032c04682f31ed20e9c0d3868110463dca421c845012e026c7c38da9050e3e2a206c40d1086225a45fc6530d1d228616f83731de9227e1088598908717546fb47f3a37a157a206c09d113e103473288a0881b2074421889f0baa103431888c10fe6232c4638523096622fa463c2df1dea0dcc6ce88d88fe7097c2f882df012e009c00c809b0a421fcc4638db1031a064478e8e3f03be0472463c2df0a4218c477a8373243223a2460c89f10f6210c206809d0136026446388d3017e230446788bf0bea148c6ce851124262362463c843081a027404c85211b8612cc46385f71b3a144447b92211bb5230604e809b017e025c01580191a091036421889f0a4a14a42ea88c10146232c04e80970056006404d8db104be238c05f88dd081a0fa46e248a78f0e132244fc8a711da207444f4ddb8a621fda476c5d51086229c6e186310a3a0b7c40e809d0132234c77a836523aa144a453c51d108618c4338809d013613b44538ddb0c8619843eb87c70be217d42f388ec9bb713b428e8631241e35fe3e388ab8fae199a453c4ed0a3a027404d80bf0c6219c46bf920f114e1f1c3eb86610c7a185431f8ef5115636ce1b2868e9aff027404d80bf0c6219c433287d71e521f1a439ce091bea06346ad45d58baa21ca682c48d095e102a66ac643114b18c48b14873906a210a42fc0970032026c0148227055520d61b08d928bab175442f48318cb24722413c52b09a5208e24a86c890231e5c83847439c0206346a945d59022225c1df92111c8217543a188231bb6363a411c0190772413466a85270a4a485441888351b6613b4705474380520a0c00c82210e86033401482430182006404d8f491ea609444118cf08e870334014824301361d0c4138d0504a63e12413c09b1f551d0e0608019209a1d0c6c748238b92021a2eace4124220efc4088897019a00a41218283003208942ea88231149175614180290032089406682430baa209c411c823013602647698d7f077221ca2eac5f5013602742f380cd0052090c060801904223d6c7a48f5f11c617542c987af0e3a0a5c128904919e139c63188373074139069088811112e097c6e188e38a2e19c431888a70c86149c292852911c6231c2fb8fd299ab03340148243013602647388edd1dce3ba466a82f31c813eae127824d1a2d390612888269b67025c04d8e41032236ca7abc3bb0cfd37c631c867e9bb7207490a4823904608444414d9d813a026429f85109b1f026c6f88d8f031a06447024d8f9be2025c04d8d570316363a6bfc097013636740c68f0690e73d5c74282f31e912046014802705de0c9c1df8811004e006408d80cf0056216631b864f09aa3eac273481d813a0264293851290230c9c40e881110b12076407811310e5204640e8027064e006408d80cd0052090c1df80cb018202744088e6503c5204641883271022030400c90e9012e02646bf8ddb029e05346594ddb9c0632841288e06903b207442f4d7f9bb635340c68ddc903b0c9c90880270032046c06580c10a4a078c40e9219019a032c1d38d7f11d1207606680cb244e48641d3881d1aff0dcc6bf522789de48960e68e1297f300dc03c47f38ce2026c04c833f17f21fca911c7c30e713b0e1938df6913b1bcc3d58590877f032c0139211077e0d940a1889d0cfa47540b383c09be3025c04d80991af63b0c0c98df0913b217c1df83651d36227245dc7c30bb5227645d88ab06d2227245dc36706e622ea910c8a706e623da90fc5790c5d407e80f85daa43b0be490b86629b27025c04d82a8877f032c06692111b260efc1d39219813a02642a68514a3ef19c43e34f29908617c44484dc3813a026c2f343bf804e032c0a18dc30cfa058c39283be9b87009c6bf836b012e02646e14ef58ce247da6c9c0cb019a0e7401381430182027404b8e6503ce35fc0b18f2901323bd26bfc0970132364c6bf52058c864862705c09701360cdc6dc81911c8d364e9028e0b0322364a763c7350e551a9635287fa9aff35fc763521ba42e0be290cc2f90cc2485e35487e0a42b009c00c8122a41f027404d85f10bea483c45352138a620dcc3fb5211813a0264289520f817e2292471c8d309da238a906c3610789482e8b484c8a41318c433087d70f4e1f1c30b8592a40f367c0c68ed69bef193c3354d7f9bee064c6bf5205831606346ae52038322366a900c5f322c5370e77a8dc303223952794cdc3031a3ca28ffce591df2) (ReplayFast.packedGroup 6 0x48cc6444ccd9c7610b42b5806f00da01ac034805f004a005c011808f199a343c65e8ce1085e053c0d080e31a1a341c68a84091be60adc24c85c719de444414782f11f5e441a666c42d0ad601bc0348025002e008c72584090b1a333467380e31be633ec69281ef0082093414782b3042e0b5c37a8720999b10b400b8025081215ac0118df30b763334443808f00d2017c20a85a719da34ac68181a101c60acc126828f2171392e01080171c8745f40914e3b8ad601bc036806b00d2017c6a28ccb1a2633ac0d08e371932023c0718e3b1a860f24694923d1a960acc24c86a09c7701a4216806d1a26009400b8023081237cc2dd8cff1a5248f49184e378186005c0574e358186005c0564e33a28208e26fdc24d209932d625988b8995f009400b863b0c72102a64bc025002e12142678406906710c40368fa9106633a2478c52f09a122e641e8876909b01bc4268e670a7a22e246fcdfb1c1e06346b048b9907a2134034806f195e01b471a88331c99213645c8433086210b446f8c97109920ce128883291bf22e4219853d1cd922e6917883d00d232d445c88df00d601a42b5817491bf01a40368ca500de01ac65b85a711be196427348b9917214f440984fd11c922e60348cb2907b01a441e88f1117232ca6f3c7632252418c3b08009227122e62ab88b891e3155c91784f709d623548b088b9a45e379c45c883d00d233fc0368d13245e005c0118227247a16ec4784e2d8aea17b42c948b9907a48bc45c8de700d2158c3cf87d90dba05747168d3502da33aa716d023102d385631484e6917320f491788b91c2a13dc27588d49c2b01b40348d131a52093486d48b9885a035406184bd245e14bc70a84d107ba22e427b866708761dbc3ef48b983a622e270ac42d01aa030c25e852f0c760344476812509a210b406a80c3097a384623c8f2e9bd7105411c483d907a10cc9108dea843307bc159803b01ce053403c86ad0d5e43ac37a82190472381e2b985909c0b0afc8d04df38b423c826f5d22f112520f6917883d1bcf13dc449483da45e01bc0368fad1fca094441e4de18cb248d2478d22111e120f6910883c992f009400b863b0c72102c5f5484d81aa030c25e846900da005c011884d1c66398c7258499192e378472f847b08fa19fc4768d5f06be023c8258de7051e08847104de180da38cc2d382c10932035406184bd08d2034c01183cd0eee17442eb8e4304f60d7c9144c9780da38cc73185a70582126423480d30046325c72f83cd0eee17442eb82811c85325e0368e331c9609440748e63058211a4069802308f611f433f8d5f011e37ac13c8e43050e44ac35f87e2909b11a423c8487090a19fc6f0884d1cd237840698023012a12446f58279192e489c0a28e511aca39bc73a8e469bd70344061802105060d840c481e71bce381c6ac818d1be5379e035805f01d2094415990b905ae1c8435d87e31aa206846a6484d81a2030c036806b00be00847178ddf1c6e355407491c5092200dc426828306c241f40c481e7034e0684760484d80da38ec71b80d3004609e42f38e2d050e175c4264de181a2030c036806b00be0d7c1ae81e7192e380c7178ddf1c6e355407381a1238a124401b907d031a0a1c6f7834b1c59325e035805f192e37ac7298e151cd635a40748251056605340d08095092200dc87b4c9780d601a402f84991bc2325c7088de71c9e358c0a681a104a2023c01b8f1c9bc3169c160849901a601ac02f8023012a0f343bb85d10bae09ec6f08d571c7a381401b80e104a205340d08f1d80f244ec78e52218cce48843ef4f4f804a005c7a751c99ec2472286dc83d21b620ba7e8c06f00da3f447cb511fa23e0b5a869c5a121a53b2e92e8ecb0322365a92ec19324b7062c6c14de9829a37a292cc06f00d639fc0a48e0ea28b14bc8a252578a3a157a92ac2f3057e4442929c6590b9d49460b684d28d431a84210524f86d242aa926c021002e046a667c3cd08a1321e06980d1190d327e1da832a990f0ed41d24c85990a3284640818d193d32166428c870322333a642c19303163212925c013000a3c6244fc5f5113d4926356875d0831491e9238f5104a63e42923c24f248b09447b3524380de01b40348d0f24833d341298f8ca47f09341278d28a47b01bc0348d4b0b4e351291dd18d05ad48e612881571c3532fe65f814b194d48de036806b00d2344c74b814d1e3548d6037806b09cd3336037806b00d2331c65d8ccd197e48ce2d39231849a20da917c06f00d6193c273522ba45601ac034922d9a6a053c660522b80d2339269ecd3d047948a606a80c3212a12f2913c0d10186078a910c7a10a3a157290cc36d0f9a48561d692138ea22002907c35d07813416682880c9d4701bc03580691d4634c40a68f2ca39301b40348d091f16094c7a54f6184a2093c7b051978456464e00984209fa301bc0348d3104a23f42869c0170046089a1bbc1a306ed42868698130a09b0acc11546978d2e08e27fec1a7035242827fbc28104f63eae1728f8586be0d527afc3c9085e10627adc1ef1ea70b0411c4f498b6e47ca794c6570d1d3c7615b80e50ec13bd685982428eef114c30187970eed3ba60d882c3232d3b9e03181af20e13b7607780ac9daf0f643174ed3818603041e8805b00653a960d681329d1314a422c8ea49c7f03b404342d1812a))) (q (ReplayFast.packedGroup 6 0x3ec8f786ad21fe3a04805904b208a15ac65a901918e23c0a63bc06f00da01ac0ab84351d5e3e9407d91ef0d5a43fc825806f00d63abc0368fa51d02400c822856b196a404c77e8c71835644e2617c0d101863cd2151c06f05463c8c10b806f00d60a8c73f80fb00da3c5c087837b24b2034401091ef05661ab48a390ff1d023ccc6178d971d96478c0c48f1f066a46c2617c21706f60a8c037810f24b201b478b91ef0d6a1c9c159825101d2030c00b911e97e701bc01082b3057e0ae47eb91e31f6d0e761b48ccc85470344037806b00420a8c0d0819f034639cc7548c9f05460684657806b00de2fcc216922885470dec10b842d01aa030c64984bd05460e74617909500de064c5ea4c2f81aa030c21684bd02a601bc035805f08fa122433f8bf318e202546248c77092a15121cec0d5018610b425e806f042e01b461781930dfa36aa151c37b042e01bc03682a319b601bc1ce8251032636f21cec15301ce00e406980d100de01ac02f80790d5a1ad487f8727032635c46de87f120ea0acc16d82f11b960ea41ce834524b5336e0c98daa85470354061842d192612f41bd8217090e11f41514cc79a0601bc9218c95849e3d8a649c0c3002e3254649837b042e054c377913b032601bc0368dab23de36f264ac55706f6085c0a980e701a201bc01081d7032632547658189195e0d146e583ab1b7932be10b8c95032601bc5ea904305f93256061801719250a8e0618017015a062c0a980e700720344037806d00d6017c01082a105460d7c0c48f011db23bac77e8ee11ce60f2c8c880fb11aa1aba1bdc06900de085c1bd8d3091ab024c0f9869886f701bc0348d4500d201bc0358cc7085a03440618025002e052c46a84c309d6131c2788d41080e32541bd852d03ce078c19388e4992b01a4037806b198e052c0878175102614f4271437b80d201bc5d9867f00d201bc0358cc701f601b468780d1004232bc89c86d30db244b43a290cf192a336c0c48cb5066a0d2c69d8d1d057e0bcc1bd81f304ce08f42fc8d46992b01a40378025002e101c0c8848719292356087806f00d64584271853d245e232646484f711a932d60688021193d32be034806f00d6331c0688021035a069c69d8cdb193f0d140c44819804a005c2958818993714bc26b4c9785e204c2649c4b3015d321e17987e491731964274484d851e0292112c5a1044920f60f782369073097c8104837905a34c421a8ff2905b10cc2178d2e903f074c2b24217842e201629882fc8a8b03a412882b30f464384356800300f10866639843518cd085e216884d1172151410c84310866085c64985672029085e42688b90a8a086441684330862034c068806d00d620dc10b8f3d1fea3ac47d48ce901ce05340d087e504a20acc8d082f1200e0ed41ce83450686405c77f8fc50932169c04886f983e608aa10bc84d1172151410c8433105a20dc036806b0046085c7418ea11d2e37cc12882b31d1e1be471a8d75051e207a37cc06b086601b474b81ef01ce034402f8021002e0d7c092811b1cee0514048819f23221ab48758deb0f45085e42688b90a8a08642198837107a10b4068806d004a005c01186f91f223c9c6f980e7029a06847b3803b049e07bc8c886ad0d5e1acc8a386f50de2075c1d4880505060d7c10b81250b1a3bcc204818d090e3702402c06d1f2238d41b18dc1066a0634779834b1f760ae48d346f9909a22e42a28219086620dc41e806d004603a44028f1b246e37cc0d08f510076094c03c86b30de2075c1d483ab1f461be41af83451c6a3b940c68dae8df3034c068806d024a0e7477282f10df120de2b58c9b200120162a2821904a20acc65a8433085a009400b84090b76168441b8805082a169c7a390791f0520b62168431086619fc414ccaf18d51da615c912a84331514035806f10523acc45c884d192e15ac7a0814d01ce01b47d6883d0432404401e876900f209446cc476980d601bc759856b1e8206840a680e700da3eb406980d10d661bc40eb83a91fca1f941d582f1201614fc1d2421980d601bc4148eb3117221342a28c970ad63d040a680e700da3eb401183dd1be610dc7bf87690076093c0f791910f4e1abc37a8fe504320a4410a4829917221342a28c970ad601ac034882902f63a8c7e888089053151421a88b9109a325c2b58567085a009400b84b3193e20a44168d9d080e16ec2e38333065619748fd482d8ad6159c037806d00d63ce47578fa518ce1f94179867f05e2400c29f8c86905301bc036806b10523ce47578fa518ce1f94179867f076a400a414c4b301a601bc0118caf1be6367471b88ed20da340c2cd82791052207c41685e5014620e412f8db4993f01bc036806b004631246cc8f8d1d3a3c8c7f3867f1be636740a880e703420b047b185c7049e34448d082f1193e3f5a683cd0301d201bc0368f4d1b5600ec14787e322ea01e2681c251248533b612e9020992f10b403790191ff610d48098c97193615ba673c1ad234133363fa915c993705b49264c93804a005c26788198a5a101a2a2c8b905fa01bc036806b00d215ac6498d311a1205ec91585451bee206440b863f22ba1f548128de10d0a169c40a4c939172213417e8cb51c7610b40378069199a326c71b8c95085e324a64dc06f00da01a401280170046102471b8c95191637cc2dd8c8f1936) (q (ReplayFast.packedGroup 6 0x23662f688d8916714a44594d478c76238a699c49923d534be07590749a57125481c453b836214ea1d0c63107410c0610083009a3b17b48eb4d1986da1f3268ac0f1015d1b460dc86d08fc703843f14695858e1a52688c04b1c7d1b5e02986d6917b170c45e46978b4e1a5a683c66d0de534163ec86629a0707dc1214ce985ca0c5a673c21110410e261c48f2899b30d947944cc7842217d48c44cc5842217d412b91890e0b1e9c3824cc1805a006c1134cb58202006c017840b11f21022180c301048d327e0fb8246992b3f643304c838c3e132263bc0e90d2d31c686880788ac7071c2b14c2f81e202ca5f9c28523a11a5e925869691ef153428748e580b2048a46ac3e923ad0a8e15192031d9d23261f483e5133522a686b813090ab07bc15f8236906703b475a411d809a04040b0811c824b06fc092482f8b0a00ca387c1ff0e1d20b61838f651053153432a84e0903349041288c94902f161c22f85e29013007c08d480582020c0c74646bf84e20a92238c0510896021210cc5f30b21085e320857311ee198a06ac51b08e1034e2d38f5280470354061806d00d610b410b82190046034c219803908623a5c7588c9f1aea3a840708251100a12f42348ebd0b4e434c747884d0d7e3d6a402c06b00da008c10c821701a610cc74b80691d42094408788051d7615ac0ba8e8302a62022069c06b00d2043c665842f198a327c64180d305fa01ac034856b032632e240ac1ef1bf5204e0878826900746f42b247f188f619fa34ac3430dd907ae0d081ea8c0f08842d1441585e2466a112d0650841017e04780951b59008e011821700be052407d88050a7a0892151c1930316361a112c42d043210cc2188217021e40546738c9f0432085c01c843300da3ed46ec901b1fd6023c1e691ef0d5a1a548698f8080470864112805f042e0524011810f00d601a4917881702ea0a8c917842d086610c441480d5018612f433f806d185e12141dc83211f52401c17988a88547034406182a2844b10b410c805f086610c441482170292008c08780d501a2030c0358069097a0894409883302ea121433f82a38776079a11ac51d0ac9089610b805f02920864218843301f601b41128ce91f52405c8f782b30932169c35690ff0ee20dec7408ccd0c0d089610c805f0866199c3ef87a1085a035406184bd042e0524087848509a601b403580691e9e491c41788090a3243140ba40d3885a009400b82251925017e10b805f021e034c63b842d01aa030c25e822591f248bc46484eb09e22392069c14b021e01bc035806902ea138c29e8813245e13dc40b405f842e0864087806b00d2017c0698175044a10546f08814844b017c0348217021e01ac0698175100633ac0d0806d00d2344c07d8d29056607ae07590e081a701a40368d13004631dc06983b91a7e489c179832110a9034e0618c7703d5017e034821701a2030c0a2814719d6017c0698c7703d1034e08792270ada135c638405f80d2085c0a38ceb028a034406181e3085a085c0118069028e33ac5db88191eae01a410b8145028e33ac06880c303c1008e10b80690046017c0a4814b1a69017e10c806b00d233042198ea6804701a41128219004620b469a4023842e01a40358225198203ec0368d09175a086464f8c91007e08d42348479090a34cc24883cd00461b4c74082a31a5a069c66c8cb50cfd008e03680691a12034c02f80230ee61aec46a84531a32174413d8283014a039469042a3844a01a410b806b0d32330211ac217021e10b406a80c3004a005c6574225844a03a4070821908623f3c64f8dba844b085c1128219086201b411a8f9523de3f3a11ac2170072089403c90d323910896151823500d2085c087806b044908d635690ff0d5e085c01c82190866043c216806d00d601a402f817310063cc47538f9b19ce1fc40d080fb1ffe12441e682348fdf068434cc0fb227108d611a869886f706bc89c4235846a1e8a151c219086201b47ca86b50e4e1ab43b890eb01a601bc03480230fde3f3c24c85a7056e094416b912b0c060a0c8f08fbc8433085c0358219054601a4087822582f231dc913421986f6085c087842d01aa030c0358025002e086411291cd195e01bc64f8dbd01c201b47c6846917e61abc8c890d31ec52fce070806f00d63a740368f8d0072008435d80a521a606446638f631dde0a2c5f98fb71a22478c1798fd6844b0864151821706f6327c1124ce7804a005c66dc479192745842034225844a10b408780d50186009400b8c93195f12f441384069927324c8698cc6992711e423480fb029203a401c806f01a201e435686af21fe1aec8698d0705663a046498dcb195e0ee43684c9380de008c0528191109a0a0c1438c931db246647ac4caf80de017c6ea8dd3035e479a112c0e9007201bc216806d00d6005c0118e931d6609440ab80790d5e1ad435d8727193e35c46578469014a0a0c14782251d1532be035806f00da3a4c1598025002e10242d082d7051e3a2a64fc0c3002e121c0574c9380de01ac7458f7501f63a0210cc2a306f6086410b4c778ad60bf2638c1df1a090866037821918e20ee41dd806f01a2030c036806b208a078c0a28d9901d2324c21a8eaf1f4a31dc8014c9381d201bc036806b1d663eb48058c7784a20acc6734c7180de01b40358d99043231dc7598fad0292) (ReplayFast.packedGroup 6 0x27dc32d88e9202712cc46c8a532003108c27048e98c6a14842f6869f0f5223a42e18f1791b229724fbc5ed13ee374e25989f9950217e453d49f78c6a148434f87d909da3c5c474c5210c6a3ffa3bec5210c6a113c54489c70be21bcc3e185d915062dc432f84b30a4218d45448a87138e29e431f85f11dd511d65b18dd3202e11d477988e91386297c5398a6f14e2286c2f885230cde1df43258a748efb1924319916288eb374c5b188e9089e27dc2908a67139627e45428a8b07d2028c2b9847520021df24fbc8e9207227dc29090852026192c54350858c9629a281cc9f70cde148431a87c70fae40648098c951505406664a8a649ba7374c7fbc5211fed374e6e98a731ba62d8c22790390b76171c53b866f202a29c47319018a073374c5b19038a0eb015405a5039889e40e453b8a6f14ea18cc826cddb0bf21704538504b8cde2292727c6311c9d40e631889f70cde297c53b8a6f0aea376c34f85f90f5229c446585c314a13a2e0ef856e9ba72d8c6e98635089e36ac53389cb0bee028c74587ed0f0211d41f0901b8b92296280cc6f30f8617624fbc5ed13ed374e5b18dd3202f3aec1ecc031003e0f622ecc5770bf2176280ac5f10bde27027fdc0a308e938de1f482189ba72d8c6e9866f1ff638dc809c3e90aea19bc31a90118d3e40063d482189c6f19bc6e98ffb089e18d45358e370d3e1ea42e188d9149d3ffe2768dd49ff718d422787ed14c6271c3c080a308e53fde2918a5e96e317045434a0b86ba0b941be835493f3282c2fa85f313f1282e50585f716e127de2f885ef13ed1c6e38d82989d1718d44e58a8514ce17dc1f4860781461fb43c0847487b30f641e886069907168c2e4840696c7320c28e8e8b16c63b662598a6c9d1714846414b6399060d7c5b18e8b1c7f148428e852316bd2d8e6418b630a420d7c28e852316be0a9415484bb16cf01540574b639906113c12e835f0a2e39dc2908b6316ce148c5b24b638a462d8a5b3c51d0a462d7c5b38e3f0c722d8476c8f029fe7074c7e04feb8bda393a7f3c36d1f813a2e2928e8a9ba717bc2f68a6299070d7c6418dd3054a3f661548fd780aa34527e8c5f9148d3efe2e48a169dc31bac1af906f02fe3efc04f82a89d6317bc2f68b729c77456c71d4e3794c629942fc8dda9907374c7de8829190532563208662990738dc6e985c7190629cc2dd85c704ba113c7318a5f1d6229c2641ce371ba6325431c8e3f04da09a41af8a9114fa2a4c53384ed0c7e42d42dd850915163f5c5248ee11fa2288c2e481c721de262452c83c10fae1f5411983e106ca1e0c3948c8305ed3f5e54984ed03a63f4673990ee9f8b05fc2874e3f8a4a42d264ace370c7209746e9844f216a149464a85ef0c6a3ac42dd8a8d14f613b471f4c95889e29ac5348a6109da32542dd8a649f6f19b431f92009d7712742334e3784ba374c2278ebb0c9623a471b8fb70c6a3f1471a8a6715160fa47e7c5f3042d3f165318a8515063ac62f78eb09f7345a42664ebb9ba63ef475d8dd31f7a3ee429290b50c4613827dcc44f1ba609747db8e370c6a3ee453e8a851526299c2768fc49f7318d46ec8fb909da29e2777ceef15253f162f98dd49f733ee46ec8dd515113ef61ea84a308cd3ee62f78e3514c53ede5438e3515213cfe8558f3f10013ebe2f687c69f1b19bc2ba85ed1f1341642c94dd39ba60d7c23e82a89bb719bc2ba85ed1bb53e0e048808f111247f42d38d789f0315e47bac6590c5d3d8e0e981cb12bd3d6685b85ce9c7f18c43378e3f0d3e18447dc4f358a5e3cd2401c66d100504d608b81349eaf43ec2af4f4f813a3d3c2684f538caa18ba7a7c3d10066040c2694f4d86c239da7a3c10302353d063188633150d37f66fe856e9e7b14bc23c84d09e730d9c7354f3587fa1342799c1d31e4f0db47354f238272138a78fc0f5010d3c76017801f02413c5e8568a8e9e0717b47c44f018c8e0db43434ef387263bca77fc65909c13bf632c85b89de7195c3484e679cce1fea778c4ed09e22d32777c36d14453bae2768fd29dcb19b47274ee186fa3fda76cc63f1a0a1f02767c1d303353af688c819a9d77193c2704eb5947a0db450b4eb18aee38fa757c03305da18ba325c64b0d193a2e745868c9d530d946664ea3827e043274ec05d044d3a4e2f68b269d1b007c1134e8b8c4619fa740c423105139fe27684cc9cef18dc33f4e75a10a199a739d0850ac9374e2948dd30a1d1fd63fa86608bbf15dc2fc85de9cdf074c2768e6a9cdb074c735d0550cc939a6200821f0b45399e3ec915c9cc718c431a8a749cbf06cc06e4e538bf216ec53d4e4f8f8e39363eb915c9c97018c8884e458882138a71fc66f2269325631f85f90aee32542ef4e3b8fae43ba49bc4eb09da2d52431c1cd126d008e01188629c6f29bc5398e358c6637626fdc1d30329374e6e98e9f08ba12c482b4df383fe0b141404deb81ae06226f0c1b303cd374e2948459013a0d7c33f8dd3096a37826e9c6231ba53786134818501b9376633785ed0aea44d26eac66d0c7e3f4a6e9c06b00de13a26e5c63f0c86289a6deca870bda2a426ddc5ed148936d6338866f146d36b627584ed14b536ae336866f1525367627684ef12591dde24a87769137148c44d4d998c8e463a6cbc1c31c89361e0d78ef091ab17b446a484d808221326b8c1ab0305))))) (q (q (q (ReplayFast.packedGroup 6 0x2caa586cb0d09e213b458752ad96ba2e2c2758b94a55713c42768b50a54f4a9c75652a986d20ce2953c1491a7d34867c58f611a412b8e02d812095532b8c1b98aa895430db41b48aa08283050489e52a58e5a1fea951c1050c5d4a8616f929f8466420a94ec36912f148c6331915d24614a6e50a837314511ac61bf86b0a5334a6427884f512214a664f784fd12253dbe1f290389817139c60584e0874b031c06283a49eab3d547b985d71edd4a5e25684bb23a549f61b683ac967b0fa459e429ba4fa0a6a94ad2130d0d4a4e663927d10552cf61f28b3ca5230f8c44f528f872a1a3a946c5770bb520be32c862f0b07160c4174eeb8aea17b477547f58c7e1fd2945c7190e95154e2a9868ca5131efc2278f02a3af0b948eb8ce8a50f18d43f95285859e0a5a750c1491d414a0e2ba85daa5030c94335527f8c8a1a2281cc66f207149f638e87aea4f7084447d48bb8de615d445d5279846616aa93bc3e5149d49d63d6876f087549ce079808a9f1b18cc7c648d58cde18d482c88d4a4e3014c090526f89f22d1a936c0d9097949ae167901ca4d313cc529526786ca4242932c74b22dd37563188dd48f1307543c48676a4c70b3c90c526189da1fca92fc7c70ff21a1292ec66d0cde2e7a92dc4a508cd496633787c6a49b0c84893524b8a621a42921c4eb07c21324237877f0f0948a68438660a02b405491489ca8e7f04ec39f4407803a00c420352418c2627da5b8c63916e12d3e5a78948a47b13b427884f512852b1e3218641158d2d3e27784f3169d48de5c184f716912b4656884eb157148ce3929040961b2c3459052318c822a3a917c2cf075936b66d68a5b14fe13ac53a4dada45e36b427b8a50a45f294c2788a6c961b13dc586495b958613c455a494992c62524275895a9cff146473f522ba43e0d4a56cc63f0c86190456c52298bee299a913c35506ae026c90f52218132026c1ab521f85d60bb401952158afe0822905c3830d21480e1e88466a40318e4175857f0c5d46562bb85f9232a477a8fdc65d19d147be90a8686a3d707ec11051e78cda18fc2f988a4832b07340ca4dfb8a3a37ea8f0c5f5042d476632d85850c5d057603b815ca3af1c3c1a951d186b20d54163827aa39b18c46bf51c98c7614bc47651c58c623f4a7f5c6310cde3faa8dec62d06a540be8178660a363149c268916107a2464602d84089e9f149c26843b18c7e19045bb40258762149c2879191093a119c0188025003e3d3a8d3c51d14fd464679e83b0a31f0b941c78352a2d3148c28e8b6aa26b147489a51638a3a148c58c51358a462da25b6c51d0a462db2895c1d31045447e28e852314c144462918a62a20f149c02e805909ad440e1b69032a1a717c43e350d1a10e43ba866c2e506b542f62f691d911a5414e2ec90cd1fa141362fa87c6914f229c3d65039a0b2234a809c7a90e993ffe02e840a9fa317e432286849e2f0fa48ad4eeb842240c268ec113125d11d62e18a5c87630ec423a85291a39376e3d887d49ba715cc32090309a3b1a4c346862320a6143a5b1c5ed0be2271a474c64114410ec623a84b311d2171c47483b116c617244e18dab14e629dc5368a7514a217c431f823091d311d425983b1089e29dc4748a7314de29b4319851d209923a62278b63076229dc4e18a7314de29b453a8e630bea14746ed85f914e2375427b900114a10ec623a84b307611e263a8916e87632d8c3c483b111d234746e98dd98b8e2a4236ec74d0dba05726e9cdab0a4218d422785f10de61f0c2ec85c70b762a3268ec5c7139923a62e38a948f132d8c23a852907621724290863911da18d46d58dd91ba63bac3c48a7d14a617c4474478996c6172477584ed03a63c9c3c48d1d14451e262f887889dd7271427681d31e4e34744dc4dd39b5618d44e78a81152617c4276869f0fb2374a6ecc5210c6a29344de8a49148617c47ff47898c7e18d43c44dd3a15a16ec5474d1d8b7645dc4214b718cba487a4fbc63524151e2628c8eea876311d45b183b08dc31e24370815c8763148431a85291b560ec44e58a850bea1a7c3d489f7152218dc73b85cd14b20f94327850f069218bc2b8859093ef2a4c29089f7096229624fcceef149127de31a88e88efb443c49543b19b56113c3be83b116e217b429086350a52113c68e8ddb0d3e1ea44fb85c31ba60d7473b89f89ba7170452549f793ee18dc2e688ed1fa23c5a68ec5210bda18d4294844f1bb61a7c3ec87a91a3a170c46c8a3d142e23b4311866509da404a68ecd1d09da374a68ed0ad0cca28825b8c44f0762148431a85291512271c52285f106ba39dc54386f30f86176454186350b862954474c4f11ba90ec65b885ed0a4218d46ec8ddb0d3e1f6447484b30c6a14842f686770ea21a7c3d483b10b86170431a85210bda1a7c3d489f991b2296a1d8d08513f2074c4fb85cd1e2e17e45108a5706da0f941d882851a3927de54a85f9151923a64fb85c311d212cc529903914392dc629086351512271c50f836d0be242f434f8a830fb2170c52a8b71207313c433250018cb240023becdab089e1df481c85ed0a4218d46ed869f0f52434c86850db83a6072c49250d38b8618d47c688d921a608444be50d3939a17344df50d1a10a43442fc8a8d0b9a236452b50d1951e331c4c65085a206273a81cc5ed0a4218d46ed869f0f52) (ReplayFast.packedGroup 6 0x11c97f50bb8c8e19b41b990baa4f3192493c52f3a5e640829b5c2111c594da61648ef4a6cf0e0c1de53659e5e456e092850ca1bb456c86e4edb803a3b6a9b1c05301694d569aa84d28aab19542aa8690a42f0dcc321886f242e457271dc3e10a3e17cc71d4db9837e36e29b0c5290a1921be119886ea6bf48b4129933e826b0b940c38134a6bb197409d84e6a6b718ec293867ea6b319f415440b1809602c2755c4d31d561342817c8d909e240ba9abc8270a564d5602d84d0a6a70dcc16f8338a69f18d44914ec58b0217926bed34f1d8a35f2839c28f01ca41ca9a8c1030a1d4d3e0c98d7c9af3064c0c58d788d2f126434b534d8c9208cc97c4ec9a426208a6cac0f70add2fde31a85210f8d2f0e6ca8bf703262f0a6cac19103162f1a6c0cd810322062c6ca4d819b02064c7644d919b2235526ffcd651bfe06347094def9bf206347064d919bde06347014d7d9b22062c6be534b885e0f240f9849904c9369e16c82db050a09346d34ec583223b129a4c211150d4cee50f8211137147ae02791eaa45b00ec99d4ea7a45a05640a68ea69d1f4d240ac8e8ea69333fc0a78cbaa68f09449785345805a046a9a1c02b08113aae080805b1d554d061e98408a67f463416a533d8b6218ba99dc25300f14cde99b86b2a673142c73253378f1613fa99ac03700f5480e24e9202a667113c286532d80364cb2998c2df06754cbe0df81889af7024c0488d7aa65b00bc2044b2d83fe0b141214965801a004c115493d92ca2cb40e6893c92cb074c0e58964a657018c03282faa6530bec98e806306294c9e2308f2ea64b149429f850ea647149c47b5321827605ea91dc0e9247601f298fc52102261332904c633241218443078f888d0b19042fc8684a63b0bdc17d81ad22711b8637084cca63719542a6868c922b18ac2724913a63624542768912940f280450384ef122d4c6e27d84f513fd4c6624e85e2a62f07641c383c2a62b1edc3fe531388ca1432988c6310a463b9297ac5750f561f0c97a8592a61f0d841e04d7f8c62148c6bf48bb8c6622ea63bc06b244e041c0194b99856631da352c6470d4a1f325bccb990be62de2986cef7093e138288ac1b3013203dc88a46c580c21b12985d0b3048d4c262db903ca60f06bc34c5305892e3d7a981c09b058a037213ec491079a1062103c27d04f2081c2f15301836a059c0f143b7876e19fa099c1af02654bfe1e4842f098e0faa925c57b0bc9457e293850e9d1f05347474fcf86ca492a449c0e900f9221e2c08fee90ff146c3e34877893207bc13247958e8a1e52437c2df05ed04860bf87d2802f193c44980170cb2221c0908f4e901b13dc8af90ac82430f7401190b707f2219c7e7887e802f193c31e887700d601a4010801705fa14c4449886f09da4bfc40681211996071c97e52ff90de18f403580690042005c97e81c7024605d297ec51909da3d5a698cd090b4e34c28c3d1870b594bee293850ca5f30b7c1b382f6a5ef17b43d387bf23124bd6940820b25e709741524fe986be3fa2941cfef04e246f23f7c1470fdd4a062f6928291a717b446946bf86be1afa426c0e51099490e2929242960f19b458346518ca24a02845c2c3211549560329254a21b018c8864ffd833e3ff2771c1a31dc5422604890889bcf018c6f35239849e48e2132c5a704ca034a978c6ff0d6601e40028238a5df013c852504d8c664132976c55d230a42627dcc6351f71415682a86628a8f151c34652eb871a0e2c06e525783a6495a778c53d1de22d1427b8b7ea5d3014404452e7812e027424652e5827e139c971d2b709c90436184862e81db18ac08640b181da02c2970cf5d0a254b7e32e84e69597127425e495b92b62b2a95ad2b516694b767c9824f1a5937a62bf8de8a5b7059c27152d989f62d7a961c25f052d490e29e850e960f19c43378b069f7719c451d4f778c2a42627b3c09901360d62237c519248611bc30c8f769ebb02749614db9838a0d526d2cda51f7637041458f669b4b3694142828f1b7136966d282871eb927461b6836913a14b5e1b4833aa48f491c21d52d58a321592969c3170e7e0cca968c367144d4b3e93788e2a59b0f6423352cb84be0ce2198c3311fe149b6062926ca5930b3c12d52c794160cba962c1bb020e050a3a0c0c70e813cee0168f3aa5870f4401952b1a5622bc42788afea56313b49584e838a6233326f4c01d0062320a665cccb1c2637a46594ccba582332c0a98e82a583051c0a48cea9df3396477c818b1e614afe15283c1257b0b1c14052aba55627324adc95b09ee2ae295dc13b15a244dc95cc2c904894ade253842aa56b2c241b38adc9e6f0da41d74ead9f463f6c69f8f370fca3ab2959c46522414a9e92d851295732acc55a84ed1571486e31f921b21dd39769538e5c955f196c937862e95432a845574f6186d22a5a690cd2119ea3d847a552b189ee2bba957c0c7018a0e8a956c30309cd4aae51c825f152127be4f884ed13dd3f4e3188ad91fa549be173926ea15f03642154d21a15e3482937c2e9006548de25084bc969f2d3c4a084fb16812d3e27a84ed12850b4616082d08a8b01942a24ae98a361592557cae906e62aba4a4cb4f129249bc5c050af84a609346844b238cba0ba43174b13a55a4aac91b4ad18cba42ba565cad115952c3e2768a9a961b2c345898b2309d6)) (q (ReplayFast.packedGroup 6 0x2cc61288d58960b2b5c0454ae7803e242a56bc1691ab52a7e2d383c90932108210ac1f1050a08524aac55301b925264a48b4f247a13f427b895493fb17d42f989fc93d713d427d8b7c90e735f443949dd95ae2cc41b38b0493b7276c556837315cd276e1b68369153d274e4e889d313ba0dcc4f549d193a2276c1b389e6961f3cc467281511cf92b9655092b495572a845558369153a0db45874aab955213b4555837315c935be2b985ac9ad705440ab81591bb90a2e6b5828b050a35ba6b5cd6b050e3a1a503c913140d4e46487811313854e1e3e5932fa65e317a9bcc01f08552f7e60e806b17bd4dc60358c5ea6df126c3d1533f80b6048a99cc05302454cde31b833317c94cbe0358be497c330cc0358be097db01ac5f65295976e01ac5d15137866644da915c1931819489e02b9370a3770af48dd5175a1c2379c00884188adb15b438050f181e2122491b48ff933223fa54ec36906da2a724ccc1cd0396266247fc90503a623fa854d21101b941be08581889ec3131c217894096070db47b04acd959a2c0c1b38b249fe717dc14c49ed8be627b27d8c051010d37fe00e803108150a8e1518dfe9ecf14bc1fe92e69d933b2468c4ecb87f213426c7c0cb0182079c6c74ebf85160a1c70d4477814611da6f6c51d1fe51d0e3a18dec9b17362c75f81911c01395e1728f669b1b026c04c82e520dd33ce0c88d8c91bf3b2c46f4c8d991a33cc6448285191d33ce143828b19e5345e2d2842099e3026c04c8cf086af026c04c835f06ad33c61ae8356991b3234678828f1a2d369e018802f05dd31c633785ef0a461f1a616c51d0a422bfa604c02f1e5e3006997850c96431474590426d86be3004136922a980300cc0c3922697ff15ec7f74bd38136027405f4bc986d24a5479b47ef8a3a1f1a3f1c3e911a516e68ba87e2827329d41f48a6880d704e403586230903110427341398c6e04e49bc43bf81f604ba035c06b26de05140b38165175a00e42dc806b26de059c09c83bf098e4dec2238c58877f4dbc035848103ba059c0b28bad0072051431c863b02760efc8dc87ef0446304c4c08bc7a72229ba3f7c2af075219ec14183bd18860b240748c2700f6094499f45b9975a18e431b863b085a10cc21a85cf18b63164638842921b24c2402e8d20890301ac0da90a9027304e403586230ad613920e8c4811e4904e6035936f02ce077c31b81c70c761c5409c84c7148229d45e3937d14ed04e662c84470c7218ec259840480d74dbc087867903a205f40ba806b0ade04ec1df8bc880d74dbc08781d102ea04ec3f785b917a618dc31d8dad04164dbc08781d102ea01ac0be86230cf60cac220813909c212841e082a5055a03c48da4bd38c7218dc5e984ed17fb2a1c4c5821113992f4e31c896f930629e410889c48b731fbc263936f021e07440be81750c7218dc31d813b077e25bc1118c170b72111c6d645b98cf215bc22384db0b7125be9b7810f03a205d40be8679077e25bc2b78bc989b619e42b784b70b712f0e02e8e57081525be9b7810f03a218dc0be832b0fde188c31d8dad12de2f0c27085310c6e29fc33d854d15023aa41e04bc3821e05d431b817d0656131c33d84ed17922f0c1e0882d05512f2631b898b0c722f4c2238c1700aa089c62381f717912f4e2238bb0979716b45e082f49793094461647efa6de043c0e881750fde2f1e31d813b14351fbe9b7810f03a205f40ba87ef024e188c31b863b05e20cac53a84e10c8614c433187d50e522f1c33d83c0978f18ec31b8a750c860d9466682f914ee0b7c1c18a2e8fdf1fbc4b74bc18d521eea4b7c6370c7611046d645b9838601ac31c86250c4619ec31b85cf1f6216e418582c907820caa3f7d36f021e07440ba86790ade070c035817d0c72189433d86370276136c19583bf096e173c1e08efd05923ec2225d33700f507469b781d1098e1fbc311896f088a112c8788c5892df131c688903b03262f4a3f7c6390c4618ec6018c0902d2014486c84e683a34dbc31c86230c6e2f240e88c0302d2139c2228d110b9e16dc5ff8bc7041619ec31d8c01055a0a3c126896e83a3113499c8bc926de34440e8816903262f420e8cd110c7218dc2e7862309ce13942db842903a2064c5e041d19a224e3c034867b0c6e18ec3f786d90e4e2f0c0e881d3032606fc5868bcb078203d49c38bcd236a369a5e4d36f17fa1a8c2268bc8a72718e4027822703f2088c33d939297fb18e43118c0317fa05a4111804f044e07e4273867b088a4e4e68882a8979334440c98bc8a67319e42b7844d1a224ce45e153918422270a9c7c63b14d9347e0798d1ea6df4e3c9b784f509fa13ec311863b272213842208a50a72318ec29e8a6ca6df044c9b7538fa71e18dc496538f8c6e18ec4918d9d124a13c448f853d271b188c22084e0a35b46b413e538b84e237129c4c41109c14e1e16082b318a14e16159823898e316949b885b700ae01746308c2717a2304c7ad80e118e14e0e2438f24a70306b434c537f8ae622729bec36d26194db6012850ca07317b481c530d8c8641528dcd1b926da188c98680dca6f718dc9bcc63b1b5924de5c2893717194dd62789374a6ef2d2c49b8b42a6eb13dc5be537380a242c29b8c6390c7642c28dcc623037246e29b7c6370c7629d21dfc6270cf60efa9b6c62324690efe7b383bea5ff) (q (ReplayFast.packedGroup 6 0x4ba45a7504989b614ec6b350058212041c24d84991ace41ec6b04fa785023e1413d4337a2f20cda791cbbd0cb24cf219bc02d0485089619b82af005a090c19b8d6905860892725cf850e1e0d6a702c2e723b1224e12888928837106c69ecd55177f48f46ac441b807a0f2424c842f0b4a106c3b386b72252019c6ac80e904a601ec6a991cf21ea0c2c6ae8b2d000e0aec6ab4bbb81ce056403d4ae7a3fa355256bcd651ab240ec07a88fd1ac2357c1e4842f1ab646ec68f8d5101d605a46a681a11eb6379c20c48fd95ce4adc47e89958b6e355247ec4db1ad2085668f8d511a9a06849d2821490ab347c69e8d50861f0afc11e40ffa07a357a008c30f1902347c6a880111aaa356415980eb061e320422680c501fe06ee0a2808a81ff00446aa89951ace25a407f80910012353c0dd81bd1a9a357447e82f310a926564ca81c31a9926560df8d4f038a35740088d5505e6437c42ad0d71aba00446aa830f19021a8c6a993a310a903fe1878c81089a00446aa8065033a4704831899501fe35324cac0c5160905a60b4808a81ff0c3c6408d1f1aa200446aa88fd01fe06f492a8d5c91fb067489c430f861e35740db81c1037a35446a680ff11fa25ae83187e891fb0c3c6ae81c51ace06f40db8d5101ce25a46a7809100223554032819d11fa47024b4c49b1ad123f600883379aaa0acc6ac430f9ab20c3c6a681b51aa2039c0dd8d4f0122070c6b380111aaa09440088d55057e01940ce8d2f1ad24dbc38f430f9c9600446aa8b31002235540ce8e05051b03a46ac4201a3ea0a020ffc28103070cd40c141db81d603a46a88d1f190104f615b82da81a303a4916401183b60044640917915ad004672580d103b606d46a880e70382357400880d700f21ad4393813d04862cb40fb8d571aa62fcc6ac413da2f2076a068c1db01ae03440658bbd007600f46a98d5f03ee0914121865b061e04f48d441db802235346b48201190207fc725896b03b508066a68d1f1aa234f41004225a6d23572100cad71ad2353410082251ac1080606b91b70b6e09120ffcd4d0022067406b8c811c96076c0738d6523ca418c359808100f210cc01d8d611e92354a0edcd51036e35740dc8d670366353c06b81db048a090c2d282f11ad2401436c87972115076e6a881b71aba06cc6a7801117762efc10081f703fe354c6ab835b066e23f40ed89950a3a066c3758677051a0a9c4b44ad78a9e035c12180c5003a43a48db8f228023031406b8fa71a9a412400890790486007456b90e8a0f33e9c9cc50499f4e353406280d7028a392c64090e9003a45e41214fa7a0923e9c6408e4b0021412606280d704860074824814521d2392c640504981ae090c00e80c5209200427d3cfa71a3e35442db8d691ac2089469ec14f1ac9089624c82f11a3e354422682251aba34f481bc0eb1ab13e9e06280d7048a00748244f5b893235a2008c0d7190200448f987658262354a008cc8100c206742d285b71ad2358424c80111a9a07040dd81c3036a35746a78d671aa20b0c341809101ce1b22008cd690b6e358424c8c810022035c12181f71aa63204098c2531ab100466b08d690b4a067417881310db61d9c20f842100ea0034008910d05860af43b28d5c9de31e4c3b14e4b9aca473c0ac81b51aa125ae1788b2d1aae0af404980d7048607dc6a9801d049203148248c8120f212644b54d3d833a0b0c24c8caf9bce392c0498b93801a355c21085a523f92e2659680931aad2d6e178824292d716dc6b04765a72a355a112c2c901ea347c6a881a12076021c6af801d079209142d28225026108f60d6806305e61d943b0910b2282003c11e47658012002c69e45fb9ad2126424d84951ac2359c6b18d651d8a108c7de88f90a7a15342e08b130bf63bc45ad8b9309d62e22168c49505a11bfe153828504a625aa188cd4d0622357237dc2b1050a0b5a160c145029a09960a18d4c84c30ac4142935f1f4e098210ac0f504ca0b046b0849f042a1d942d286f595ce40da10ac0690df61bfc37a9063026244e4179800301fe35748e381bd236a354c6ab82151ab11d967ad91c71aa50b0613280f50582169c24c876523da2a7c2108d631abe0f1c24e847900a232ba3b2c7630eca418c86791392053003c11c4265885a110c2248d611abe0f2424c8a9f04ca1d8c0079028a74b113407a91c71aa64e8e1268d58a74311142db919d08554e7e0d182b50f454e766a7833503110aee04982bb0ec146a677d91a8a73706b49cccd5b061635328ddc2b71ad146de8db80c9088a00c42db842a9a3f347c0b88d5aa1db0a1487651798616356a390c5d70562024c8cf82850e2e44b43a3872122f246ec1b882d8a72f340c6a94e41857a39029cacb2d26d30c146ad46f981261be295ad19b1a9d48f612682511aa61a8c64052038b4e126489491410836004c069519988f2480a386c5d10c051a561598065045641c440a90b903da07cc3cb8d530506355c301869523321c342e8834d23a146860d881a91ace142c6a74eb79a9a136c6b34e879a9a473c8d04e7d84a6354a6eecd5b1afb05a45a7cc81105b10cc6b24007800e35441b58167020e353c0d490e31ab9001e0cf81a50346353c6b38d5d09ba2ef400393691aa9001e26d882d1aae358496281691902359421981451ad22d3c69980071d6d2d3e24c81f304ca) (ReplayFast.packedGroup 6 0xc468d6807c857705140a1428da1660912112c087233a4de20ddc2b70ec104be112818881a735640698d69051a113407a81bb010e007c9d0812e81a746ec0ed8d69089a0a346a68d1f1aa203d40dd8ad71ace126c0d08d61121600740288de71abe2a7c1e48d55084216940698cae851b113407a8b04849706bc0d88310844b0cd41bb4215886a35920f6c0c723e6354c35a87270d5a451c0f68d5d044a35341858214844b1ab48a381ed1aba031c8f98d530d6a1c9c87f81ad192e08560968d5701ee2fcc6a841ed818e47cc6a980df00220c14125812d03da09846ab41318076037c098807c8357094415981db000e004489d9141010206ac0a291cf05e2050a0ffcd4d035a3a1a010c4991aca0adc0ed84330042355c04981ff1aaa48f434b41ff9aca10cc87a8c9f1aba0c2c6a691cf035a45d2010c2b703b600848fe923d1aa904de22091771a4e0f5c2f14133886610d46b0903f1abd04be10a8d5481db15ec2d1402188661a5c573400da28e0b240108d570bae00346b08f491aa6467c6ac4021892a47f43ae85a50b6e07fc6b0400d85920f343ae9147092a175c6ac919f1aa6345c8f94007825e35847ad8d691ab204bc6b081371aaa169c0068d6701da04cc0038d4d044a0084013923d0bf6068477b8d5081db35a414680ed1a9e00346b3850b1ac604dc6aa812f1ac2001c6a682250b4e08f48f88d5d0bae0b1c6ab4137826e03b46a7810b1e4504de15d8d5903b6001c6a682c91aba06b41628d57012604da15dc02f00360084013802d177a090c12285b1155d04ce01080270022037c8d9400d805a1a546aa82bb05922d6c34a8d5505760b240038d4d035e04bc6b080ed1a9e042c11280f9005a2ef409986db0ece0cdc8858093012a00346ab8d6308420d3c2d28df304961784189862e866f00b419b85a504890aee6ae812f1ac203e40038d4d0d8204cc36d876722261a546aa81af00c60894146910b05762e4a360c6951aaa0bc4003812f0a6200b445c82468d2b35646b481db000e35340d7812f1ac208942d3923d0bf518262d38d688bf73d144b2842081db001c0bf80ed025e139a19bc12f1ac2001c6a680f90042009c00880df01ba128424e8d671b0e358a0ffc3cd084104be3048c81066e169409782f1000e3534112802f177a1b046aa82f31aba356c2fd80b7035e06840d381291ace35446a784a70772042c8cd8d571ab207cc128823921d61ab40ff80808bf71b046aa8d59044a076c2fd83370b4a182464082510df2355c0038d4d025e0bcc6ae82f11ad21a543c9809107524ad23c9c1db0d2a0b6c0058e330e451b062db83368c130cdc21186c1000e00bc00d88fd010e032483484e48bf717ec3048d5c8bf70cdc09782f1000e35341798d55165a17ea304c6091902123c19b8021002203d4371d1b50bf51b0600388551a99182600386c1239e1822360c3370b6e2cc46aa4609817202f419b85a5000e353411280f92272418c978899488af35748da8d56866f00bc0c1c49f030504be24f801b088204bc78f8c80825f35640ed802f088210ac2d28007044a473c0979063268e26520d5c2511126001411b412f800e353407c91cf025d04de11280f9005a442c069c2f1048d001e6b48d59000e35546ad8109005a0c2c7918246800f48f40ed8137000e036c0838d4f0122089401781ab1ace126c0698c81066e358422b85a5088a10aa22bcd1f1aa201940ed90710e4e1be46ab82c71a5e357219bc1db0b4e20543518d5281a704dc03281071a9e02441128761225241c486783371ac2169c8c980d2866f04dc0838d4f0122089400380db021200bc5de80ff03ff10b482f40ff8d821b142d2803d01fd06ae802806503b604dc00381071a9e024411290710e4e433c0d58d5d03fe320468f8d2f1aa107fe09b8065020e353c04882250ec2136c6b0882d240506ae1638d5703e6034c3c94137800e041c6a78225016e06ac0cf81a91ace35446ae8d1f059235a46408d591aaa094426d8d61105a1a5a003c0270042004400380dd1a6635a480281071a9e067c69e8d6908ae009c0108011000e037406f83371aaa0194048822501f200b48e090710dc61e5c09b86f90c12355c2e881fe9a7b34f46b08007005e35c209bc1071a9e067c0038d3d1ac200bc34081371ae316940c1c441085504de19b8d5500ca041c6a78091044a009c0108011000e037406f91c10dc6115c09b8d5d01f208ec1788183074d34f66b48457004e0084008800701ba037c19b8d55020e353c04882250b4e126407b8d51033e3d148cb4d3381ee3542386c44120bd115e19b8d3c800f0cdc6aa8bbf051a001c6ab848f066e35540838d4f044a127c2508d611ad2359c2d381ab0df10a3622b828d1901115e68f90371aa1001e09b8d5d08ae356c183800688af123c19b8d5500ca041c6a78091044a41c43cb8d6908ae128c2528d610b4e1c3401680250501115e0838d4f0122089424783371aaa01948e086e301f200b422b8281066a35c42508d6688af358c2478091044a019436587790ba24484247802f0036115c22a83cd079611a46b090f31abd1e4e26d8d60826f0cdc6aa8021004e00446b4813701be037424f84a1093a35846b38d6323da3bc429d41379ad2041c6a781a9066e35540328091044a40148e087610f2644a409b90491ac22a7c6998d5f085a)))) (q (q (ReplayFast.packedGroup 6 0x1406f80d3190201840068d4d1aba06b400587612282444c0098d5505e603fc0078ea4802700240698c81002600ec6a9807d83ee00140638242802700240068d4d1aba06b40698c8100c2001406f800b000e004487b82c100263542010c0d3190200f403e400b801235740068d4d000a031c04980010016355c0108d5303f2030c03e86ad21d603fc6818d5481ff0bcc11b40c3800a031c0698c8104a2090c6aa407d800a037c0698c81000e004403c80f7066d0086004800d1a9a35740698c8104a600846aa82f3104900865c4800980123572009c0f7000900266ac80130122353c00482f1001a35340d6800501a63204003801101ee35440a6812b0db21d14097401385e200346a681ad000a037c0698c8100c21d84889800d1a9a001406f80d319020184003801101ee35446ac8e5b273a3b8a006c0d3190235640068d5504a2004c6b084df1aca0084356800501be030c06080d31902001c5de80f71aa20564040922d00f204cc6a98035084e4292010cd651ab200346aa82b301a63204128800501be01f407b80211aa204cc37881590b4a4bc203ec0d3190235640068d5503561bbc010c78f0026358426d8d671aca35640698c81000a037c07b8d5102b206942ad81d71ab60ea41d58d5d060e0e9434089690a71004e6ac800d1aaa0acc0698c8104a20084356875d21d601f430482390026107203ec0d3169d00860698c811ab200346aa8251000a037c00380110042050c0a28ddd010100860698c811ab200346aa8251000a037c06180c1000e2ef432e8d65086604c403e80811aa600f410a81fb2352357a006c007002200348bc8142801b00140638bbd027600346b084df1de9003609d81451ab2001406f80c701a6320400686ad245a4e5a006c13b028a356400280df018e034c640875d1ab635f46818d5304a648b40f685a51eb6107a002c0211ac2127c03780d3190235640068d5504a2076c0088005047a46d46ab80ff0b4a40fc6af803d03061dd489d914100f204a4804418383fe00846b0849f01fe169421583c70352358c6b4801100de001411e91b51a56355a07fc1a91ac635a40108d61093e00440378005047a46d46ab85d7001a35540c18d590566034c64082510e061da2002c1a91ac602540108d61093e060c0378d59001a355415980d3190209440ed801101fe1be4002845681ff35640068d550566076c0d48d63012a034c64081830042358424f825101fe16940998d64800b060c6ac800d1aaa0acc0698c8104a2076c0308007002208ac11d800505e20bcc87b82bb1a9908f66ae81ad03623ada0ffc02106ed06a60108d61035200846b085a50846003400880211ac201bc88b8d591ad207fc1658d5d07aa027424f81831aaa0acc0ed8007177a41a411e8d4d09b647d43488033006a07fc6ae80211ac2060c6ac81db001a3554159823d1a9a136c6b3868303620f5424f80d3190209440308bbd20be085441f90f6842b001c008814502860c0c6ad41ff8042358424f806f01a632046ac800d1aaa094400891b51aae11048bb85a508421da46af90eb007a1ab410a8892830700846b081831ad212546b181a9888245da0c1c01100423584037848f1ab200346aa82b303b6034c6408251030607fc3718d5c830700846b084db12d2359a094c2f1000e00440a2812904c900860698c81105a35640068d550566034c640825103b61a5c6b4400d801a0b146ab8d691ab2076c0698c81030610b411f8d530352356c22084471ac235946af841b004106a61578d69058a355c1648d5d049610b40ed80d31902001c2fd81a90d5a1c7c0408d2f1ab635443e491ce8353024c0ed80d3190201848a387530ee21e8c30281b103520dd46b38d4f04ce142c0098d2b1ac517ee6b4849906ef11046b0424b81a632040ed842d0126018400385d10bae358c8cc8d5f007a01f435686b50e4e34bc6ad8d510f9235340d687a3093235842588fbc847f00ec129807d0d6a1c9c37d4183801a0b146ab8d691ab22ef40c18d610b6e349c8bb83d71ac617ac2eb823f193e238c1808d5a847f355c0698c811aa60a9c129824a830700341628d5701260b246ae8d69055e35640ed80d31902018424c8183047e358c8cc83d108f217449258409234201748388d532302467a11fc00d058a355c6b4818309320b246ae8d5903b6034c6408061047e1c846a9423f83ee46ba0c1c0d31902357c2188183001a0b146ab8d59047e327c37f8d52847f034c6408d5f086200f40c1800d1ad212641628d5701260b246ae82af1ab208fc1298d530042356a11fc1db01a632049cd86c4830700346b48499058a35640ed80d3190216942d8823f06ee358c2108d5f007a0f2421881831e311086762919886ef35a46ab80d31902113c2eb85eb030626842188d5f235e354c153824b850a25d20c1c0d31902094c6a98d5b235e357c20d8d64801b01b46ac81db01a632040308011222e358c04a81831ac2003424883cd04a6354c6ad8d6923e643d4681830b056e16946ae8d4d035a1a820c1c06d0022127c06e802b0b6e060a006c06d0022113c0068d6709424c0c06e8d571ad2175c2f3883a801b034c640882d092202546ac81db01a632046b482b7001a1a7436285a5007647cc6a9400d81a632040038011049606c40d78d5d1a9a00340a186ad028a020219bc2c11aa1) (q (ReplayFast.packedGroup 6 0x299a481cdb5133e29cc4ce8902933f2624319895103b60d844e585f520b2331a4cec5cd14b226244a883e50226133429487851e9a1eac66389ca932b151c156497591960f8c93a496b8f9229f427b84f912062a422b1c531152618fc2b1496983a63b224b2c11907f61352483d1fd06a51ffe1f2871b82261b822b1c7c914fa2a4c4838a8b0ac62a4431b85cd0b8e2a144c487ff06ca2594495871b214e29240ea8369146e0b944b489cb216a141c7c24969998e404c8b7471b8f9229f452c84f900ee0d9431b8a9314463bbc1b98233149228dc662835d139639dc9878517038e157c3cf870704ae082c38d49659d8619444fc47ff9526241c54585631522171c54285731312173432790990ff61ffc39687b50f4225944958651144608cc17a85ad024e1044273496594b21f2453e84f92125158e5498ea912ca29642e48a8512d226243188a8b0f9229f4549856309da29cc85b8a67223e3eda2b1c7c914fa42b43eb87df0f4e1e8466389cb0ac64c3a4b4c9890cbe2a2c5498a4922ba33343eb83651dde0da43d3865d146e331c17289cb06be0d4c8fe873f066633a24b2c7c914fa2a4c27b896514e6146486849658f9229f427b8a8b215a1f7c3d0853914ce10b432f8f350b9d25463e4851d14f9241e3e48a7d0b86170452c8a910a3a13dc86849039d8624aa47ed2132131232628f8f16917718c477248b98ae649e242acdf5149120ee88786f9904e1be48be482d8b8e17045428805151520962e38a84900b18cc2b985f320b2232a3e4c7c9100a11a429e92431cca205e74f8fbd09c520560bf9242901318ec8c148058a7a009473247e9a2ce3cda1ccc3991e511f9675584e68f9312cc533479389e238ea3c7d10704511dc61b083bc8ed30b94173818925c11d9681d81748e8b14a422e83f309191cc612690728e4315dc2fc85aa8e37410c33f90f1055916ce69085cf0e421c6c2d98efc8e4316042c282808b6716cc390842720be47d408482ee8e4313441d58f2b264223fa38dc17b0186240c47f890712020f8c79547038bee1fba20ec09322910a2e20e828b1ad91bfe8cc8e648df73cec47246f9a46615ba378cda71b451bbe273810118151b8e13b82088db30c6418d82c905191b162b98e3687a7134c268805b081200bc1e983cf09c2139c0e18163028620146a346c1a13e0bda350c37d05ca449a34ec54d221d1a5e2a6920a8d2b0d749b346098ce20b7c31046078f6a49e2302c5710bc9180627d90ee8bf717e49464547844645fc11345459b8e17aa29cc51b0ab9123e230936509ad115e2f68f6e884318e473492ce882b15ec00680ed053e22ca002c49500090eae1d584151355107e02d8f1d0815107604f828b1d0a0a3c74c441b949e0fa45284415933a0eac1f0899e875723244ce43a594e2044c494437781de02ca05cc75f0d5e106405c807a866f0d9c1b98b14862f110461d42c58926156c29b40cb8182032c0f342c18d3e185c2c842bb90de2f0493c429b8bb6488c19c426786c24d6a132d15b0a25098602980ae8497184c8e2423f927a0794798423d8062205c13f423b88c2179a11cc4ed238908de11b823919c6093c789423984a6093467042379e12337c1288f048457013c04442158536164a0ffc671238907b6138835f0555076e2978e7683af17b445d41bb941637141be810723fa0c7a0d5c26b01b906a630b903082b7199c0ad86df0fbd060e21384e6827b01640278178826700bc4044131813a12948ee412f929a253c2768950825735246a586831a7d04a689093410bc5034e2a38f8e81873a9c58740bda59e0caa05dc5f70c0d01f62fb80a30a461c6a010c25f26a5004e89187f480230db4917400f84e217aa006c4610bd5002e290851d170100263168629062d001e07581ba800b0f2c8df400392923962000c00123763562000c005000603dc00040039ab2034c6408251000e3552000c00101a600140048d631aa23d6c6b0800d1a9a32040058d5500061ab487f90eb097245dc2d290290fd1002624a8d68800735440058d55001a35340698c81029a00146ac800900023d6c6b080df00f200840018d5f207e16944b593468017002400280c7272e00346a680d3190205346ac8009000a037c0638011245a1ab435a91470e4e003c6ab8bf300163572007c6b50e4e1ab43b88d590012001406f812d0b4a35a409e82d71a5e0ea41418d5d074a1c3c34085d10c01001e6ac800101a632040038e7c8013000417880091aaa00346a6800501a6320407b8d510fca3562004c2f1017a00346a6800501be034c64080071aa603dc6a88d59029a42849164007800a031c7a48f5b1ac1000600480011aaa001c9b480d3190243043b2400780023554004800d1a9a034c6408007028a05346ad8d51060a438a003c0bb000d002e0f88260800f00240008d55000e00346a6800501be034c640806121ee000c01d910d1aa60bc403e4007800e024c048800a800300340698c81239e0002005cd4f23c6355a000cbbf000a037c6ac800b07521cc45df800501be034c640807901760004007400b977e00240068d4d000a002c009800e817700140068d4d00270684699400f9ab200346a680d30a8a3202005c00d1a9a001406f80d31902024c04880bb1aae353c20a90d48013356400480d31902002c12982510186354c0fb8d548017) (ReplayFast.packedGroup 6 0xafc287850d1d3e119482b42bf8cea14c429e855d035728c4521924f150101be17e806f0a9614f42a6836106be17cc2d984290a6206ac51986a502762a1c54482bf14f11a96533836115220d7c4ed8ccc8357049c2f981ab13b62a245198a1f05be1a924edc9db13b906ae23485cd080a17cc3288db1023e079425e80f1000211b46f7406f8bde0c540d582fd0a9619f4214851306c2119454f84e708563b1414e82a100dd2a7e32c864f0b9d2a465ce8b8d165e25a456a41ab85fa152c33e92110a9e14f435585ef062a120431485e5097206aa355c017246910a617e854f0a96153429e85310b6617cc33e835f06c205fc2858e9f180241bc0178a33085236c4355835f1d3e152c2a7906f0cfa142c600802f152604941b08a9102ee05d4195844525bd2a461b086d08d572a4c9298a90885317cc2f786ab08512a4633d8a90952719ec32785cd1523417c27346ab862a29e45228eed06d237ec54186e50c8a1aaa17ec4690cfa48441af850f0a1a3a7c27184e507aa3ef4251906906be3a7c82884e305fa2a2e33e85e504d62a2c25c80dc951703140d9856f062d16ce1af85b3150b15349918a7d8caa25d22d9c67d06be4584539846904ca46c42688a7d0a6216ca53ec67d06be143c74f843f09c529ce921853d1bf9299e98d8a88857f291415f89268b6717cc234867d06be458413291b1085229e42d985cd150d16ce1af8361146629141b481d31e7d10a62f98a8883db19d43fa90d106d22c9a037cec504d611a42148eed03da108c03780f7097603d4156867b0cfa4c6c95785b70b8246c42348a670be628cc20285b306560bc4887813b0a622a245398ccd126e3ab2539c3691489299e20283330b6501be762826b08d210a47768669084601bc06e8c3b0a9e490c29291150add0806315862704012966600851294930dcc3e648c9822e046401947218be62322265c6450e410afe0ea84ca83770ba40dd40ff857e03fa51bc63b1ee9288e22e8c0893f317c496149cb837233224d0c491199d159e2b390f0933f038499a499d82964c1a036c06d2605262619093168aa719542a9496b811e35ea4a8c0f1270524e63368fe680d301a4977446f8c6a11ba46ac5f311a924561c58e9a85a30194168490382964b0241dc361055908262e88024819714c448180cb208223c2065c531019614ac41d40cb92a2045c08c816d0a62240c88780cb1272475426840cb8a62139432c891520a2138c17e80cb22be3d3c2938dd71bc20f3c286826d018e3b4c82b8fbd07f209dc12482230411254626a8903127314c4820492b8446089c0fc93589207057c8b0489181de3c92447c43d1875222e02c90a490df046c08f805b1e9d21560b788dc8d9306c434186c8905b0b2412447c9879e43ca300c1cd03a624e22b1c51b07d213b486e451989f639d484944cb9e6e459c300431590de132c54887c914fa0c54524856306ca146452c84f71be914662658a910f9229f428c8a7309da158c1b2886f062a215228cc519152642dc41645638a323a6c549451990de132c54887c914fa0c5452486810ac6146487787df0f42222c1b48a37004a143428b856491170c5452484cb15221a0428c886f1be914662658a910ac621bc18a8a490f9229f427d892b221e288c777930c84731464920823890df0c5452487c903a629f2416c54d0a4e20a47de850c8d2f0f4c5fd44cb8996173452c44cb89961a5c533886f14e6222c3e48a7d0a3620b2445c3e10f9229f428d83151492186426487830f3a207a437c6970c9e17345fd85c70a4e0f4a412c72d05ed1a5e41283150f921a5c0f289890b9a2964495831514921f2453e81d3099601dc67587ff81ea022a3bed18524ad1a5e18a8a490f9229f40e984cb0c6e193c2e686510cd629642e08a2315162624119869714e60f949858f1b1f52059c8fc469791f24c2c0b68f1a899717343e48a7d14b213e4275892b14e63d3c29391610c9e171c2e08bfb07a6058c744903d09cd0f7e324886e862b1ffc5498697150a0c542dd8a8b0c8a171c54887c914fa172452c84f70cc21f7c3d089510ac615940e6877c862b1a5c54285bb0d2e2a145458dd90d2e2a144c48a2304661ffc54986470f9229f431c89511116223c31892170cc63b9451b87d70faa1f7c1ae88ed0f06409439487a111220d9485582f705ea14d430f82e105c64d6c2948a7314ce13b426584c902261a6402383df0629224634b8a850f9229f444884f72035224634b8a850c7223b43e48a7d12a214a480a888da18a4c3a3ffc697150a16ec54585c707122a4451189890c82198c3ea87291d360d941c1886f146d1a5e98d869712d629642e68a910f9229f42768a73216e299c2f9863312a236ac3e387d722ba2a4a34bc7ff152225444ce8697111a272c82687d707121994511488d933a19542a9888d11221a5c3ff8a9112a20d844cf81c712060f0451192eb0c8647142f984b514cd1a5e32a86971b69267e3ff8a91133a0e2451186430caa1f2453e89510d1a14c47ab499d8ffe2a444a88dab1526158c31f86610fae471482685f31396299c1b085290a1e143433f80250c4625d674f84e492071f2453e81c7039a4834190892a8fff3b0c4c485c1151615cc48189510f9229f449581cd0b9a296403b897514ce47243ff8a72920717045458db512a2173452c8903100a))) (q (ReplayFast.packedGroup 6 0x17347448a230c9e10ac3f284e109ce14c474f8513264e113c0858a4d148e414c18a410b960e113c18a812f20a6297453b810b150104be52b8a7b14e2042e27581d30a3a4a1a00bc5211641004e08585cd021623dc29e853106be004c3f48601002e0d840f6895314d20e74097813b10620ec42108b1709da2c62210c6630faa4094516924f14d50e7627a92d88607174c13141ed8962042e47b854b0a7a14c41af80130fd21974300867d24221aac08586510276139c181851307aa10a4316890908ce10846de835f06c207b45868b13073a4ac20f6c35f06c20c542f68a3303da2a22484c0130cba042c09d84e706c20d7c30088f7060614c429e86510fd2005c9938dad12a510a633d90608607153c2a5865d0cf641bc6d1905e821723dc2a780130cba0d7c33d810b1d3e41bc27388e31b4616bc95b42a18cba19ec92d8fbd255a3b5a085c10b0c0223dc29e836114fa171c199410b86c223dc29e81e50c020a84993890902160c0c21489011289042e0f2811f02160c542f68927128b047c6d892248217079408589470226072c70949099212251427584f3128f257c2f68960928b25142778b4b0bda2d324a2c9450bda251a484c303085213e45a185ed168910a65be85ed16fd0c0e4ab85ed12b10a8647b853d0c02005c150830316be2cdc27c894c86070c0c59c84ef127d0c0e27584f3129d0a861b0835f002e180400987e911ee14c429e84290cf619f4289830303ca047c32e85c122ee139c09f82a1054510a60f2811f06662422181c65d07aa288c2328ed709ce0c0c6fb8949085229a2150c2a111ee14f4355867d2422496c2f2925b0b1200cc053923694fb079408f8df71213252477c4429947e29f421489090bda2dea53eca330bda2bea4eec3151472292c54a8a7f151a19142fc895b83a62f224a9ca3f145a29ac2148a68926329e40e98a4491ef004c1af867d0a1e3a7c46747e98cfa23da17ec7e921dd042e7498b288027180400b835f06c2042c4a98013145228b433e88f7095e171c2e48a3b146236b47998a388027254c085835f06c219f447b839f0c02005c00982fd06e628fc25785c70b9224c205ec0bd0a1924c61958b0d1fe10bf633e88f71499004e4a983670216005c498801314c214f417e4013802e19f41af88f712b6042c2e389530c0212bc2e489dd14fe36b4009495b950212cc53549318216171c4a983670cfa0d7c47b860112622a547378a769263254c085801712b60bf4298893092b7155c2e386010cfa17244ee8dad0a1e14c43be8d1892a7042c1af83610c02005c4a98557142a074c509867d11ee289c79b874d0fb2171c2e48a2512b643ba4a9ca190cfa12bc50e48678b92256a257ca231cca14f425780bc8217219c54584b3143a0d7c300895314fa2a2c33e8867143e17b47448a2314360c54509846122364c9c1b48a590a623a7c0858a93144a13b43fa4a8b94fa254c4338a8b062a17b454885310a7a25a453c4a918cfa0d7c28789dd14652a2e53e895310ce3a2433e835f1446118488d932714b23bb42988e9f13ba042c68c8a930ff61f6451a8c95147129f64a9886706c20d7c5228a15145217b44ee9327062927761af817f0cfa288c1b987d30e7620043e685310a1a12c405e49538cfa0d7c1b088f7149a19f41af88f712a617b4544495390ce3a2433e835f1446180447b867512a614c429e854f062a4c9c74f906f15262a5453b8a27150213b432181d31ead254e88d831491ef153453e88f690cf005c433931b14d5219e1b0801710ce28fa499c5311f89219e00b8a63143217b400b867d24220d7c4338315145a24c4298850f0a1a3a7c232846320a2138c54580bc926334644b487f914c21cd4090c1212485242698d8b748d4b134c15f935d04ca38148bb46018c0219f41af8f3d0d4924062f683148d4b4d9447c46018cfa0d7c1b080170c0213448b0931b14e609948d8843f101a1f9453486a5147d1f9632787e517f520368b0865d26ba139c080886e8d4b29ac50c8a2d14c20da40e9930c8c0319f41af8ecb1e9e0fd41fe860109a60afc13280bd0d4a496a300c67d06be3b2c7a783fd26360fd4201855d002e0d8433d916114e621bc13281e526a2040492d85310af62c8c19686010112030a300c9331262254c4b4894e857f48442698a730d562322037c6011652072c4b04017857e45841af867d04ca01bc15f84691d96484433d84d114e6100c2cd83f5017a1aac92d8017254618bc0198205840a492a05ec50f1d3e415a00bc35f0cfa11a415f806f1d960d8432e826514e6005c32c80bd09a20fd42d0855d0cea4844298925b09ba1a9446481e513ba237469080c3120a23fc4868901101a24224eec12d24951a96137924a817b19f426883f50b36100c1af8a730aba48441b0867b0d5602f22aececb0c9e13442698bfb08060fd41328fcb0b7a415c95b84e6857f01bc2e3806f057e0bf42e4853d1b590bf61af867d0a1e143474f84e309ca0f5425185c920d10afe03785ef0cea0d7c1b08315057e292c4c585c90cf619f42bd82fd152a28e41b485bb151a19142ae85310a7a16ce9768a7e8abb2a3451c83690a1e14340bf8e9f22ee44f451293311d8e4a8215fc06f0b920afa214c3690fe90bf62a688f70caa1a447a981bd20dd0afe1af83610cfa199c3ea87df204a1e842f783152636) (q (ReplayFast.packedGroup 6 0x3aba5a7d2eb1d352cc602680868e872cc43a14b4b8132397a598cd8b0326062c6bb4b2f8cf60f124fcc71d13f12ca600582ac9643023c04a8d8496330d7c1a94b17919213521e9c5c107a506ae2928df70c9e14f40d584e4961f239499f85a29613122c7924b0580aa089a57dc66d0ce22c22573c1f30572098a454c58904de1792222c1511e350bce1af82710551089622293a10b6e00c411280c7048903fe0d682f3115203fa56bc63b21452b561ae8352955719948138f00954345dc2f344af895e414254ec4f109da27c2549c98d152308444e74a8b8c52179253ec66d100929ce75f8000821b49bc08649fb9342468c13e49759bf6147488c42158bea0b3c1088214824b049428384d292d325a45b985f7141925a62fa85f313f5232e2b988ca92c3118477646c18d820eba277c96109de49a45364961923e249427589228fb70d9c3ed934c87a717342e383d292a7047c709494fa2ee178a277c4f909de29424a6c4f314d91f9615e8ec726990f4e32784d10fca2fec75583d307e24b8a4a3c6332071251679a8dac82bb13e40ae493d89a24d74484910e926b213488e90fc92130f3c95b48f78666382242dc4d326ba23241e784d0901b2c0c57b47f79ce6199a3f9d26f006616246a347e980324d0a3e4c3690b951e7e1b28e9a8efb1e7c3ec90228ed315dc93c47498866095a36cc5bb0f911a962cd862e8c1732ac0a88de48c03053c64e45cb875e459c8ae45af9a3a29da2aec11f26ae046a2a5cfeb0629150e12e8ec4895f4adc70a41818a8606020d5c56f02ce06d40d5448180ba168486c4429a1024cfa210c0e117f10afe48d8113145d06ae6ca81e10add06062d7903c82170d946fa40cb925a044c53a400b86be002c9218e9f0a7a399427284e30cb212dc8bb401394e6209a005c36106be042c009800b0cba060406581ab057e147445d439d86da0da450942bf83560d841af80130216002c32e81810196196453d8a31143a485c4c141ab86be1fa4540836106be1fa4526867d06c20d7c009810b0fd2002c32e8181019606ac150d2d1147506ae318839f149a074c6f68c57180e494419640cb8fd22a5453f8aa10cda1fa41cf80cb1bda292a065cc531496289419681d312d2032c60241818016197432c810b06c20d7c00982a10fd206ac3368e63057e37b45508aab03010afe525818109da2902150c36106be004c08587e9001618f432c865d035619b4731828314fe290c5368a7b146221d443c8a1d153a148490b868921763f04819849b056e06940e790b883572a0454a8e631f76293428e81d31fa63f042768acc8017042c1b0835f0fd2004c33e839d0a1e14c400581ab152a398c3f48a81149a28ec53b851d03a619c493041ab801619f41ce850f02160d841af801303560a843f4893d0c6214c45408a3b125e147433884fb0fe50a861b0835f0026042c33e839d0a26143c00581ab0fd21aac1508a4d0c620d7c5408a3b144e14740e9867106ce3f020d5c7e91529002e33e839d0a1e14c4289810b06c20d7c00981ab0016292c21086ab14fe0afc1508a250a6225a215fd16110de04042738a390a3a19f41b4892d09f2296c76584231e8249fc54642a1901a136c8b0867d09a2016c1e8921124de19ec9678117057e1a942c18589216e0a8436c44218cfa143c298810b06be004c51c83690852108408591a68853182c84c877d14fd10863368420801719f4287810b06c2292c009810b0a6229fc336800b1cc6074c84e442194fe1f1c3ce925683570d8400981ab0852005c6ea867d073a143c298801302160d841af81ab0852005c3fb842109f613b45868aab126a04ec240442983560d841af8a29084206ac33e839d0a260d841af80130cf610a427d84f70d56458426883d100b6143c2a585310a26484448e8a3d0a3a0afc85b87f708ce0dcc2c492cf142910a62108013030110860d58361148506ae33e839d0a1e14c41b0835f0fd2108473381aa884319f41ce850f0a9e14c4289836106be1fa4009867b08420da428e87f6884318c4336921110b614740e987f70f8e1fcc1b2836d0f3a1fe427d84ed1426157448d8a2f26ba045c08c84d107aa1da401990b30e7d0e761af8013073a04942108429095e22ea2aec1ab24ae13b48b08a2e895f1474290916114d910a61af87e908521474540442986be1fa451d835f06c21fa45268013084218c41af87e90ce21f1c3ce839d024a14c4540925709da458453b442186be042c3f48a9506be0e74092853102fe042c1b0801322c219b4731800b0f8e1f9c3fc87331472292c1b48f7725ad0e761af8974857b0d9c99841818a3a3752085c35f03021fa408541818c9e490c29e8974821719f41af810b073a004c1b08181185a28b451d8a2f146219b41d885cd1455060633e839d223e19c421085cd085218d45fb872b0e961fe40c08a6b14ba0ec454041818ce21f9c399836922da3cdc0e581d3124a21e43288a1d05be346485d87d30c8e408417c849b057a06040f544298ce229dc536836903a63cdc7e0874b0e92182c3068735204a426449992d6884328fc5218a410c6a1bcc3d583b1147a172c2e28a450d8a291a1d8cbf70f3a18d41f084eb1f7215940c98844873b193c26884d317f615743f2826507a6128c211903c83db074c79b412fa04a477a085c36106be004c2e0867d095e) (ReplayFast.packedGroup 6 0x17b44ec4e2f8be217d45694b9b8be22e6a55ec5210a462af25a9c52116a538560e9916e9bfb14f41164dfb81de0aa26f9cab322c1379e8479352905f18ec4174de59192134a6ecc63f0d0d36d631c902a8497092c6ccc6190991362e57b82a49afb47f41524b638a4214745364b618a9a14325abce651f7a13a22ecc5d90a624cca5a9c523134d2d463169126876b0ed433f4b4d9192209a5a2c101020635f25a1cb3702352d0631c857b16452cfe5188369148522c68fe85e4848b22c41224b398bde0c5259bc65d25c92c560e98ae8962317dc4df4b05a4b6009257bcb6705512bd62018af39a82351a578c57d095d2bbe25a84a901b92bb606480d903cd152632b839b0a921a4256fd2571f9e426a4afc5f503fd255e4af84ed12ad21fe2f9887e920f0b94483873e957747f48f982a49573148c5b04ab599d64c3a103c2070bcd2ace29382648283153c0a0499586c22652558c63b0c5d2aae25584b901b92a9602982ac952f0e3c1c880dc95170a9458282a8901b2d8c18a478f827e046a37cc671209913a629e884288ab18ec3c744238cda19bc5cd4387870e0372198c42326b90c0e1af9282824314842918b3680ff18c46558121142e2d5403f8303145629541338dbd0662358c3f343318bea26fa181c01300fd0bf61ee917c845b14ac37c407f96aa285c03f82fd06064ddc116863108aa13b4529430385fa295418185230a420cc222ace4d0e6a47dc3e985f30bda05fc59b932716890cc62598b36860718c472691f70be617b46c542fd95e62bbc17e8af480ff2d5450b864321de1f5c3ea87350e5228ac1b982df1b321f3c90282f70a621f4c9a9812702fe0c0c198807f045b148428e8b4080ff07cc12e822d024e126c2988643195607fc82685f30bda2b9c72087170b4a1de422a807f22ee138a198c73526a609746558b4317ee174c5a98ec515162a842744303a1de1f5c39a87d302fe366429882898a4a143a0e7c53d09c9048698d833702422d540098a3d0b96074c52940138a56004a0d3ce830add048698d83370242069c144830325622c349bb85cb03a62d0429083310be617b459c8b4d039e4cc40bf9326866318c48fb8db486070cc418147378be64c42198d31b102a073c3e9430395e62bbc17ec521154a22ea144c1a702424c6c57b8b151626205415e81cf8e6e1f6440641a782424c6c55d8ab715662ae429084b323ce2ac2090d31b066e0bf432181210cc21f5c3ea87350e520a240a283310f9e2a5c16f87d326a6486c99582f7034e07cc15c81cf1556190c33087d71956005c0ff904d0606455c87c4a9795be3ccc5784331962a39b45a84289a6360cdc1cf833082430bf454b90ef0fae1cd40908ab4839f43bc3f087510fea1f3c24d87d719562d0c5888bf71e4e0eb42e98289039e107255accab15e62bbc5fb8aa58be62bb254bc64326362bdc5ab8b490a4207fc2f984b3167d0bf698d8abb156e2a5c5528ab30c7e148417e81ff03a617cc6ec8ab49bc717b497a4ddd84ba47a26ecc4b31561371e23285e29b6b1f5c4064aab85be19946cc8aab05fa48143eb87e109361cd43a8935325ae45b41588db495db12cc5764dbd86e6409439987cd0a624cc40bf915e9b6b03ac8444d95a2621bfa6c5cdad149e44c418a4b038fce1ccc3e9480d8cc645743218aba866f2034552880d066e2b7a406c80d06ce2c0c55d4d8780ba13524aac68f07160e3425a89549b0b0aa40fd8b049afb392c18f4d7b86be4d6a6bbc633113935c676383389adb14744524d6980164d6a6b3c00b15ad35963d287bd2501358e28e8a529ac3148c28e8b389abf031c8234cdf9d1e337c78781511cf1337e7478cde969f22fc2e745538aa62d3a6aec211198e0b3c5a5c7af0e164072011c02316952c5e0118b1696b7008c5ad485b8046216a3f9c0230fe5222e011888a9193008c464410d804604322a2c0230a8904c601181308b07008c2c1482f804620ba069c02301a52d3e0118b4e9ab7008c88b4d59804646a24aac02312a909b6011826c955f008c5574d57804643226aac0232151354e01192ea9aa3008c88a4d4f80463d726a6c023259d1ac601186b09a93008c94b4d41804649ba69ec023243d231e01188c69a67008c8da4d1f8046474a68ec0231e8533ae0118ef681bb008c06e4033804600ca64bc113123d27b61058f8c8e27118411d914f040e18a467546138bea27b22b1c53f0e26325c34986570bca466c992424b849627da10cc51f07d2158c3088613114e0862455c4f511552bd69588af49a2f002c33f4d03850233ae163868e99c73bb42e749f993f238b2667ccc704220b3c4fcc9f90f5d08e6276823891571c844554cc9a64e11841a785e6801f09c48de800e9977100c70584d6995f02d4403805501d932ae3368b55a636297259ecb47167a2d52653c023262600ca64bc6290e25320631786a78046371a2b2c6a70ac9315e1f888f098a734342d38d4090ef0f2443b46ab8a4a37c2011c023096e1aaa604c24d174d301e19783c2980b38bc653824f1c353006292867e97f73a847284bf9997a093465d4bf382ae05446f14bc9a17a0c5205bc0b700f52f067e78e6a977f0d9434945638be6158a5dec5f30ae640425c9c367075d2e367b685a71ee52e261298d1293231904321899096ff0b1c1004b7b85be28725adc6392402)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a9a567cacf247e491467f4acf9f222e247a84acb80b6102a560cac104a22fea560ce3902923a5a55fd045201d2ade159807885a306841684a0588f62b2a4f7c4850809250e4f78d1280f303a412882db231a01e249fc21119f1244648889430e0624fa4f7cfa908623eb24f0c0c701ae078a4e8cdd5136125c64b88ff488af18cc22b49719a6a10c47fc431ba5720c6a433c6350de61eac1f285910c3627da0e7c65d0276073a40fcd5715e5034e1cc80d28b0746942c18aae8efb190431f89568d2313dc3be8ae8802f005c18a45558a7a31c473240178aaa219c00b869109662af2348c5550966005c2aa8691103d219e7348554903f22ec38a8a268ba73d9c8a29133022e04646ab45558aaa005c28e8a1c8aab005c50e85550ba6005c32f88670aaa005c33387df0f42285450d81d30411174e2aa80171af2207a2aac5551e6a155400b881f0ba62b3c4a3883987ba23c22e9c4f70ba617b485b8ab6903f005c3378e932399155600b8abf002e155440f8a1d09ee3efa40fc0170cde4734348c5ef1431155600b8abf002e15542e9d31b1176289a2aac5ed0bde2b0200bc01706290b0633187d70fb21e9c160450f8ce23352104c4ed25a9005e32180170cc61f843a887d5204a1f5c39a850f0cde39c479a82090aaa12cc40f88390d22274498681d31412278c2e98bf68d23190c33187d50e5219542dd869113c628149a68970907327fc4f081d31725207e32186630fae1cd433785f1107230b466a45558a1e005c32186630fae39c41048555103e1f5481287350cde27bc5fb84b31462174c54049ef8c86198c3f0875103a60ebc41182a0903f002c32a8db50b76190c33187d50e521a445188a7b269a260a348c6430cc61f7c3d08bc08aab3cd432186630fc21d442aa869103a63b62348c3af10462b322aac00b1e6a36d43cf930d03a629b2104ce710a1e005c2aa86910966082475785f1138a207c4e742098c86198c3ef87a10cde195410488a50be22f044e2481f83a64df2348cf350966190c33187e10ea219bc2e4869116c622942f889ff2256280a348c6630fc21d443ef87a10cde195410488a50be227bc56f89fe8413145c5b0854d041115562878e710c72190c00b86630faa4094005902b0d2215545408e531e01155631c800b205619542aa928f10f62bba348c50f002e39c43488ed30cea190c33187df0f4213b440f4ea5804a4d82155c09b012e0aaa348c639001640ac79a8a6d1da619d479a86430cc61f843a8869103a63a92348c639001640ac79a86430cc61f843a887df0f42197c32a81d3075e0d9434885310b9236b42af4ed38c72002c8158eaf9e6a3aba760cb6319a939c62878e710966190c3378ec116c620344524ec18c86198c3eb863111e20f7485e89c7164e29e2738c50f096639c42878ec1002d174e2e99020978313b40e98bc124ad3b06321866f1d822d8c45285ed14660d9c498930c9d83190c33187e10ea223c41ee90bd146624c45c94e718a1e12cc28780170c86198c3f087511d8217b4738800b10be19542aa928f15dd3b067608eaf96c63aba760c63b0a5e42d2738c93110462a222e9c5d31e0136ee73885d326a536566ca917c802f143c7608dbb1e6a1724259865f161a005c33789bd0be24732760cdbb0016143c2948df09b77143c2598ec1002e19bc3218dbb114919962bb85f924f1143e33285251cca14f4012850e9d9703140574c719f7a3bfa332c66f223e33542f78a610cde199488f8cd50bde13dc63885c9149d31c633786430cc61f5c88f8cd50bda18c463846658cca19bc88f8eca977f0f7492346658c863b4c33287df0f421f843a8866f1ad238fc8e285ef14c2074c92b88231bea14c45df8a6a9da7458c3378643238a17bc51f44d78cfa135a765d01519a93b1e68882ac9d83190c7568a44964f19bc5934ebf8cde18c47d74eb7a54e457a757c64320953ab685e8ea987ba3d3a753c5c9124d3a964118a769d43248c27689249d330bf485e4153a2de054c12d4e938bda287a51bc579146d3a3e3eb87a705fa234a743c52d21693a1600586aa9d07002c4044e7d92a2168a73cc741049139d61198a469ce709446794427884e173a100c0c704020a92737c51d239939b633791cc9cd725ec10889bc9cd31bfc8be4e6787ba478259fcb3f1501397e2278b6098e331c45314e5b9f4e0d6a593c5f10fdd218e7b18863164d2bc62bc8af080ff197c03f421989da08620d4c60f0351003e1af800e944714a451149cb81ee272a590c09116412dfe1a68b7e8e630acc3984e4b8cde407a160c63305810aee32482ba9c77018487b4e378a3a3b8234bc64f0d2d02ee29180ba88df0f842374e3386c24afa0ebc66f03ad06a633981a8858b0694162448f8a52123a68fc0eb273d31de15890ec973303dc8dc4a9da44231da4b5c2511731235628f88d486af3e0c4b5426d86ae09b24f7c9ef153a13dc4ff495d89e213f44ae49d58a3a27521cac397072a347a717c395117d36464c184ed130135e650e84ed143533ce159923a972329e42768a6e970f06142894af786c22bdc8f44ac3804a144255ccd911af233cc76049eb8a422ae22aac3970aa923a632188e892af2e1c2768b90902f27ac4ab450f8a1e205c2864abf8a3a148c55f49d98a42147456149a98a4614744d446c989361b224ebce2f13ae) (ReplayFast.packedGroup 6 0x8120ffcdfd03fe244410285bb0c720bbc320911f0c62325445287d7195613dc4c841ff922237f419d8dfd223e24440ff86310cce1f5c3ee876d12da265e92c83149323447c8fb8a3112bb149c47649119bfa257448885f706cd25b60768b89177d257633387dd0eda07fc80a80ed171232bc1ee895d248e26fa4aec5bb0bee299450c82331ea20a4c6d74911937e13dc4e241ff840a37f42dd89911352260c4e9897d09ee22ec0ff898d08fe25e2482c70312fd20a61b08df08dc715ec98c8bd30976354c63146a7917647342dcc671132d11fe1c18e9a8843372c452436794c213dc52742ef94ae13dc53d4205840a0bbc005801701da18e433f847f22410cde2dc842085df081400b80ed0af618e432f931b06ce1a9c5c485c90656002c35f839f0506101c2149081066e39541778f691f2601146da894f1fda3b1c6968ee1086633cc7e64367802e03b410286390cbe0d9c00586a708520cac33f912122e614248ff46a79ad20812232c67d05590d9e22380ec867732ac6b091cc837f06fc06e42058b760812175c2eb0dc5081600b80ed13ce005c2bd80ed0b92253c5c4865f06562f4c31c86a7040a37a48408829067636b4600852506c62bf4232433b8cbe2d4c4e988bb133613c44d842058d4e005c07685c91712197c1958bd307ea24148b0895d1bfa244410288c925d23482102c017040a1a9c8b0802d10de051400b895d15b215ec07683f51bfa198c3ea90250b92241448885270dc602f4298836716da0cea488c65f1352266c45d84f7136d241600b80ed08060fd42e48b890cbe0cac5e986310ce637f48b0895d15b2198c3eb896d0066232408092e903ca030c482891092db005c102801701da45844ae8ad913a600b443781450cc61f5481285270cea0fd42e4857b0dc602f4298833b06cf0d9c855433b802e03b440389ab0676289a4aec0170af617244a788288d4f197c00b85c901da0f744b68de921024c6c56c86610fae1f843c187510d4e27445738e3f049637544ae4ae7865603b45e98639180214941b1846500a22b9a4e8cb5304962742353c65f002e03b4195896d1bd217248408b8913a61a9c57ec0511a412bae0e9869093a7274c4bf4ae797123482232c4651a9e2aa61a5851293a717dc4b3496d8cbe005c5e980ed07ea100c98d832b12da34f44e9496d8cbe005c5e9857b01da0fd4201931b1bfa149c19585c915521b8c6f2808903ca23fe798896d11fd2aa632f8aa881e73ec4079817695530cac4e94aa78c1e3412551cd990f8d280e2918ffa93a70e7c00b80ed100e37247f889d306ce028c535433795520cda371cb890dc504a6203812892bb2c945018e151705252e4ae8b4909ea252a4f3c479224125b669a8f7104a63f52262c5f30bea25b2117c37322ba1f5439487d70e6a0e84666849b0c7e174490b82df26a60bdc12e822f1d8a39042fb8b6e86cf274c26285f7154d0cee33880170ba2190c16f8663114a1f5c3ea87e10e6a1ca43a883671c320ce419d82f721f21b4c8968ae7245e279a1b3c9d306ce279e2fb8b1e9357265c5758aa315fa279c16785f701462f3c66a497392e617dc4d54ee1a5ba3da276cc4bb01b9355e6ab862e920b079469088ff120a3cc276bcfd726b13b4e25b85ce9d6340248978ae69a1f2064687824d1a49116e22d80dc9d5f0a5c945922e9acb35947164dbf83f636fa5bcceb116f13a563248233230e331a681d1f51a05386632182df243937be06382c71b1612241544dcf849a0bda329c6531dda373c8364bbd842239c21c6c3e917790e2e74d838b071a2aaa101c247165a080c2f24dcf8a0a1a326e0c9e10781366e06c8188922b24548ed4d8197020fa45b54b3d916e2cf26bac6331d292dce5b98032993336046f7800084df09bc1524c879b36370464c8daf1aea321c6e74dc794e638625bac571219527f64fe8b7495bf00ac97384b10815119601984650a891a9e56f809b0d4e371c0194e938c2239c22d5c5730b55394e2f9867699db46c46f94b7596ea17dc5074b858c664dfa59dcf370e961cd4676924a966714c488d4adb96660db456d4ae1851605246464aa7a622131254cd1771676394a262c4c506e60db457044c595320da455343db8c520f6a22fc6f31f7227dc3d584c4847b161c11e845e9677161c2f148258c8e1a1c41287fa926f4ddc9ba893693e719b492f46138c262cec2fb89f296e711941ed4b658932106245bc8b716ca2e12566c53d01792aa657284f115372b34554836906da2a6a5b2c3e107ca2dca45bc3e307ca2d92428c85104be22da595c1cd03962caa4b1c5731ce124ee4b181d3127539c63198f889ca710ac8bb80db040d04a66a781289c1f00bc293846514b1368e5118529242200ca22fc45f0bd52df66d184e696d32df41f08b6896bf0f8c1f28b5e936b26d42724e0d818a0e9a642cfbd1d8a45da55ccab9190937e61e790689b6b16047ba4c7191be32142188d81000231c40c68df8994745dc8904c719c1a10c47074bfb994609346524917a53228042798916936b0364882490d805e102a482c9b5121a13dc4824bc195e2168a4dac4fd09f226d24d2c57f0b45266e4cd89a32622269255cc743049e2ae25c9c52320992e26596924a96c314bc2464af38a5641b24b8cf9b02a23a4241bc83712e12ba6687842f1a192b7e2f285e7013a)) (q (ReplayFast.packedGroup 6 0xe443be8765131a2a440d48a6b139e27f4318852320b246249488475151d1d963be87cf0eca45743eb87a712e625fc754889e92e745743eb866d17251d964e085f30ec91f3e3e7877c929f29941f48a708efb0e445448391138e18fc336877d2222229247fca7714d6086454048c199ea10c47b6489187d21662403c4f111811f3e3558ff711751df62fb8a628ecb22ec371c52313811aae2fa85f313811a9e2fa89c08d430e041bf8aaa8d3b2d7c5b444c5898a25ca33ec099013a144225fc8bb151110a62f985f7138d0e462dd80a685df2a14175c54d1de507d65e980ed168204a20bbc5c9054a026c0bb40a783ea029c2e4881d02ee3d3a11fc631047e1f5c330860f248108fe3c18aa2814f08fc0fa865f097e029c34e86a0814f12fc17782eb047e029c0fa865f0efa198c3f087510d4204ec35583650b92002c5868af1075e168c0e384291d8e05d2175c2ef014e07d432f857b0b92253c742935d0cf908fe17582ef001607d432e86390dc608fc2a68ef31a060a9211fc0a705d612fc0f28de905de002c3718d7d0cbe0ccc08f81f50cba0e446748365047e396479887cf074a17e403744bf9d0a0bba1c8c00b055a12fc2d183910d4d12fe0058d7d097e0022371c0a70c72197c600867c8d57002c6be873f120e18b410082ad1e4a168a353c63911c512fe95e82a48723080479242ef897e0bac1c8865f05de1a862e4894885df38fc80a82ee897f0e4431c80a7180214f4732802506c50bae2e480a703ea04ec17585a3085240ec81f81750da244fa1c8c0a70cbe0e4425f867d83ca03b42e492e90666252447f44bf8af617244a7935d03e90e4605384bf0cfa07d41c783910af62f4c98c8ed8897f029c0fa865f097e15ec19988b123f619f225fc0a7097e19f61b186aa897f15ec0fa82e511621cfa203c8191a1e33ea053c5c9014d05de1fa8b370253100c1fa881e814f05dc09481f5080e16ec053440782ee04a40fa8407202e37ca203c2e5080e28dc37141bb86c230020bbc65f037605dc6d6440785ca0d741be91d70c52351a1e2c3210d410c2620389a4837716ec0dd812903ea0f14053c0a7097e19f41b082a50ee20c244d292bc8cfb0c841b082ad0dee38cc4a889a4897f0d8412584be814f18e45798361055a029c3148e7c878b07d40dd86a70eca201c37b83c50cfa0b62403c1f5037612fc3b2c1f50376149c49e46e38642149c16c46a783ea0e2409486a70c7207d419086e3160e405488f91cc85b3134c9aa82d88def41ac38046e386ba0df450583c1036706cc55f46a783ea0c840dd84bf904e4d5c16cc1331685086e1be92bc837705dc09481f50376086c1b082a50d4e12fc16c46a786420b666f48e3313c20a0210dc1f5025205dc0dd82d9043612fe6f492bb0c5a0ba42d18b0f027640ec0bc42d983ea0c8410dc1291bd209fc1d48c2f023e16346d293910002389c7238e51008207c415880e505b21c8c37b821a837719741ae84bf055a029e0dd835d1cae0df417286391afa33a418f8d57014e4c0498744bf8cba37141ae837d23ae0c849008dc104f50bae09d8af084970c848c5417782522d5c0fa412983ea2f4c076857b02520fd457a4129825212fc0fa865f0af603b42e49319129210a4190813b0e0205da094c5c903ea0bac2dd80ed210215ec0fa863911620e2412588ed0251092e0fa83890af603b445886a7210247541be81298252014412546a783ea0bac2dd80ed03ea0c84974857b11620e24353824b959e092a353c1f50af614e631c84c185ca238a25fc1f50af616ec2e4894f09d10c261b082ad11220f12175c57b01da18e441d889100ae48349878c8305fe0c2477d424b96a6274c353420d85be0cfa102c57b05d507fe12e924a83eb07fc0fa8a1b041a07fc10286390cbe092c1b085c9180236b2125c1ff03ea297c7fb85bb158e081432f89c30bee22ec53b824b05f7412c18a424b8b921b8c6d6420d841a07fc0fa8ff714be0c542f782ee841b16ec0ff81f51bd2091c10280ed1336201c4c08a7114be26ac4e141f583ea08342788fbe841b07d450c820d062a17bc0ff8abd05dd08362dd81f51442190450c81ff157a081407685c907ba266c50b89b909e217dc33087d70ef611da0fac5bb03fe37a412382050cbe190c12586630fae1f743ea87df0f061edc3d08765136e07d480a89b1062907d63948ff70b7637a412380ed0af617241ee90811336133426489d313ce186c30f84bf098208cc93c82fb0bc6492c6a7825d006a01440fa814502920cbc68441f58e520bdc98e86db0f3214ec29c89c110d24ca410681f48a7317dc29c89c48ecb190c12586630faa1ca43eb878303fe3fdc2dd8205135203b42e483dd0852266c4e989d109e21334264861f13ce08cc17d812702261d924f3c9c90bee29923b2c9e70bee1d9449049e7a7221d960ef876493a32c4452749a9849616ec0ff8de9048e081480a8315135226c641d85ef10662b3c4bf424b83fe3fdc32189b1136e19843eb878313a203b41ee824a93a307fc4d889b71fee0bba4dbc65f0b9236b24d8c2050c7217242928e6511da41b41ec8acc9357028c1198dae93530c542dd84f10b9225f452b82330e2a29748ae8ddb0995266e4a8883a93230d94987496d89e21322488c4ed1cdd0cee8fb8a2e83ff17240ff42ef9cda0c520ffc1ff04ce) (q (ReplayFast.packedGroup 6 0x34c1c8810b0bee3a0c4e340d38efa034c085839113d610a418a8b911cd91df6085839113d61a9c069842982160e444b940d38722027c085868f13d6034c2148549097e24c4371c79f075d10a60698391021627ac35340d38722027c085868f01a610a453c8931172237d433383650fc23a6c3a88a890d7e07b451940d38dc6073c06946e38d1e17dc0858391143e271c321800b0cc61f5c39a92f30ef9034e1c8810b023e36c404f865f01a6079443188f681a71b8c3478391021627ac06986a791761c5454440d38722042c2fb86a70d7e28cc49380d3039621963e48a888dc70e4408589eb023e36c404f865f065a2f9c43286e303ca218c704486599aa287a371c11f0722042c6d8809f0bee1a9c005865f065a2f9460046a78722042c4e3426f8d7e002c29391611e9e09949aa811704de353a347c09f0722042c522436780160d8a09ac12709c9042e1b381350496042c432911f11760bac53545498c621d2c3a68aa70f8d0d9e09a85ed12aa1aaa09ac135013e092c0858865147e29ac53081d31e520d941d78df50e9a0d9c3ec85c3203104d6085824b013e274a085c24b13ce042c09a863f1d5a0c5209ac8650216092c04f85490d1e1afc51f881d05ca14ac31d89c10d4e04d49aa85830dc51a9e8ae87e10ea224840e5916f12fd1a3e125810b0c76027c34786a710d6383c4548b4c8d4f027c12588e9147d1a3e1b18c008a93092c085852b0c76345c353410b849615240858a5f062a298433785ed1221042e51b85490496219404f8a3f11fe297c530865709da074c085868e946f152471f824b013e22ec2fa8a3713a745743f08751147e152e53081ed1459152612589e70a923fdc2a545499fee092c4e989e681a7195c2a48dc301a5274e12588bb0bea28dc4e94a85896e49da4e9c09f10ca092c51f81cf11d328b449081cb0f9120ae051882a913b1604557424ba63617cc12585231d520b02125c5f31fee22ec12582c090cb227443289d311d2027c00b8ff7223e286432186630faa1f843a889e71b7a0db4516922f146f1afc4e0486591d2219404f80170ac6183a432c8e914d6027c32f889d0656274c47480170c7e457445d87d70faa1f843558735204a1ca43a88a1906da3464780927d075e21a4432849b05a60b340e486bf0f4628b41cf871f20424be463b8f6893a723a404f8a3e91d3148c2f9889d05820f8c3b282111176027c00b865f06562d544748cd50ce2170c1018c290466274c4e448e9813e005c1c8933b0d7e284c33888a50b8623a24fec25d255122764bf85230be60b041ee83e91e9e2602307ca3f143229840e9930d06ca0db474d8a6a858318c416086110c1e22724f3c71514d5274e35f8a34936f0b9455849b18a860c524d5cdd5152648224d4c37d120d25ce59c8a6292bb249c27d8a7892ab1afc18a494f8c7619c44ae8a3a89d339948bb84e88dc722ec7a786e31cce22ae2918a64902b1a4c2b583c28fef15cc74a47cf8a4e3ada3c9c02f166d0ec628f83b08d930b0c36442ed85da2d1234acdc312a919f633e8ca68a1f07741e143ab886231aa04fc09f075620ec41a80f10aa5131641a84bb095a12dc6a98b4e8757027c1c483aa88eb097c51843ab813e0e441d58475223e1a5426289790a1e25da34ac3ab013e447c34a84750d561e4c10887648f2726e432188a50eca19c410889ba8d2b027c1c4869485f70bec3208a828d2b0eac04f8475072244d44e38a63143e28cc2fb850e88eb197c210c38319e20d742a98695065e07741e043ab8e2a027a19dc32106fa1dc2125c3e914ed027e04f8391151229ac23a852304962a0419d892f09f607343fb433b8a4617cc19d8a3b0d7e36ac1e285f30a46108219dc6310ce247dc73788a50fae13dc6e5923106622972125c09f14d6148c1c88a8908ea0cec18a824b125e22ac53b82fd128d0d366e58e9884970cec0ef836123d220ec987824b058e2dfc1a68e33074e0074765434d86c20e046a4433b94d60e44544833b125e22ac4cd8a768677077c1b091e910764c3c35f824b04d620cc1d380c5038209840ba4281818e38341e0422f8dae135204fc475045e099c19d915d0fba1f5c3d3834d013e0c54469831506c247a441d8de30bf2253c07885c3015e12f400e80db05020df49878771064241aa04fc34d0676447c8ae87d70dce479c4bf8a5f14c220ec04f883313520c844b98920869b0cec8ae87dd0fae1e9c1c8865f069a0c54469836123d220ec6f18b2d106617e44a785c31b5a2b3c1d5434da23e45743eb873523d21afc12e91e70f250cee1b088091076027c1b0833b04963fdc8ae87d70dce479c52f89210226205219dc83b106647a48ae87d70f4e0d841c8865f165a0cec18a88d3097602bc25b801d0756348419781df078238cc1638381069a352219dcff723d209748ae87d70e6a0e4435f833b0f2728649a98a2c867745743eb86310be60cec3c984b700fd08be23a822f04ce1f3a4cdc63b15e51f3e1c88a6314de147c4c2915d0fae1b9c4cd8a79262217bc18a883b013e20cc4d483211b621f3c49349a9907647a43b8920d1a4203bc46391fd0b624c624cdca6f0a3e45743eb86e706c220ec125809f1b62205640a819892e7044c3e7c1cd033508be1c88a6308ea0e444c28a1f26220e442f78315045e1df635f8a328ecb06a474988a488eb) (ReplayFast.packedGroup 6 0x2b366d8802901951926324864515b9274e2d08404929f3ad452e48e98c66253a11ac1cd04691e56570853b91d2371a13ac01d268900265058dc504ea0df41ae80090a0f35441e0400986ba371413b82e51dda274c9c58ac70446282c1be90a7066a0bc42f18625001219fc190935b212a141c08f809f17fa032c70f8e2b1c523ba43ca853a958f15ec2f1835d1be214245054a9395262a2255fc02917f9283e5cd8a0e8f9b071469942f78c8e0bdc95287cc950b2a143b84abd86e60f7a14dc37305352ad61b28618955f0d7413891e9151607f47f74aa785ca2c62551cc89191e0934645426d843e09b2548d17d12952a16197832b03ba4c3a539cd3d06b528de0778b66942716ec2e4917693ff18bc2ce8cc08e6307bc398824d270927f67358a4493ef01744f9c057055925ae2d3896a817f113c19f825d017d27ae30e89fd0c09279e26e81fa89b313640fd490382ae48e40a88dde8c03332c6b586011206055465c46019ad6180465049e5859e3aba305ce5d0c16055c0a58cc2854f2cb4153490d803624324f1cfb3055923ce4169090918323047b540a7a28a029a24bcf97092e3e72428c85111e527662b581e285730d943b841f383e60ae420e48df99320a8c21788de93ab347415649d3a3fa4ae41a949ab8afe08742d1499b9bf6362a4c8c2e91d45216e295885a9223082c0764377a29a0ddc488495f8bf217c44f9495d8aee392a2e9c5d30721255602e8032929f18d45374911a6c605f243fc63310fd23fe4fb861b1aed23de702885a8b7319b42dc445f8c660f9422f48e9800229cc1478e3c91b349ec48748ab87ca297a453c6330a3e0e32435c13f0fe5102647c840909a921963368e708c330b947f4461780aa3e822cbc587095d117e22f86170c32229c2cb4807a3ea0a9222dc5e504ea116c2f147f5928e0c523cfc0f5238d03ce07981788efb42dc297893c8dc70e6c57746a799822392205d20d03ba2bda015c0190056102c97346959f1a0c52349cea109ea13ec53643ab875631ca347c0311d1919ce111809e8cab11846f944c58bea2ef223ac521145d099659987f48497082c35f40298052005c1258265069b002c2f542658052005c12584610bd6179c1b1834b264d00a61258029098a14bc03fc63b20d900a61a680290bda19bc03f865508fe0d3426280290bda19bc03f824b04ca190c85b8a1d16aa13dc7374265805217b41a684c5049611d42978663217a1f5c1ee87bf19363c0c227826488eb19bc6b68475138919565408dcb1ad90d3638a84c5069a00a2262c4c5005217b43378b6319aa35e47378a1c805300a434783148a93197c2c685ce8053092c0148315098a152432a86948a9301fc5408dcb139e253c28e85f5114900a603f8029098a2d8c23f8a8114ee13b433387d70a92273c339904c8a932a0427689aa805301fc262802904962d8c2a486430d261a8625a85528d272a0451d89cf14ee13b44af4549937235e45098a1d0bea19c4737407fa2ba1f5c3d386a11c5a082c349824b0d4e45743eb87a70d4238b410585ed0d260d8412585490f7e16348f4883b09660974781844f0962122403f88d915ae45743ea90250dc618fc2868a590a6200b484c8e3306e6071c6168aff25623d5a371c9d911751a9e1b0883523d220ec13480a90952122433f86b10c4e4c3c01183548d43152418a4693898a092c2a4869323921a9c8ae87d70cda18cc5b187c68d2745743eb87d50cda18cc34986a10d4e2fdc3e389d51b7a14744ff46a78b1a2032350d15d0fae1cd433686330bea1fbc18a802114391a4e8ae87d70cda18cc34989e513c617b43f74693a2ba1f5c33686330bea1fbc518400f88c2332400745498a921a3e125860f86c217ae84a8625229d1526262915d0fae19b412586330a921f1c8ae87d70f4e2d8c8a791c916ea123a2a4c5f5049626e4294915d0fae1cd4993914f02fe18943e988ed13751316259824b8b1a092a097d189025e1e92214c2711c6d092e262824b0852183a262c24b085228fc00b8a190c86042c33187d70e6a1314762825d204228b44438222898b286432186630fae1e9c085820b14ca15cc2ca84b707ba293c1f28f4f14bd10a61258429223e2864321810b041606a433187d70f4e1cd48268e2d13820c542628ec51dda221c12e849d145a170c16f870113220ce2262c24b0852447c085820b0352286432186630fae41344e083610f4e38b418a873510d629942b98595098a29ac7eb82f3055228b412e826b05be0ce41b28ab50d2513162628a6510d628644bf9217145a1a8418144c5949e0f941338a5e885315242f5824b021613143eb85c30852293c7fb880714bd15262f58548898b197c8ae8a6b098a088a2f5c24b1432190c085820b0cbe17b435583150bd629947628887098a09745168a6b1bce198a2f5cc950ae61aac4cd8a5f0fae1e9c54285948a93042c1058dd311561d92214c26704450bee88f88a48217034c1c8810b14c50bbe227825d0bd509be1198a8281a7034c04f801702160e4488889730d4e29e418a866f05f635fc4ae84f706622952069c4290d1e034c085809f072224c489a88bb0a921b8c54440d38216027c1c8842912621a3c06985f7138e1afc519826f05de2192137c39102161afc519809f1262287c79c826f12b910a638a84290722042c88884be8853)))) (q (q (ReplayFast.packedGroup 6 0x11f42858f9d10660146684807b01d23e2a01fc0411c620a1c227803f05aa067c7ce403f807e110c05e403f808200fc08e8f94807f3e5c7cd844d00a23a440208e31038e03e46128c29079210bc158803f1ebe12647cf40519f36010471880f9006e059404280511f2a13547b0403f898e00fc3af87630eae1e2c1f584ff0a3611b484e42b1933a419498240bd984e00dc05e847907aa128c8349177033e0ac427242d59a12038403d42b19f3a01047188f9b1f2a131c47c84b30b8216ec4a48937221e00a45a38b81086a156c68481651e29067e0208e310a16067a05ec3d5094641a48bb8fbd097a160464292430a7a14943178351017908a601b8c27088211f425184bd1802002c617407b9f323e6c0208e311a1200e407c8037093a08a415884bd085a01ec356875d088e00dc7cd8f95260a0c5c7cb42b1893a0104718803901f200dc613847d08f611e46d48f95086a01ec356819303221cf487f8f151dbe26740118de11d220abc1d483b71d3e3e4c19a81b106f21a0c7cf42299a1203442ab8f9b008238c401c80f91f2a10d4263844a81a334241148f4b01f200dc2598f8b1a423e7c07482b701a21ad439390fd05ae36a414189ac8453111c02080370b4212b4259822909a61012114c485097a14ac20241d187a2324a0b0c03703a104761e880510892336a052c43d00830ac4020822922fa0294748810105623e547cd811d1a1210d40b04229814a3a441588f951f3601042ab80f90d661e2c8be811d1a1210d428182b1014a3a44020917d02022394082c4b3021502960528f97184e08a4017810504c3127c386422985623e547cd803704c210b421a822884c3049c158804104c23b7c23882d51a12013472142d59e2a01c40bd82d488e3098476f8f9b0082155c07c803721f21b6c831878d0d6613fc26181610bd234220b0c0f902c1098603182611f3a06bc23882b11e9e047c0b58d09014a3e5c01b849f0046048c15780410aae014c6d4808f01c21b1c24d8f9e88e33e6c09380a51f2e0ac47ca80410aae03e401b8f1508e234240bd81030d661e2c27f84c3023d098609380a51f2e0ac4020803722fa047c130817b08e301343f542618ad60102081c03d1775029602080a5056245f2052c0a509660102052c0a51f3200dc1308da905623e542358f9b085e27ea052c03704c236a4208804108e23a4408180a5092d11c67cd82b11f2a10bc02080f9023a34244cf86ad0eba4c147ce80a58ad6029478a41039f360ac47ca842f0082155c07c80830ec6418c3c590f90a063b7c085810311c90ac61588f971f3640ec6848433207634244a88da900b603e44cf86ad0d6643fc3c584710986048c080810309b23a42238cf9b0082155c07c84fe85630104259903f00b61b620a3cf9f056e3e2a020c147006e010423e826080830ac4684844d00810ac61588da8882f3e2c7cf82b721f90ac61588f95008211047cb83c9085a03e44cf86ad0eba2d947cf41479f32010421680f9006e11042268f971a12051c6d4826108d227ea1e3c46908d620cc6d442b1888e01060208df71b5a3e6a114cb311a11041e08385ce82c3267c99c8da881c73ec40bd40419e9e111c0208037111e3e5c7cd805b01f249b43a08d5b1f3234546d4830d010e3422020c037184e11a462b80411f2e127c478848707ee016c1fe8da920d22b5c0058229010e037e7a580f91a123e2c690805f851e0cda020c8f11f3603e424384791b523e6402083c702c240d2020c4791f321244243805f1b52105c0338f9b08d200dc4fd8041086611c468440419e2a3a440d080e301f200dc08b817b0daa3d2c7c58041109a0a3c35e86b920fa444c68f82b121f23e4c06f8f8689b343e476f44179f3603e4478848707ee11e46d48f9920ce0f1e684830d8866051e1e684912492267a07cc037028a03e478a81471a1225c40da81e3028e34244b88f9b02ae38c40a281010ab9051e2268145061903e60a2803701f234241e38e91028e105c71843c781f2342401b8f9b02aa1f2c718430d806e022a16ac11b00a606346d4428783263c520cfc1911dbd041e2d08d2081f305647cd40dfa3c63b7a052c18d0a163b7a01bcf9f1f3603e47ca8f8b056e03d4684806101e236a401b808f01ee3c5406f843517761ab40528f9d093606943d140a581ea03c46d480f71e2a03e47ca8d09006e10d45dd80a5031a3b7a052c6af0d761ab407c8f951f160adc07a8d0900c203c46d48037011e03dc78a80df05aa347c3d18f9303423a4408380a508d6067a052c0a5050e478c7c342d5892a067e2858f9881f33e2c15b80f51a1201840788da9006e023c07b8f1501be309c07c8f9709323e6c2198bbb0d5a1ad43ae8d1f0f461c9c7c981a5033e06847ce8edf1d220c347a5828f0392348416a430d820e03d407b80c1078e365c32e830d13ce35621e3c1070182137420c83c7111510f60c98e3081f310f41e7903f1f160adc07a8d0901e236a401b808f01ee3c546138f9b02b22bf426d8e9101f212547cc84790a163b7c0c585bb232238c207cc1a1079e037c0608e3b03d6348407c84d912a92bf607a8d0901ee3c547cd8f8b056e01840788da9011e037c7ce855b093606943634685843e355a2ecc5170cea17643424af5992e2942579c149066d2b9e57786fd15c309a41544add8cda440a435c86b119d) (q (ReplayFast.packedGroup 6 0x144c73b8345015201e411d84b503ce061c1308319064a450c437860122c22d8c139826900de3e34431427391b2249a134cf0d1c023c1c78885d722c90986185866a845325bc0e989fc841f1ac456a42098cfe189c1a9419f8032207456f41798cf6189c1ac407980f21184012854f033e0d741a183470cf601e42308179004a02a4387845d0136082413984b108fa11e43688261153e18bc2c585c104524b4c195820f04c701344394229953e00cc485820f05da2642107c01706562ff469088c11345082604d8aee833f14a403c8461015205e433f80250c4e4744139809b1b722bba0bcc50b004901e62948079155219fa03cc09b015214a431d86370c4a2e1c797850d030e0d3c0bc848d096612c425484b515de4cfc036845b055e173c03c8efd006a436203cc5310c4a188c31386370b9e40ec77e84db063e4a545f0819f17be2ff44b780170a320ea403c419f8c6e18ec0cf41799e5e0d3c0c385290a1a2e1c31386370c76026c054914d267212cc25884a9096a3e84577806d006a0abc0bc81e703c60ea49268145252a2f8403c819f9822313455f893682f319ec1e086250c46189c31b863b0b9e3bf426d831f02ea2b3499b40a9833e14a41af867f1be2217c0078ad7170e05e473b80a904d22bba054c6250c4e0d7c42f853105522c640548365096612c42548aef152e1ac41ca8d5f059208242d28efd0656136c5f88c43002a300c62e8c3905a23182104cdad16c6005c546864924ba16cc5ce8b9f17162d742f6886683e30c4c14641a3966a074c5ca419f82f20d7c294850b08b219fc1af86271b723e141ac84b51a6505e60078ea482cb1fb43748ece81ab044c50d40bf8412064c0c580bf01a905860bf83651f55051e0298f468263174408e86950016236208ec51d09662492022c80f008a0e643718f28808b04744968029124e16ec0228929123223ec1978233002a092441680c701ae0f0c40a81e2808b04744968029124e16ec4948919065a005c2e48ca3171223ec1198044823b246440785c1125223ec4798233002a0ca484884b50952354a08ac2330029040e268892281fb0c5477588fa81f70d941b683691232186448d40f99bb202dc2ed83651236097455340e7998e23ea06fc5c7124d03462968e76817b34c469b40b98456278a05bc369074102962228ce080f70b3c1b691ee80971704479404799a23b441288ed4808317c412f82df053500de70e8e4904a632a200ac00508820112002c0151a1200dc7ca8005086a3e6a002c0371f2a005402280051e2a00fc7cc80411c6203e47cd84d5098e25040bc84df008e11ac6d484690cd62d1c51b80d2808f010401b8e311f2a3e6c2638015007e3e640238f9d09260f2c684803901f9011e01b8f95002a342402280411c6203e426d81791f3613542638435128100de00a8045006e011c0688c3a808f00dc02293831b52127c0028f15008211a4023848101be005681d8014808f23e44138700802b001478a803f002a3a44732904e802b3e6c7ca8045088600dc8e38f4b00f6010471880fb00c6131c01f8f990796011c04a80f9014a012c00a40a5807e3e641e5846b008238c42638047014a0fb407d80f9041e04543678727082d02960208e3101f6131c02380f90eb6012e3668114808b011401f8e64808b001478a8045007e3e647cb83cd008238c407c8037209e342401c8f9b061a10cc6d4827d017225443b187571f2a1e2c97f84c708d214045b380d2808b012c01f8f991f2e011436987731341020e1a792bc808b00fc7cc8f971d22012c05b827d085a0f342488083008238c407d8067000a3c5404a80f9006e0efc1bd90f927020bc47ce8edf1f26471c7a58045014a114c3ba869b03e23e1c46385511ec9029601f8c270ba2029205bc0411c6203ec01f8f99079a124407c8c270ebe1d8c3b9906308a60efc1bd90f9270217441788f9d1dbe3e4c052c40d1eca0d3c3458d0281073a447cb803f1f32010471880f91a1200e404180a504f9020e6848f9708663e6a025c0411c623a4401f8f991f2e124407c846900963e542358da9106634242ea8047010602963b1876720c61adc05b8698809711a47cb80051e2a00dc4a88da90096342422484e300a315ac91b404b807e3e6407c830d1f3500167cd803f1f3200140288f95012a124c0d28147017a34241e582c50f221dcc1e38450800b00fc7cc8005092a3e7a002cf9f009600144a88f94800b00147c982c303463e6c01f8f99012a010471884c7017a34240c98da901ce029401f8f9907960104718804701fb0fac3aa875308a1039e2168d10817b018421a80e7218e040a002cf9b1f3a00fc7cc8037038a12846998f8700a23e541e580051a1210d408186ad0ea634ac7cf40059f3e01447ce81c5006e1284699803f1f323e1c2eb8f95008238c47c586a31e96467c0c987171b521de400280a588d220ca028c0411c62254402840859a5e347c38f407b9a2236a2028c1931b51012e0528da8807f00fc6d48051009600dc23e80ae80a301ec7ce844f00a101ee01f8da908fa00fc6d480370166010471880851f2a011c03d8edf01fa024401f8da9006e0a0c05e801f0096015492d8d091e961744030818b1e2a04c4157826b1f0e07c413187110d360f241148f96817b00fc6d48037015d021601f81611b5101ee01f8da9089e) (ReplayFast.packedGroup 6 0x2494349823b123e0f8444d8131121e0c5481187d70fbe1cd43bd87830f422ffc26684c91236187c05f40fb81fa248411d80fa81fb0a1c4968147008903ee23480fb124a004c2958927017a1a5c49640fb925e03f448f846901f6249c0ff85c7125907fe48f846901f6249c318865f0c7e0e44131820b062a43ec23480fb124e19b4120890f03fe01f20a3c0bd124e0ff40a34263925a247c13180bd124e004c49286310ba243bc3eb87df164e1e844878241008a2482120cb1504ce2472098c92d017a249c0098923124a19b42e88045124217bc1d84045862a04c44938045125e03f4496863f0cc21f743ea87b7204a18fc2dd892911f615dc2fc84cb1fa208cc2d48531123210444214131817a24b4098811d8a5239da081c0bd125a090407e823b123e19b42948573017a24b431b867f0016243c2fa811d1aee219c1ee810281fb08ec48f8263125a171c493826909de03f4143c52f07a509a6259823b123e098c49685c11252171c49080e70a561a5a131c0bd09ee249c00989248477173449680bd1d4d03f649280fb9242146c2c6866d01fa03e649380bd0b8224b2073c927017a24b42e6891f1246147c53e40bd8cbe039c32f80fb017a24bc11d865f01f602f4497890f0bea163402280f904e61d9207dc0fb263624ba07dc263123a03ec666853122361cdc490426380520e24497836104ce17ac49189210a3e479a0a3c8b309aa051c99340f99242146c49285630a7e192c07c40fd900a24a207cc92d01cf03e449780e712521c5449280fd0fae199c27b8e81123d03f607e8ebf062903f628e8715124903e649680e712520c542f6866f0c7e2f241ee85c3123e0f94491917d1ada2492073c3150aea17b4496802901ce247464a87d70faa1efc81280fd125e02f42fc80f881fb0c542ba85ed0c8240c410580450215039e496802901ce0e2449740e7925a32543eb87bf062a15d42f686412062082c05e85f91bba176a05ec92d0c7e243c07e892d017a24748ae87d70f4e243c13180e71251098e487858d005245743eb800912361be42c0865b229e248428f892308aa027a05ec3a9125a45743f087510faa409431f890f0bea247433688a504c6246c9278f37017a15644924263a2ba1f5c3368263000a2482131cb93121d0986004802884831704494423b871200a2009c4b30c7230040098e65001612b496642298bf2199498a8f008413072c37041f18be222ea0d3c3150bf22a520d1d0bf1a4d0626693903f0311067e002836283130f5c2d141738afa168a009c4b30025048e24c85a71021033629185f70d3d004e009857b0c723004921834b0bc9004e31c801306ce3002009c57b0026168c92586390a4a300492188290dda3cec6f540138b8e17242dd86390a4a13a429e80131802490c84083671bae062474581bd180d02f645d85170f92071c1b481a680f3082c085406f87fa0fdc2e7404b8cba4b4a01fc64512bd001629480030152088c01f85a1000900fe29480030152088c31c88ed22a216742dd85c70982005c64f807906562a3405e8233007d00de31c8f80800b185c246400380964544294804b0c7223b4001806f030e4db42dd80170b8e2a3419585c9096601e405e8233000a091c01b801d121502f600b8a24806f0cac12482471abe15fc8998b0f006e365c0b980ca80f3005c4c5406f8a52012c31c88ed0006005c2e485bb1586171c1958a8d00de02f4314857d26164adc00a8079131502f62dd85290c7223b400b8ac30b8e2a3419585c90b460fcc20092b7131601e4002812d049220b40668a7280f3093c5c6406f809614a431c88ed1586171c36880030a52012c31c88ed065601bc2e485bb0e8a349c00b8a8d1c22269412380bd04c6242a037c52908fa144a001c00305ca14a4025863911da12a425a806f25ce168c54b86290b8e4b4a037c2e50a52012c6f8919907e610049088f2f0696061c90a803280070b94294804b0b7602a4037850d0b8e16ec2948df10b9218e4259865d11c615f42cd92b7091a41dc8a684d709ce0c2c09d883715ea000a037d1fd0c72009428590cd071e07c2025c52900f208ec03780250a1605e447681230096067c17290cd06260e3c99e81f0833f00940cf86d108fa08220cfc179033e18ac326882d06b5067e2e0930a8097048c2948079047601bc012850b02f223b4054819f002e2ff402581a2824701e411d806f004a153405480790476048c294806f004a142c0bc88ed033e490c4fe8a930a6208a476481e7a67625da0d1c9fd152619b400b8bfd0a6212cc4b7822907a614742b088e90f3642748128d1913ad067e03c823b00de009428581a3033d048e03c823b00de009428581a30246067e866819f071e2bba091c1e7034614a403c823b00de009422e850b02f219fc476819f09622bbc36882cb06822a7c31782090b820f4c2c5908d003a048c3a142098656481c78541e788fa01ba0d1c079047601bc2a7802480df067c2948b8700dd067e294819e80df01e411d80a90a5212cc25a8aef00de08241ae81e71c5e0d7428983450346090416541a38b82005c1958bfd1e163da47aa8adb0345082603c823b0a5202a473b867f231e08241bf832b002e083e5fe8c1280df14a4289806f0c4e0d2433f406f8a5201e42588aef153e144c25a84a9041e173c31b8e77068a0b2c98584b30a52))) (q (ReplayFast.packedGroup 6 0x1dc40cfc38515dd063e0738a7f0176034c098c361005226a408140e781a604c42e085cd0176034c1b08145214e03f405c80e681fb327c09691e881cf02ec06985c10b9a294c4c18077214e29ec50e823301be039c98781450c6e0d84689867f09de14bc37b40e7877220b46708d1302aa053c65286c31979037e3b8882d0029034e06f8a7b01a6258406f8a7b022a02ec06f8a7b01a64c6c5408a61110e28c43388ec504ba18cc2f980e7143a03f49a940e781be29ec32d8a610be618cc05d80d301ce4c6c5408887146219c4762825d0b02290c55882dd255203f639d911f0ced039e53080df14f62d8c53685bb14f217cc1f485c10b8608fc53f40d381be29ec08a80fd01ce29fc069831481fb03f418a80bb01be29ec6b38a5316c629b422b811481cf037c07340fd81be170c53d40df8b4a290c05d828310ea4c6c540864501be29fc91887d70faa1f8439a90250e521d4407e8a1d002e3c0468c85d10bfa063c5188f3722da408497c81a501d607ca0c7c0bb002e2ffc0148a7881fb037c98d8a7f1502290c07e818f062a17e42f780b714c20014518418f8b4a037c98d8a7f24621f843a887d5204a2a043228a43033e0e848559055075a17f42ff80eb034a21d443c86c681fb02ec2d280df263629fc91887e10ea21f5c3df87350c622a043368a4301fa0c540cf81db14623cdc3e3820704ba063c19e420796c6492c53c82171ba60f74105848f0215076e05d8bff14f2092c6e940fd8aee17e42ed80b7074209745188365154d037e98d8a810b9a294c2e38a7901be0c542fc80fd03b6477c3fc87a71196234c41c8a6083b702ec6bd8b3e81fb294c5b1845714d9037e2e38a7901be260c2e68a532636290c0cf80fd16c629b41f28651008a13bc86d80770e3503f632890db01f9067e05d83650c322cfa07ec0bb075e1d2c3d388cb14c2002c0ed40df81fa29b4521931b150228741b685cd14a602ec32285a510ea21e42e38a79130615cc1f2822904660c540cf8a3101be2dec3f282bb059a0b4c17b8ffd0bfa1b1a0cfc6bf04e2082c3478fff193e165455087af1f4a1c2c3a48fa881fb1734529931b150219b405d85c714f2002c1e981db0a2e201453040fb85ba18ba06fc0fb148502ee0018a7f0b8e29e407e8a7b138a260c66387af0e1625bc2e68a5301763b0c022807704ae08cc8538a1c817702ec0018a7f0b8e29e407e8a7b138a260c66387af0e3a17d44b780df14860b3c14b825d0bcd02ee0018a7f0b8e29e407e8a7b138a260c66387af0e16088c4b785cd14a645dc0cf8a4301760b3c50e825504b62e3403b83251249067e07e800314fe17342e3898314a629e453d89c5040e067c662420781fa000c53f85cd22ee171c111896f130629ec1198a1d06462e320cfc07702633b0c49241158b7629e207ec0030b8229fa06fc00314fe037c073c5c114f5037e06f80030b8e29fa06fc31514f225bc06f8f8d047628c205dc9c513060b3c05d40df938a097c2c6800314fe260c4b78cc7199e35943d28a430bf21ca454080df0712287205dc58d138a260c4b78b4b198d000e4e2824114f6045453c85f501760c54073866f0c82374c452820b0006447a05dc0bb022a29e40148657138a17d41208a7b0c8221ec17583991e52081c3468a310736129433888a5042e037488f83dd01f9045605d887b02620454925847f0d4224541c84115826202ec120865f033e29ec92582eb025a28744c1832b0229067e098824114f619044e28a3106c619c40cf8a61223e17dc452419f8c721fc48904131848229ec32089c5062a19bc2f8813104c6229428b819f1be1098e09883150176090453d86410cbe27142e4826904c61f5c4a2866084d302ec32f83890841098e3df87350aee17c4518838916f6097c19f85dd02fe113c7974131938a0c542f8866f048229ec32082fa81772a04336824114f619044e280bb14f217d410b88a507ba2d8c88f8005091e039a05dc0bb22a204c205dca810cda271418a80bb0be208ec72742418b7629e401485bb14f227144c1896f048217d41c488bf14860d941c982cf13ca28c44fc89b0848316ec4b78983138a29e42fa865f150218fc8ae8eeb0fae0c5438c8ec5028e09749428a42847f36b411f40e7817618c44e28315146217c43378a790052195c1208677114a1cec30a80e684832d8c05d8a79062a15d44e28a3104be17c429382410f82397c2ee4241862a1ea475488d28177271418a8a3104be2a0405d863f16c6090453c91610cc62acc94487d68483271405d8b631e6a447a11dc005223d02ee18a85f111762a0203ec07d05de02ea098ca61138a2a0431f866d0c62341406641038712197c53d81ff150248c43eb87d5204a040c2fa85ed02622712081c7bf0cbe040c1ee81ff146218c48fb8b63091e176418a41ff94c217cc53f838926222a020a3ca7f07122a048ae87d714f23bb40a3822308c2027a0a3c5c30c1e099c5308a6d1b5a1c82098c60f0629040e53f8641020617d42f98bc9138a183c5304103842e29fa07ec0f11165034e530911f13da034a07dc7db146103e61af8ae081cf36cc96540dfa4ce0f7a05fc333063502f68998390808b4c6c49780bd0206249c05f9151008902fe08180de817b03ec4978921017a171c07c80e7125102f607d89231242147c9a7892f0cda24b405e89270026) (q (ReplayFast.packedGroup 6 0x2c31d81ff02aa0fec42f8c80832319746a385890b0e068c0c841ad820607340224191801618ec6c988c90321068e00d8f4e8323364c099888b154a046a06ac0cb1c1102fe09f82e9005a197405f91368037055400d4027965624ea00dc027005e006c565932d027e1974174863b09ce14bc82e82d8803718e4013801b027e197457880d482ab04fc32e843f09cd009e0168027005e232409f865d09ce10fc174890d16e21e4a0a8c2691315052e18a85f1137d050e2b984c4821309cc6d89391042208fa062cbe50cfd022620884368087010c2e68df70c9e0c9c85380890dde17040a84089821225446fb897d0c9e0c9c02290a702860224062898109e60a8c07b81a2818b302c06284e68287170481f41099bee25f4193804509aa260411f84f31cc20f94072c5c71309010e2e0804281ab4a8c08d40ad92560ab2044d2c509cd01760968301105a2c62021c5cd1bee0c9c8538043021e06b4044822b015a017426a83a515ea035411982cd054d01762d0805d132a088a056c08901e201545b380ad09123d32062c109040d02260a181ad0112031407240d581aa2462062cdf7064e3ecc56790a7018a002c077836b2602006c06880ae828737dc19380891f6606b4087814281cb37dc19380891f6606b408790a7159e03940a1c2630089039607280c5818a08da072cedd00360daa062c1550089022641d81ad021e37dc193814b018a0114131808b011249cc063801d04f237dc193814b035a483c1a787ff021e2ae2062c14b035a193c6fb8327214e18dc06280e506d6452c90740e58c6e429c6fb83270c9e06b40a580c506ba4b14087802d003600bc0448a9d07722ae2062c10f01ca0314016801b005e081c13c827f01124e4457a80db159e10ac31784070af610cc2178db1196a24fa062d2c506d6050c062808b1571052e0d68df7064e429c0c8814a840f00bc00d82c509a90646962810f008a081c00d8089159e055c02381911545081e1b58143018a022c161823681cb04246d380e51815052e087864f1bee0c9c10393911b4a0a2c0a58044840f1354273890909c906b60878df7064e429c0968301048e327c124801d005a00c406380d701b602240ac8143040e21649c887950089010e6fb8327214e010c479812d0602091c4168c9f04920074016827515aa031c06b808902860564103853b008a182c4dc89bb06e6273a0acc0ad00160a92021c64f1bee0c9c8538637008606b460584e7021205620d6d0a71bee0c9c32786ef0ffe09a20d1c64f1bee0c9c31b84e1077615a20acc9ff1815010e3278df7064e429c0a882d100850546099842b256e26d2021c64f0086429c6fb815102b200bc69341599bee0c9c853836b22964c3a0a8c3270c6e05440a1836b22960364215920f0de1054679d826881cb42bc0a1404382b213540a880651bee0c9c31b82d50c020ee43058269050e0ad41288cb3193a06b402180551dba28dc712852d09dd010e8bb8cb1195a0004072804308d6068c141907d092a32da16acdf7064e0112166cd270b8e1a3a0acc64f1bee0c9c8538637207a03642538159028613920acc4e502121a9465a41518c9e37dc19390a7059a1ffc02286ef194a38e40ac81511c06377c0da84e101ee2762166c2cd05a3022c04480c926f10b360228d27005e04cc6528e3902b20544701836b1bbd0b16558859b081105760e6815c85872b3c0aa826884c7098c56742bb855a013c49542b19982470a153c94315d210d42198fa485373d3c5b142978036007c146c46714b10a1e1438cbf1a510a1e5f98ac084c709a4481826302962fe2134cc0517f6094c1288e16808f011c66b824d19a5098e4818cbe814b029473d425f9c5a0c5212dc30721c5095e29683d284ab147c3e3424b8bda393a120c4f9129908fe089898084770f8c4554229800a2c1203dc64700f5081e64f82a683ff16042cb41958a4606520f9c5f71405076e002871280a303dc028419f8c660e320cac5f708ed063e2688948828f10b448b41318a3a065208ac01314a903f62d08b091075037e05d80d301ce29fc07e81451306040c50e8029065e29e42dd8a7b0466037a081c0e714fe034c08a813114f207fc0028102826317240738a7f022a29ec32080fd1306034c52984fd00ee19843ee87090eda04c41c48a81087610e42fc83dd0b4e0c544888256826302ec069836101fa051405c80e714fe294c27e898300ee352a08ac5bb01ce29fc0698389150245743eb87a70c7e02ec1b08a79028e07fc18a84b11c5a294c105902f10764e3c37e40fd924a039c53f80fd026200a408a41318176034c43d89890642170c3b8819f03b503f649280e714fe02ec06980fd0b9204c453c40fd924a063c4c180e714fe29ec0ed80d3005229e405d809f143a08cc06f80fd14a616840f9930f150a05b40b884d5062e36b44a141f381a6039c53f81db013e02ec53d898306c23f641b28a1d01ce29fc06980bb04ba07cc1c1827115020c542fc83a083e728c45bd8d7107bd076e0738a7f0176034c0ff8321013e102c53c920d0ee208742ce821b26321c020c7c0bb01a60d844928ad7031e29e431c80e71b5a29fc53d8641130621ec0ed8a1d01fa08cc33087d50e5207cc9878a8503b2154c7d18a8106e62b9c51841f386c20d941ef8a3107022b9a0edc0bb124a034c43d89890642) (ReplayFast.packedGroup 6 0x3c048c735011a0244049885d22a60af419e889919b2215a06ec0dd01f621041058719011a023c0498295059e208206ec18501b903ee07d80e70722076c03c40fb9132024439a808d0126454c0738391000a217206ec73500f2023404880931186076c00288ef22a622ba04ac77b01ce0254047846901ba21c428f80fb030e0e4442585f708e5061e38c820b030e210207dc0fb0e6a01e404680931102215c8108bff10b903ee39a8079011a024404988810c7215ec5ff885d22a6226419f865701f5061e04780931fe503763bd818710e101e606e81b300f223140cb87d70ef6085c0c388d0832f065c03c819901cd085e06e81b300f223142f980e7011a0ea400b809101261e9c39a821907ba085c2c888890ae2187432d833f136e22d210cd17d032f03740d98079118a039c04683a9002e098c470884f0432065a03cc1b301ba039c03c827883670374073808d0752005c18a8fdf0f821f643d4915d0cce234c1ee88f103661c5446b84f5039e206a0d9c09501262d8c71a4199a2ba1c5447a4197806e234206ec0e7011a037498d88f522ba1f5c37388eb00263f2447040dda636039c06e87c10fb2457433188ef0c82066206ec0e7011a0ea400b931b01ba222432d866f0c62024404a8093032e16ec47788c322ba17bc3eb85dd0e6a15c48a988af05ca2ac412a88cc832f039c98d80dd111216ec4778e4d011a0244049873522a6001445740dd81ce023404a80930c82177c33188ef0fae004c3738fc911cd023606e80e7032e023443080e722ba0e2444c40dd811a037407341998b7622220cbc029011a228c321866301cd03762dd8c951111023643087d7011a03741338881030b1c640478093108217d4673829881bb1efc4408fdf01ba06144384187812a023c2f99154830b039c01487350dce0244049885d0332148437c833d06420ae442040dd81ce098418a40db8f4e097a046c19701ce197c0d980db0842001407383911fae18e44768bff004a023459040258a0a0092046c35d055203e40738005072218e4476865f011a3d942848351030a061c1368a850d0a037407e842507b5036e06d8005224232bc31c88ed0b76284c2848091011e360c1ab8d8881b7039c31c88ed002608a41438005072241fc7f1920f01b617243804287812a023c0498db7091230ba114c3d9045106ce56380e7002606cc1068005072108361be8dc506ba3f8c1de8321040d06ce31c8a0b06fa0d74987833b0365065e42e87d7041a004c3eb873502061b9c048808f012614740cb833f067a073416e8365249a0112106c7350122024c42b820d10b909e6716840f1fbd039e15580e7108222542e38821011e0ad444492931101039e13c8899112a0a1c38a886101ce3f240e986e90e9e4034848427985560a9c13c866d112a0244049851d1f921b94375873322a60a8c16282cd05a20b0c45742d18b8e2252166c6331ca50b0e31b82c2858b18dc45682c384e242d47f7862d224a14242f342a380160a8a153c28701a6225414381aa84f30c54153828704f20244049885d22a6218213cc895012a024c13c42c18026037a15ac5c111290a9e15582a706be19b444a82b5118a148c73b85250a4e23844688fc90c6a1bac33b85f30b8e23aa15ac35f056a225473b852501cd0ad61af8895056a17bc2f685c711850ad644a809501260ad47ef85df111217149ad85bd1186295423788cc856b1f143758fc885570a1c43042a786be0a8e08e889483331484048808f03320a2e0898044850f010c44a42798e721f0c2ef85c1111109a657c8b1b03da2dda131c5f504c6084411782c107ba082c117810b11e236448e68671000a25e2131c5f50eca08be28e80de840f0dfc4f0920e834718ec4a48c5e83230e141c34177963a074c5b5415589c637e4272413f9b0a0a92056c9511651025e8bf82ac80af111c2e484d112ca002c11780ac806f00dc883863b019e197467e8037806e4d7404b843f00ad025e01b813b012e1974005863b09aa0aac1528b7d23ea232202bc057006e4d74067800b1db64cb43f483cf040d015e01b813b216e23c447c83ff04d100de01b80570a4e098a02bc0cf012e027432e800b0c76068c26a8d4707f60554155882f032100de00582a500160aac01b80971a8e16c431d8e0502ee027409f882f001605dc02b82ac827f197409f899101060c7a01bc0cf006e173a0bbc279012e351c067809d0c760a1c0bb905d0b1505de0bb80971a8e09e42c284ae850f05dc96f4279812e05dc32e863b16f909a600582ab012e197427388cf079e4adc31d801b0b05080602d822a82ef002c552878e819f149c0bb40c18182033c25e4177801637c201bc2011e9e025c0058d47006e167c0bb42018ca208042698263a6aa3d3c115c01b023508067a78097013a1974005863b099e351c77d81910b8a27dc20441918b1636fc4034129a41a0bfc98740979e9e064417382e90456025c01981290d1e0fc4172809d00160804057422b8016064417391ab0559064600589f6813b064417382e90456098c134809d00660f549ae811a84d3064431685e284c708ac02c8053165108ae1158d8704562ca402bc05709a908ae0c882e705d213543168d4f0bc5068e1f784d4832306446a385870af6162400584d5034604fc74e82ab040f27cc01941a3832213546a3857b0cba))))) (q (q (q (ReplayFast.packedGroup 6 0x95c52841158cea477c09791ef0ff609343da85aa81b7170403f40cd808601fe52d807f019a036c6558315022a092c5aa40db94b601fc0668cab0cea036c52a8029039e1f5c18a812117ee2942090ce8f039d036e00980cd9ac6296c03f80cd0c6232ac06d81cf0fae052c3e340db94b601fc6558a170c86052c45240cd819a02dc52a40cd80fe296c3188cab0052073c3ec8d6312021a7a03fc1af14aa296c01481af14b6033403f8b550c62073c3ec8cab01b61a7c0908a550be606f2090ca550be6296c0e787e10ea24c6c0908199000a184a090c0df14b6073c3f08751024228f40f68a2a8243296c0e787e105ca09c430c8e3706ca048c1328b0a81b7358c4df85170966048431d90b519d901fe52d81af019a295406d826904da145c03f8b6284db06bc52a8a5b0c62073c3ec8cab0d3e17cc0d785cf0b02453c527426994b606bc06689be81b7036c022832103be48344df40cd839e1f643eb8a550c6217d465580cd17ee293c52880050ca906be52d81af04d2004c0e787d70c6232ac06f870322a2293a134ca5b035e073c3f087512636004c4df80df14ba009451e81d303da172c55a8a2a835f06bc05b89be835f296c98d81af142e004c65585bb12fa3b042fb8a5d149e295c90b8005145506be141931b142e15ec0d780130b7625f451e8a5d1ac6295c45d921713a2472451541af817a082c50b85bb12fa06bc52b425f8c62265a122c4f104d9087e085820b039e1f5c3d3825f12e502ee18a80bb0ed226e210ec5f10629085e8438666822701140898a5e8147149c85f8f3b0146366c3e741afa4d645c464a410d835e085a05bd31b012302242e38025012216ec05b8c9f0219041e10f8a94816f087400980250b8e022408385c90b7600dc5b18e63016e277210fc64501be292c51c81a712b502de58392310fae1f843e3875101a60c5414a85ef04d229ac51f85f9016d0876048859d0c721304144408997fe4c6c0444123806e2c32044c1070026171c0449169004a0b042e48a4b14722a540e983691676159451280371b59022601285c7058216ec048821d048a174408385a10b3a087c2e492310fba1f543ef87e10eda40943d08751052a02241958ad9002a0a1c15182a709ee048c58a8a6a824713dc032836922da3cdc92785350d0e03ac1598251024610e2151c97722562632044d2310fc21d443ef87a10fba1db45e98639054628fc51e84f7006e2c8c5208b7307c20222151c2a3054f07b452e42a389ee2c540f68a6a852b28b45148aeb1455041e0488107052a167410e821f0c722c8c6d14295820e02442ce8538820f171c01280910b76327c1958015020e02442d08414850f0a1c4bd428997fe02442dd8c9f0b8e0094086c32b002a041e00b810c815b17243c94091812218e400586fd165102462e481070722171c0128013006e024409d80ad1781041e2e380250656004c2dd85c91cf2041c0cbcd111651041e2e483910b8e16ec0cb81071315065e2dd89ab048e171c012832b07220054086ca8d01fb262c1198a24804b172431c83610cfe425414a863906c219fc1518def06ca004c1338b63212a4c6c2e3926d01fa4834086828916fe00941a780df0a2a14c42b3883b0b3a18bc31e8dad25da48a454a410d8c720d8433f82a31bde4c6c41a857b17fe4acc1d38197043e043207ec3610c72425400982a30cfe03dc02880fd140a26ac89080830a290a8e2e483610c724254987877100260a6693680f700a230ec96d81e2832f20ec4a88196852b3b5c8f44289a57a439c18440bb862a27242f880bb062a19bc727931b151d02ee009851d01750a1e73a8a1482e70fd40b94279800a0352136c4f714d9073e13c8287246209e4136866722ba170c3348289039e252a146c3d526b90a2631d852b104e4d5c44e88f702650a1e13684b3050e15541364287a46209e638a826d8cce4c6c136803704f213dc05d4279a63609e4331864122ba0a1c98d827922ba16fc52e42878b922d6213cc26d006e199c331864122ba09e427b82870b8628441318b96850f295413189f484f32e3c1318a0884db199c331864122ba197c58985c312ad0216883881e8007000c04241238006048a12ac0030d91001e00180068457000c87241eb800607aa10cc0031dcd085e00190e0842b000c36541f9800647020edc0030ec106fe00190b881b7036c08241bd8966293a06dc549041605142c680db1d8a3bb40fc8223044e0a741358059101212ec6ad8c010a820a2457a81bd0a0e4cda06dc1452636036c3eb915d0cce252c54881b3904e4d5c115419993d227d44f881ed13bd065e4d580ed2579061e3368b02830b483446384b1133503ee11d841a81cf3cf45b040dd9a220aea06ac2230215028e85f8f3b0519025625081be8127004c11140918666047c0f2802701a9023e53480a3139902364f08cea801f17c42fd400381ce000c3eb86630c8222242dd800f01ce000c3eb808d0cc618448ae808f263623bc10a883e801f039c00187d7001e198c32088890cce457404888530e2a212427d84f710160cc44234091a636039c00187d7001e198c32088890cce457401b88d709e222f2007c0030fae039c84b88568007003c04887190dce039c04780931082000c00988810bea0a641058079800a042a001c08d01ce3f24001400f9ad2025406e886900f2) (ReplayFast.packedGroup 6 0xbc432f85a51da600a432186630fc21d4489586430cc61f843a887d50e520db41d085fd199a236c41183ad039607240039113136608cc94f82f505c60dea01ac0eb034a06fa016c3e91ae900ae015844d005a00ac42a803917be19ec0158d1100720ab401a86390c6e2ff4082937a805b01fc01a802b005a316c217903b18b100b601580f5007601fc016849f18b21a8c6218c130056089400a824d03de051431c86250c46189c33d86370c762b449c3932f17e213940b580ff165e31540e28d330bca0a9461c8017050a28341f28a00807700ac46e932e806b00ac07a844d0056022c6888c5f02e200d49158bd8806b00d40154039a72600aa01ac16f17dd00b601586390c764dca015c05b0072071401a806b005619e431c86250c4619ec31b84a1097212c469984e702f2179401683070d860cac1dc8297015e362c2a3867317fa1d0a016cbad1886188c035802b09ce00e4016842d011a318406d8014807300ec01686270c6e00e4025805e807300ec622802d18560acc5d780e904ae00ac21686390c760ea416d87232276224c6e68081007230540a282b117d100ee74d802b096e01ac311802d0c4e18dc01d831f25a64d7433d83c100b6070c01584b903c500ee31380350cf60d5403586230c6e03141e083bd065e059c273403580b6142c015812f006a012401681f70242016c04c806b085a12e42588095055e00ec61782832476052a01dc02d03ee01ac015842d01c200ec1888c491832048c5ea4035805600f4090802d085a18e433d829f0446151c141803500b201b47398be0825f111c015403b805a07dc015842d189630c460d8bd7056600ec091c28f2475048601e802b088e00ac035802d176a10b45d8812103ee06bc5dc412180d62ecc5d586390cf60a7c1118ba10a8e0a0c766846b00b21af45d1875925fe2eda036c1bd189900f602d8099005600b425c8095059600ac016806b085a188c273806d011a00f461b8c3f1842036e24c896a807b00ac223802d007a31a46258c7b18f230c4128934a811b01ac6398bed0d86316a01ec02b088e00b421683cd04fa1d7c3b387730d6e34ac6288c6f186a00f4449406d805a01ac5d98bb517522ee406d85d723e100b6046802b096212e402d84a100d619e431286230c4e19ec27381c300da35542f282c906a6170c123802d00623aec52c40c58c7218dc091408d8cf600ac2e191fd033e0a9425b806b0c46139c9ae830b18be0484097406b888200aa02fc32b18a900ae02d853d26f62edc02d86390c76017c253802b189a31ac2029227079e3ae426d846917b22b2c7ff8bf517de057c1368c1c8057313402f805b0cf218e433d863b00d611a401584b309b603148bb847d0b4a16dc5ec8c3304a21cc460e82230a8e0a0c02c83370c02051404640c580b6017c03584db17ea31fc15b84b508d203a431c863718f20f2c2e7849500b6129c2d285b70eee30cc2eb830f187a1f34632406b80fe016c298853d0c7218dc31d80c5116d017e03f86390c7601ac02f40c596c6085c34e405f880a017a035c07f00be18e431d890d0cf211e40028a5880b7188c02d84e080bf0eac21a843318cd016e0be805f271a01fc02d81470cf218e431d81930aae12cc2b78405033210d431184e500d603145f5419981d201843118c7f056e126c272816704b631940d886831ae607e20c9c17d028e4e340c9805b00be127c0cc86390c6e109a0ccc07f0c4618dc31d842b09ca16942db8199086a2524035816317d5066607480610c6e31ac6198c7f007a09546328307065e0cac0a283a9156d064e0be938d0cf218e431d8405090e40fc1e7846900562b2c7ff815f17be4dec5ec8bef126a064c1578b99181905f69c6807f0c7218ec626820f080a12cc9bd415f8b6e07da02fcc7d189e4e3403f81470c7218ec21a843318da31d42028487093e1204984846909662f6c60f81f700bd031631d8163023d016e9c6807f018a051c33c86390c6e18ec62f856f086a10cc0d18c5918b6016c0be40c5828e093c0628c430c7218ec62f815f00fe10d42198c5918b6101424f848108d212cc0cc93091826348402fc24100bd057e0da80f7096e07a40af932e818b092c06284b7165e03dc33d83bd0382078a125c6390c6e18ec03f80c5034612cc202826918bd031633c867b04964dc4062426d851e2bca134c43518b1051e31184e504d22edc5d5867b0c6e18ec0358ba3020249c48e18ba1055a2e941478a07028e12dc03f4269975a058c94a425798560944622424f8c461392125c16302be2cba0fbc1f704962e941288c0e8497094c60441f7975630441278c22833f18e433d81f7033d083e5d58435188d06f60358be28297052c62841af97622ecc5d28877174d052e6238c49182221dc61140e181d203845e6404982962ec40248ba4833f2a2c111419998b2121c5e8414b807a00ec60b412f8c7218dc111820e82472b9401489da824318e431d881704c6244a02dc05b2161036e5d38bb30b4e2ee2068c3691f8101fe03f80db14ad03362fc831480ff01fc0668a3c80ff01fc2e38a550246034406f812f149e17cc1d4863302464c6c0908cab033e37b45288037129d04be005811d00fd034603f81230b8e29540908cab001603444048a4f033e2942091c07f0b8e04846558a5512fa050c4df412180fe358c2918521149e)) (q (ReplayFast.packedGroup 6 0x155c5b1931b0b72260427691cd0c6243bc3eb87e10ea207b44bd802512ce02f42fb831522a225fa055c0291309027e06f802900262612037c5c9009d00a601481b7005201bc055820b01de297c0d481cf0fae03bc31885f301cd01be0e787d70f4e02ac105931b01de036c53581cf0fae027c055820b0f4e38b408180db02261cd4077831500de28b44f58595096e03ea037c06f026b0d7c0bc411381de28fa081c1cf0fae1e9c055820b013e03bc08980db147e03bc055820b039e1f5c3d3811301b64c6c53580ef0156082c0e787d70f4e044c06d8e2d00de1f8409a82e5020610a418a4135839e1f843a8854a8227073c3eb80ab0416044a055c0ef0215027e077809f00de0d840bc81cf0fae082c0558113822606a443f8a6c822703bc52f40ab841601bc1b0858d02260c848c580ab2419044e03780ef039e1f5c0e0807f038a0fa41b080ff008a044c27a85250cba040c0e6851902b614c409a41c58f4e16542cc85730be6170c53241c180de0d840e787d70f061e9c077809f041603fc28b823b0b2a070430d896c83831e9c2cc81bd8be6297a0dbc03700dd00361af8271001a2a2a077c0ef069a01ba0b5c48901fd03be98d80ef0052073c3eb87a7062a17b446983dd000a0a6c0b540ef82f2002c037c0ef0b1a01bc0de826280df06dc18a80ef04c2163433981c11386197c230848f1dda01ba0e0c0ef0b1a00a433981c5038219b40e787d70f062fdc0e3858f00fe13c498f826504e60d948a7832116a1071e2c680ef096219ca0e2c0ef0b1a00a433981cf0fae1e9c32f81c70ae216042ca8f59038a270a0e3c0ef0b1a453c33941c587ca12c403f41c1a636273c13180ef0b1a06f62598672836f00a40e787d70f4e4c6c2c68e2d152618fc0778029039e1f5c3d38e2d0416027c2f6866f1ada062e25980de82b326f40f689ce81df05642ab826301de26ec0ac855704c64c6c4e7802902b2155c13181cf0fc21d440f689bc82d718c43e388bb1f75056606f815901de0d8c0b541598052073c3eb87a70216082c0d481590be616641f482fd1fee41344e141598052042c10581a9039e1f5c3d3858d0d5646244e08a65209a196c22a8ff681df163413c40e79fee1f1a06dc5f3112102be353810a80af02ac2b5910f00ad02ae05580af00ae04ec32e8b63039e1f7c3d081c709ca14c40de855f01bd02ae02b813b0cba07040558aed02b2036c17280e701de0bcc0c5858b02bd036e98d80ab00ae02bc5b181cf0fc21d443ef87a10276071c467853101be036c5178a7703da29020acc05705ce05640fe815e82b3015c17380ab1abe2bb40e0800b027a2aec39f413d836e2752055c1c100ae0c840ee80ab003a0b9c56891fd2396056459440ab80ae0c840e0813b038a04f4005810b01560ab20e2c0570642071417492ba838b015c1e282271b46042a0e0c057038214c488741c1815e015c0e787df0f42071c0e0810304c62d8c06d89c283832d8c0e787df0f42040c06d8a6e83630a4c0cd40db89da157a057c0570cba00dc40e81b108aa1df4085405780ae077c01480ae80af036c0708057216e035206dc0e10052071c0e080db01be29bc50f84ed0c86198497e87dd0a621edc8008a830a624c6c5448985242e1994519831522362abc33941c38b86038206dc02901b5070601483a9015d06f6122883100fd06ee1f0807e8363149c0cc41af820a089a0d1c5b10b6a03a20cfc9cf131a289c5268d5d151d04fe11f88fa805700ac09f4199805623da0c9c02b0ca5062e0158b7c82fb00ac82e4179805630020b8c02b076905ae015902a82cf00ac8f5411180560442034c02b00d1057e01588e2829700ac6a6414780564a8a097c02b1c09048e01590b4824300ac4764105805607ea07fc02b0cfd03a6015862e81cf002c6c68a97120d02ee00e801f0b15028e015865d255a18ba027c0e10b76038402780b701464c6c03f8013048a18c456c86610fae1f743db80df062a02f45939085017502f65938966809f03848a880e101460e444e980e10722028c98d80910cbe02f4015917b009e16ec65190750df6004c03f883705321d04195912123b623b428488de817b492c07040a381c203a4051857b017a039c705917b0bc9039e2d084d48147038407480ff01460ff48a2910101cd028e07080e90722028c00b40ff802e038407484b50722028e015852711da028a074c0b701c300a401040db800e2ab2010c021015f001c50f408181d606fa010c07f005600a450f80af26362a244c2915d0fae1cd406d8673138e14b44768a330042020418a40db805606ea057c02b26362a248ae87d70f061cd433680df015e0d84133867f14de14a4531869107c239fc11c818b12e61f4c062caaf146502be98d8a89130a037c33686430ce608c44068081000a28ca040d21701022a0a04ac3f508063502046c4f900fd022e03385ac810345743eb87350a864d4a036c45f00fd01ae1f2807e80bf1ffc659405b80563a1a025cbd3168215ec2978cbb0fe5012602484f70b9201fa024c5f71ba900f610892c8807718cc2f982cd206635dc82d86a90c3a373a006c58904ee0032003c2f10052291498d800705e200a45444007800e0db417880170c86198c1d08ccd0faa1f843948751075a0adc24d836d0ba2208c0d280eb0c0600e63a38797042a086403282f4800f) (q (ReplayFast.packedGroup 6 0x4c2e480df1666074c4a292570f421d3c078d16f0045022604d80f100d217cc044800681e30d3404dc3150be217b404d802881df066449e40d9802e02dc00383151e8217b433786f30f5600140348d690fc600c2065c97502c237b200bc0d90196145c40e935722fa14f437f801710d608b2072c00b02f103662908030818b170437a844d01ea193c6fb816909cd02ee22686a3032d02be51f8a65143235744e0409781ca008a042c3e300fd020e08f81e510c636c47094079930a271c3c48a4480af03546ba402d9ad20d7c03c82a52636001403c8135010602dc02b8007005a17cc03440578cda00ba016cec501b6001c2b9820b1cc62d8c012808500ae00b452040859d8a036c2b9820b16c635d433b80af1fde18b471b4083826a0094105800506ca0c5405b80850176001c7318b63012e2354041409b816e001a041c09b14d9005607e801480f309c418a866f026a0d94012808300fe001405b80071e8202ec2ba8079012e0f8c6bb409b9bda290204bc0ef1f82015a041c4b10b86036c13880b71e82001c163809b04ba04d403c8083072e2aaa041c3150bda0156070895c804b0d840bc931b00aa0364012930f05321dc2012c055004a173c06280d906c203fc0418d8b246e281404b812f0435025e7b285148107099c012805501b202ac062840506c203c407b82a91076025c0418f211931031606c80550e8249b41b0802501fe031455785cf03263bb424e8d5b0ada4834190828081b301541b0802501fe11ec671802501b220ec105826716c61a5400340d986c205aa062c26700aa01fc1b08045129202e404e811f196601dc011405582060c5402a826b020e031498781b503723912062c0c51076040c18a84b900aa09ac08380d906c203fc41a8191030a337409e844d0dae05d419740c5818a20d41c54107906a2aaa062cd6902060c5402a8271014e12c41058025000e170c06d857306c203fc28b8069018a17cc6ba40558972040c18a836101fe20d401282a9054a362c02a848319821512081c4b10972040c41a855282070d8425c8d8b04ba12dc03c85c3004a001c0eb80db0ba20382003c007150d03f600380fc81f3001c083408f800e023a077c00702ed039e0038150804f001c01340e1800e069a06dc007151903560038bfc81a7001c42840cf800e4aaa065c007234d031600381388177001c5bc40af800e3602055c0071679029e0038afa813f001c4b4409d800e032a048c00726910216003925c80f3001c8b4406f800e225a034c00714d1015e0038b1c80a3001c525404f800e28e2024c007144900c60038a74805f001c54a4029800e2732011c0071315008617280e8802f00c4017867c800f008c00b8029000e073c3ef87a10042220c1a6810b19821a3c04e800b0cba29bc057817900d2037c2768049046a0112024c13b00ae05d2003c029000e00845334007800e00860118089002d001e00b8023004201240148a83143e001c90b80c48047008c010865f0b9e008c11184b10215008e00b802322a20e42011c02322a2005a011c01700de42fc01085c9194601fc2bd907500461bec18e865d02be0504172906f1086059c0288c70804701bc85f80170af62f4c883814a804300842dd81c2804316ec02780d5009e008400b80231d89013e25980218042258400b40218b76035498d80170042013c17281cf0fc21d442dd80291512291451989311e6d013e77685c3093a1c04094402382f20a740854021802e16040af4017804216ec00b8021019e005c02781cf0fbe1b7c0118021009201e42e480a70ba601fc087804502ba037a03cc017103a013c0108f3b217e021200bc017009f01bc0104017802e008401281cf0faa40943eb802316c64c6c3188dab062a01e402781f10f8e0cd418a90150b92288c74485bb139210ac7e88531108501e618a8dab21a6273a027c31501be00940e787d70c622c9c4dd820d00f1005e01180212636005c0e787e10ea2013c04f80d301220c542f881591375027e0028021016e4054027c0170046013c88f81cf04be1f5a027d31b002e073c3eb8631009e1f1c0028b06809f08bc011c0130043008406a80ab013e008c010931b216e013c07040ab813e008440688ba813f008c014851d013e39a489a409f8046365406f404f839e1f6401484230c62283c34f4023a636008c04f8521009d027e0148a6e809f00a425f4023804200a410e89c680434c6c01080291511008618a800b02f2037c8ae87d70e6a4c6c01486310a3a0084011809f09da35a4562804f1601027e00b836122ba1f7c3d080ff0a52042c4468361218637bc8738af68047147400588bb043e14a407f40218042008c04f836505ca0d7c48381a30e7d027e0108023000a042c172915d0faa409485585310cba057c0d7913f02fa02ea011d15d0fbe1e8402284fb0469008601480210962005c41a80290042197c08584ab09723f5c35880f9261e1dc4555802303b24b1a027cdbb23ed012698d898d015602dc336809f0c62012406d804f039e1f5c482896681b717240554049800a012205ec52702410126024804ba6362632024c0db009242dc02781cf0fc21d4404f897903da25ec06d8049216e013c0e787d70156027c3188025017a0c5411e804a8093027c28e80ab12fe4c6c4c680b70092259a06dc9790052261498d898d013e) (ReplayFast.packedGroup 6 0x36a00dc2df030e4b2c0bf81350629006698d802f0cda002401880891cc6005c37987ab0032006c2e185bb000e0354010401ba636036c07080db263600bc336801a8033022400b80091cc64c6c017866d0fce1ef43d8902500320d7400f8315004e008c06d919505ca1da40244027802e007c98d802f0cda02240048e630de61eac01480230b760c549b58006803f4c6c017866d0112002473180170de61eac0188029003e170c01185bb0122001c010c06b0b31007e98d802f0cda005c06d801b805a0544003401980a2002400ace630135002600c80210012006447883dd263600948e480890065002601b8019001235a400a8007004e007c00b931b000e006c05e80a6806f0064010c009000e18cc01040338032029c00b80090036001a00fc08500d1005600480191ad2027a004d1610012149c2d084d08013149c01380190012007c00985bb01b600cc2688037065600fc0aa8041018e092400a40419f6245ac0bd403f81922bb40714037804e16ec0c4801f016e3cd4293812102e616ec00484e3024a144c023925a80673cd4009801f004e0064004804511ba0cbc37b80c2803f007c0808527001200dc08c84d107ea00fc5e98205006500fe004801f006e149c020857f007d01062938009003e00dc26883f50232010404c8b5b09ba03d497d40418a4e002400f8037007e480426e915e807f13441fa801900de379201bc101258a442488280d704ea046c20180ed1cb618b42d1401f806e16ec00f4037801200dc005872500320464197836322120f0a00fc1010236006401b80090016036c0b1801f1712005200fd31b003e036a01bc5271be1007e18a8577003d009e2e485c30032036c6b4801701aa001c2b990b7013e4c6c432802e8043026c028401f862a0124014802f009e0384020401b81aa416a00cc52707a5002601f85c71e9e002400c803f221e0f14092832102763cd41fc840307ea03cc00f925b099e144a004c03f00120fe41fe801b018200fc32e80950b3603a200dc1b3001300dc32e803f0012006c2d1857909aa002401f80ad0235007e01f865d006e07d400dc1050441002601f85c926ae00fc201801d003200dc004801f0036014c26a401f807e100c01b801d0fa2135200dc403003a0114076827f0ffe008c03b8c8d0051006601f801b003a006400f840326ae2c5c010804d00b2015c01381e5080616ec1998f2b19ca06240898f2c8043006c01f840309a9006e01f801b228a209c010804500ae00dc00b81e5004e02d498d802900d2037c01785f7011a200c03e8050803700fc01b80d3003602fc2bc8f3b0b4502fe0698021017d034e08d80218042045c06c40218cba015c01f813b15e2008479a8037104e13546a381d1012a178c0698d8e81b34c6c01f805702762bc432e80e905ce0364037885a81b3015c01f813b15e21974010806f103e036407285e301f2036a02bc5c9007f149c01f4009878a3714004820704f500fe269803f09a21944100403f80ae00fc03780ee807f134c100917d00ae063c022803f2636029c00b8037000e00a4826879d046a037a02bc03f2636029c00384d309a2080419880db0ae60f7401b90b7013e005c02b403f89a604e401f917d0402443c0c0935c807f3d04269931b02b613449aa83ef00360804198910f01b614c401b801700de00a401787f3007e0c520adcf41011201bc06f80ef008a023400b931b01be00bc0e68802805b00b401181430051056606f8d9d006104f625b88130086004c012800701aa00a42fa84b3015616643d68781032a01a2078c02d01a9021e1d9837106de14cc0df407d811e074c5e240478b9215ec8a785c72636011c261807c808f171c01885c701b6054498d8a990af632ec2688159008e021c97490c309a605bc28780f0808f134409e8b89008e16840a0c819021e2b3a023c5c7027a2e2400a85c709a22e240a0832b01fe0eec7558155024a168411b818d008d05662bd84d10b8e036c0a8813d1532453c6578b8909a6005442a815b02b2134c19581711d5605b464385a1021e20620adcb890b422a8a0acc04525d20cbc03b8c9082a3171c98d80b70b9203c409085270a5201f62bd8e6302a203b4105802f005201a4018866d037601f20a8ce6307ba01a4014814b802e17dc017808f0cda21120a0c463224103c62e380f0827b171c01141398cba0082078c023263600b4014802f0cda02240378051059e03c400380130b76005c06f80db03a645bc3a5874d0f8e1cb43068e63253e01240fa865d020a42fc2d08b1706663102078d31b005a00a402882cf005e19b40448633042203c466380db1d8a097400b902c81e318cc017866d01121eac00b86f28137026c09c806901e200a400b931b002600bc003866d059a1c744158022827312cc078c0f10cda4c6c01741358a52118428840f1813600a406f81d301121fbc3a580f0826710b420c407f887201fa097c43b00fd04a6209807e822710c403f410f886601fa039c07300fd01d603a807e821710d403f407780ee01fa083c3e700fd040e279807e81fb10bc03f40f789d601fa07ac0b70451039632c818281b30a34099409ba63600b604d80d9005a0c0a04dc02f016e3d040128051009e039406f83690cda37b4044c089004a00a42fa80070bee01a48a8809a8113026c0288089005217d42fb800700d2)))) (q (q (ReplayFast.packedGroup 6 0x156c3cc8536806b0db42fc85fd0bfe19142c686330ae6022c03f803500c602a43a58609014500d62b9858d06da1914032803505f20b7c051c31512f200ac4b3406580ca028a03fc57306da1914119807f00c6028e0338bca80ff022c119836d01560bd409386330ae6028c171823306da17f42ff8645015a16b43dd87b90f6e1d443b787fd075a0ebc68c81eb0a6205340a78e4500fd02b6093841109c614c47649219039607aa055c6330ae6022c05182e305c208cc1b682f10bf217f42ff86450b4a1cac39786a90e5a1e9c3db88010e9a35bc68c83ad075e0b4c0d28215083a1d9c05581290456084c0838594815704cc2268447079216541298d0d025a346a051c6450cda1884395929e811715cc043836d0bfa17fc322861f011608cc94f82f70e5e14c43db93891add022e30f836d0c8a028c17c872f006a1edc032808a8147021c031812722b2028a015cfef06be09c4314802a81530ebc04083ac81473b2490c80818342020201ac6a90e5a20043a69099075e00d41d6400f8146003a02ec05d001d029e180800e811f0c2c00740018002003a03cc305001d013e183800e804f009c38a80450156029c141811f0152008400b8223009e008c4c681030cda14840e580791c4e0a441478ebc80f314840e580ae809f0a0c0108223002e011405580a7023e0b3c03b8e1b042229bc0e581030dba45ba013c0450156029c08f80a916c600b4010808f009e2f74013404f801e06b402740278506088c700916f004e25bc3a580790dce06c2047c0ad16c6023c5ee80af87661d2c8268984815b0a0c1118b6301520b3c0478bdd1c0225bc148828f02c902ae0228085014e047c02b801700ee040c02f40a7814e007c1d28021008a04fc16782831b62042466387af0ea21c2c0a940a78516021204fc02f0542014a04ac095013e029c69440a98c6a008a053c1131fc9028607b8ace813f03f40858d24812b348c7ee810f1fc10056004841f0b360052048c09100d6025200cc019015d01e600c807881070064041409d8032067a04dc019050d026600c8e6a812b00644ed4093803227f2048c0191535023e00c8998811b00644e5408980324aba000c3250001021e3278000810b0064520407d803228fa037c019074501b600c839e80d300640f040598032291a02bc01912f5015600c8a4480a70064526405180322852027c0190651013600c89bc80930064514404784de287a021c5a1178500fe00c803e8083005c07b403f8652003a01bc10300d604ba019c5f511fd00c6000866d0286171c50f402f80320e7494d402d80320792011c023005300a45b14023804600845374023804629b4014c001003206aa011c023263629da011c0190cda29040e980231302270c013d04d24c9008e3198023004e00a401685ed135d00b600c8a4103a624e44c740298032000401380230cda29040e98633135e19442f6813f01a2032c4c9402780320004011866d1482074c2ab8633004e286c01485ed01a217344a38a2f015203ea014c00100321734005865103ca047c05c895922ca00a2013c633120224e2011c023004e286c00080190b1a002c73b85cd0c9e29040e985570ca2079405c8529005e00b4138802a805f00643368633148206f4068402d823e011415f802980ee3282013c01900020a0c3368a4103a618cc2e68025134e02142f982cd108a3f0484e8751014221b404340258002002c08e4023803229040e986331d9224e42f98b3314bd00862e38000803f1704000401b818a000200cc0430001005e2e68000802b051c57140138026005469d810b2015005607e81131a7d004e8038d39021e400a007cdf70001001e2f98006800300240004007810a2e12000c007002a000408f8321004a003c5b18e6326360224017802900620124011866d17ee19dc395873b0032013c4509353157a007a000c015004a003c5b180071cc64c6c0448001002e0274014802f064219b4024803117ee19dc3fc873b00260064027401780020054012800f16c6001c731931b01120064010804f005e00a406f87ed0f8e19dc37487a10ff21cec294801300920c840228159026224cc849401394920dcc298801a80030054012800f16c6001c731931b011200640108001013a00a40178321009e012401191f70cee0dcc45082df0e561cec1ef801f0671000698d8015004a00840078b63000e398c04487ed0dd2023c06f819b0002073405880b5016641d4022801d018e0c8412180e6801f12dc2598013002a009411180d5027a02ac2028e2126c6023c6d04007802e00540128019001e00540128093001e00b4019820b004e16ec003402d8066398c00a80252636022406d803f006e00b201fc0db263600bc336800f041602244b18006806f00c400a802500524c6c0178e63011244842278d0708c21dfc03481bb03e500ce00a8025001e1724111402d862a033c02a400fa63600b45b1802f0cda00540128033004600a4003814301b6003c2e180268067003c01680df0062172407b8f70801f005401280d50b76036c98d802f0cda00b4018802916c6398c04486f30f8600cc01b9151062a033c007403781aa00a498d8069029617240dd4033802a009400c402da636004c0788015027a3874012811f09660ddc0478d9e804f00c40448dad00d9005600a805080430064053401f9362) (q (ReplayFast.packedGroup 6 0x29dc035801f151e16340058a27046600443d28729269a28ec1af812300ba03744f78d0c80230024002931b003e2a3c2b9801714ee01ac36288d30b2a29ac18a820b0406006a006c009000e4c6c00f8005151e15cc00b8a7700d6002c03b80450002289c00688d30b2a0c5410582530d7e1f6c51d400d80124c6c00f8005151e005c03b80450002289c0038a7700d6163400587a50e524d3451d800d00561fd2003c009002e4c6c0028a7700d6007c00589cf013a004c0008077008900160048017003e002c0038001008a01dc0028015138629c40088cc6802b001400b80070002011403b801f001601ac0818013139215cc00c85910cea00541044019800201143d68787263d004e44f80118e0a00f2002c017000e00040228077003e004c00e800900020114538806b0206002c33688ff0be6299400283a5146a072c00840138012005c0038001008a01dc005801300320d941b4802300120004022800b00d6040c4a383150c320afc10440198012005c00191df0ff61dac0038001008a01dc01b80228027000c322800b001a0da408a400d8012145c0918474800f0074004800d0b1a003c005866d002e007c003836d1e02191c3fd88010f6a1d4445c8a7100d6004c06f84b300762992009d12b0015001e510866d000e009450c400d80121634007801f001a2d8c009800b00f63c0401a89c8802726e40188a20801b00240148009002e007c25980fb0d5600643368017003e001c009905a8017005c005802100a9002e00f805900164c6c029400b801215cc02b808500d6002c02685f5013216643d287b1000649e40288001004d002e98d80530042002c00f80588017002402a8057010a000c005805111721ecc3dd87a70d521b1455e807d00920d7c00692f70629002e0008009008a015402b8085002e01ac03b8103001602e46a180ff178610142458464806b4c5445c402f931a4a7402b40158012009c9c840118dba3cda007c01f00062a0c0018987000601640078003002200542f985ed062a2994101802b002e28d4004802300d600bc01a912b031500d63a587a70e6a27ac2ca402f8416006e00b84b30036028406f40158c6600fc0a28647000619b400a836d110a00743f38add0d123f0439482b701d6126c0d281db0072444c3018f8d049a420c17a82e3227100760048028802b000c02c40118006003c4c3805900060db44e485f5002208444f2874b04ba1e9c9b583150c0a164a009c2111391003e001801f1441000e00b80210bf20c54004802f000625dc001800f002a16940388681003a2f0c0098251012900762d28003001e005410180710281004e0388c9f044600ac036801301223e940878fa8802b16942fc8014801f16942fc800f002b04dc18a400f803600842fc8315001e082c001802f0d02079c2d288a90d7e091c036809f00c5003e00780170b4a17e401780030f3e327c3408021002a2b4c00e800900850076629806b00122b2200ac0210446169464f88a9005646bc036801318a60024048400f8006005c043801b0042169467f803519f6091c05380fd003a33e400481108007000402285a5019a003c00b8003026e008411180010206005402781570216043c7118f7b0012107a027c00f019a000c00b8021020600542d28137044601d4000803500f2023c67b8cdf0d060234680401580ce00245e34003802e003c06680010b4a000c01082730446005409b8f7e802b16942d380691ea1000e066800300ea01dc2d2813700dd000e06680750b4a04dc0378073001e00841118001010e00bc2fc85fd0bfe1914001806500f2013c03085a702263a5c7d48149002a38e2030c2231efe3eb47598093107a053486783af043223f2001c061019a003c0108223005e17f42ff85a50d06000c7bf809306e2076c8a0883d00d23eb2001c061000216942d380691f6a02347c880031e3501962d2900b1ef2169c7ed8fa31ba247f47e1400f819a169409b80cd00ea01fc00b85a5001e01dc032806f9a8a169c0348d12801f01fc00b800f0206019e0048980801f16940668017001e17fc2fe806900de169c0334069811e07fc458406780ce0cd403a807f002e0a0c00086811a2601cc7c881bf033a0dd47d1804f01123a5c0408069014901be00785ff0bfa17e401780cd00ea01fc00b82831a8a0184039809b00de3eb204dc07920163f941ba81be80df0cd414186811d623f1c1358fe5037e06741ba806f201501d60009142801f01d400b85a5019a178c8bb800e80eb033403f80170002169403a85e723fa09c4004800b03fe02e40278979145e01dc0818d130256169c26d8d44811701ac01140759152178403a407f8002011203ac02100162a2a032c0090206008a031cd3b0b4e342a01accef0b4e33ea017c017006a17e418a802100aa0bc432285a50d02015c04d8063009a22a4015824700da00bc02483df0e5e3e8c3db8d6f021e02ec685406380420bc42d28283198a1fdc10882230226043c0048f511efa37fc1234035802e00d42fe85ff05e200fc0a2836d00c6498c0088233059e1d34383872d04b24a7c17a807505c60432031c009004219b44c289810bea01ac4538b8512fe12cc5b140358bf217f42ff80350c8a025c119836d05e2169434083150042271c43e88a90056091c0368a331f461f943ed82df1ffa0b4c17b86c1042a) (ReplayFast.packedGroup 3 0x2400b808a800f012c002c007000a008400f8a82800f005c004800b0022037c38a8007000a0084544800d143e000402280771b62047c02f401180420042006c00304660032008c00b0b4a001498d8a89000600440008a1f008e00361b6800c8023002400285570106001e00280110e2a001c06f4011801200140108a8914de00440008045002e040a008c00b000a287c1b6801f001e2a0c023800d9e0220943fd861d0c0d001e0048021008229ba002c00900164c6c00f8017000a29dc547806b0ae600340038001008a040c00887850f56164433a85af04110046004931b263e29da003c009001a001c00b931b000a))) (q (ReplayFast.packedGroup 2 0x1d440f680de8003001c002800b0026011400089770042007c04b800f130e003478085730ff21e9c70388d30b2a19d418a820b0d7e0042009c009000e19b40028145003e025c4c089870026009c453896700b625fa009c009000a051400580df03aa00b409f8952802300240028981000e19b40198966801b) (q (ReplayFast.packedGroup 1 0x5c002898101ee025c06f88a7096625fa001c005130d000600480010016001c340866d000a26040178979003e025c4c388a7000625fc8ef88010966) (ReplayFast.packedGroup 0 0x1f0006002400080070cda)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37221 : (runProg 6 (evenMask 217) (s37221,get4 s37221 0) p37221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h14 h26 h28 h30 h64 h78 h84 h90 h104 h107 h108 h109 h116 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u107 Z2121 107) 109) 121)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s37221 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3886,(R (R Z7763 u28 28) u108 108),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z5275,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1757,(R Z6306 u88 88),Z1757,Z1757⟩,⟨(R Z2847 u56 56),Z7068,(R Z2847 u56 56),(R Z2847 u56 56)⟩⟩,⟨⟨Z166,(R (R Z4291 u26 26) u90 90),Z166,Z166⟩,⟨Z1075,(R (R Z5402 u26 26) u90 90),Z1075,Z1075⟩,⟨Z1957,Z6713,Z1957,Z1957⟩,⟨Z3211,Z7196,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z415 65),(R Z4756 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1369,Z5545,Z1369,Z1369⟩,⟨(R Z2266 u43 43),Z6803,(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3505,Z7377,Z3505,Z3505⟩⟩,⟨⟨(R u14 Z605 14),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1582,Z5772,Z1582,Z1582⟩,⟨(R u121 Z2544 121),Z6924,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3677,(R Z7561 u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5322 u26 26) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1791 u43 43),Z6402,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2948 57),Z7087,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u14 Z262 14),Z4344,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1110,Z5429,Z1110,Z1110⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6733,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3326,(R (R Z7244 u88 88) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4788 u26 26) u90 90),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1426,Z5610,Z1426,Z1426⟩,⟨(R u62 (R u14 Z2367 14) 62),(R (R Z6829 u28 28) u88 88),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3546,Z7428,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z710 7),(R Z5134 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1602,Z5954,Z1602,Z1602⟩,⟨(R u116 Z2602 116),Z6951,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3762,Z7599,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4191 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z961,(R (R Z5342 u26 26) u90 90),Z961,Z961⟩,⟨(R u116 (R u104 Z1850 104) 116),(R (R Z6493 u28 28) u88 88),(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨(R u57 Z3020 57),Z7109,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4528,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),Z5458,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2093 57),(R Z6754 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3382,Z7294,Z3382,Z3382⟩⟩,⟨⟨(R u107 Z538 107),Z4839,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1474,Z5665,Z1474,Z1474⟩,⟨(R u109 Z2431 109),Z6856,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3609,(R Z7470 u108 108),Z3609,Z3609⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5197 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1656 u88 88) u128 128),Z6034,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R (R Z6988 u88 88) u108 108),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3805,Z7654,Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4263 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1044,(R (R Z5366 u26 26) u90 90),Z1044,Z1044⟩,⟨(R u109 Z1905 109),(R (R Z6566 u28 28) u119 119),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7148 u108 108),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4659,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1250 57),Z5510,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R u107 (R Z2236 u105 105) 107) u108 108),Z6780,(R (R u107 (R Z2236 u105 105) 107) u108 108),(R (R u107 (R Z2236 u105 105) 107) u108 108)⟩,⟨Z3439,Z7325,Z3439,Z3439⟩⟩,⟨⟨Z574,Z4885,Z574,Z574⟩,⟨(R u126 Z1541 126),Z5711,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6894,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,⟨Z3645,(R (R Z7512 u28 28) u88 88),Z3645,Z3645⟩⟩,⟨⟨(R Z805 u78 78),Z5225,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1723,Z6118,Z1723,Z1723⟩,⟨Z2764,Z7041,Z2764,Z2764⟩,⟨Z3864,(R (R Z7708 u88 88) u108 108),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3978 u84 84),Z7776,(R u1 Z12 1)⟩,⟨Z859,Z5297,Z859,Z859⟩,⟨Z1761,Z6318,Z1761,Z1761⟩,⟨Z2851,(R Z7072 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4295 u26 26) u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1080,(R (R Z5407 u26 26) u90 90),Z1080,Z1080⟩,⟨(R u104 Z1965 104),Z6717,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R Z3234 u64 64),(R Z7205 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4763 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1374,Z5586,Z1374,Z1374⟩,⟨(R u109 Z2330 109),(R Z6808 u28 28),(R u109 Z2330 109),(R u109 Z2330 109)⟩,⟨Z3512,(R Z7400 u88 88),Z3512,Z3512⟩⟩,⟨⟨(R Z646 u78 78),(R (R (R Z5084 u26 26) u84 84) u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1586,Z5784,Z1586,Z1586⟩,⟨(R u121 Z2551 121),(R Z6931 u119 119),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3715,Z7572,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4134 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z915 u90 90),(R (R Z5327 u26 26) u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u107 Z1808 107),(R Z6411 u28 28),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 Z2955 121),Z7092,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z289,Z4362,Z289,Z289⟩,⟨(R (R Z1126 u88 88) u118 118),Z5433,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z6738 u28 28),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨Z3339,Z7258,Z3339,Z3339⟩⟩,⟨⟨Z499,(R (R Z4794 u26 26) u90 90),Z499,Z499⟩,⟨(R (R Z1441 u84 84) u90 90),Z5634,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u126 (R u109 Z2382 109) 126),(R (R Z6835 u88 88) u108 108),(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3572,(R Z7444 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z719 7),(R Z5141 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1606,Z5982,Z1606,Z1606⟩,⟨(R Z2634 u52 52),(R Z6961 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3778,(R Z7608 u108 108),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4227,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z968 u84 84),(R (R Z5348 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z1857 104),(R Z6506 u88 88),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z3033 57),(R (R Z7118 u28 28) u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4562,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1172 71),Z5469,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2157,Z6758,Z2157,Z2157⟩,⟨Z3388,Z7299,Z3388,Z3388⟩⟩,⟨⟨Z548,Z4847,Z548,Z548⟩,⟨Z1479,Z5671,Z1479,Z1479⟩,⟨Z2437,(R Z6878 u108 108),Z2437,Z2437⟩,⟨Z3614,Z7489,Z3614,Z3614⟩⟩,⟨⟨(R u14 Z761 14),(R (R Z5203 u26 26) u90 90),(R u14 Z761 14),(R u14 Z761 14)⟩,⟨(R u1 Z1663 1),Z6046,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z6997 u28 28) u108 108),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3823,(R Z7674 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4271 u26 26) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1051,(R (R Z5371 u26 26) u90 90),Z1051,Z1051⟩,⟨Z1924,Z6606,Z1924,Z1924⟩,⟨(R u116 Z3106 116),(R Z7159 u108 108),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4672,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1277 121),Z5519,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u107 (R Z2241 u105 105) 107),Z6787,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨Z3456,Z7334,Z3456,Z3456⟩⟩,⟨⟨Z580,(R Z5059 u84 84),Z580,Z580⟩,⟨Z1557,Z5732,Z1557,Z1557⟩,⟨Z2484,(R Z6900 u119 119),Z2484,Z2484⟩,⟨Z3653,(R Z7522 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z809,Z5235,Z809,Z809⟩,⟨Z1729,Z6134,Z1729,Z1729⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7049 u108 108),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3874,(R (R Z7719 u88 88) u108 108),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4012,(R Z7799 u108 108),(R u1 Z16 1)⟩,⟨Z877,Z5306,Z877,Z877⟩,⟨Z1765,(R Z6358 u88 88),Z1765,Z1765⟩,⟨(R u57 Z2939 57),Z7076,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4300 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1089,(R (R Z5413 u26 26) u90 90),Z1089,Z1089⟩,⟨(R u7 Z1990 7),(R Z6721 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7217 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z441 14),Z4772,(R u14 Z441 14),(R u14 Z441 14)⟩,⟨Z1384,Z5592,Z1384,Z1384⟩,⟨(R (R u109 Z2345 109) u125 125),Z6812,(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3521,(R Z7410 u119 119),Z3521,Z3521⟩⟩,⟨⟨(R u14 Z657 14),(R Z5097 u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1591,Z5846,Z1591,Z1591⟩,⟨(R Z2581 u52 52),(R Z6936 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3752,(R (R Z7584 u88 88) u108 108),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4152 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z922,(R (R Z5333 u26 26) u90 90),Z922,Z922⟩,⟨Z1822,Z6426,Z1822,Z1822⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z296,Z4400,Z296,Z296⟩,⟨(R u7 Z1132 7),Z5443,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u120 (R u104 Z2068 104) 120),Z6742,(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨Z3353,(R Z7268 u108 108),Z3353,Z3353⟩⟩,⟨⟨(R Z518 u43 43),Z4802,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1445 u84 84),Z5642,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2401,(R Z6841 u28 28),Z2401,Z2401⟩,⟨Z3579,(R (R Z7449 u28 28) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z725 7),(R Z5156 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5998,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u116 Z2643 116),(R Z6972 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3784,Z7620,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4248,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z976,(R (R Z5353 u26 26) u90 90),Z976,Z976⟩,⟨(R Z1893 u45 45),(R (R Z6530 u88 88) u119 119),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u121 Z3048 121),(R (R Z7124 u88 88) u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4575,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1194,Z5492,Z1194,Z1194⟩,⟨(R (R Z2183 u105 105) u108 108),Z6765,(R (R Z2183 u105 105) u108 108),(R (R Z2183 u105 105) u108 108)⟩,⟨Z3422,Z7307,Z3422,Z3422⟩⟩,⟨⟨Z555,Z4857,Z555,Z555⟩,⟨Z1490,Z5692,Z1490,Z1490⟩,⟨(R u109 Z2441 109),Z6886,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3619,(R Z7497 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u14 Z773 14),Z5208,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u65 Z1692 65),(R Z6062 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2719,Z7010,Z2719,Z2719⟩,⟨Z3835,(R (R Z7690 u28 28) u88 88),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4275 u26 26) u90 90),Z141,Z141⟩,⟨Z1058,(R (R Z5377 u26 26) u90 90),Z1058,Z1058⟩,⟨(R Z1946 u40 40),Z6630,(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7176,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4702,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1341,Z5525,Z1341,Z1341⟩,⟨Z2256,Z6794,Z2256,Z2256⟩,⟨Z3472,(R Z7347 u88 88),Z3472,Z3472⟩⟩,⟨⟨Z589,(R Z5066 u84 84),Z589,Z589⟩,⟨Z1563,Z5739,Z1563,Z1563⟩,⟨Z2507,Z6910,Z2507,Z2507⟩,⟨Z3661,(R (R Z7527 u28 28) u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z817 1),Z5251,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1743,(R Z6194 u28 28),Z1743,Z1743⟩,⟨(R u62 Z2781 62),Z7056,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3878,(R (R Z7737 u28 28) u108 108),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4046,(R Z7827 u108 108),(R u65 Z20 65)⟩,⟨(R Z888 u26 26),(R (R Z5316 u26 26) u90 90),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R Z1787 u43 43),Z6374,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z2943 57),Z7083,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4311 u26 26) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1101 u30 30),Z5420,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1996 7),(R Z6727 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3319,(R Z7227 u88 88),Z3319,Z3319⟩⟩,⟨⟨Z481,(R (R Z4784 u26 26) u90 90),Z481,Z481⟩,⟨Z1390,Z5601,Z1390,Z1390⟩,⟨(R u62 Z2360 62),(R Z6819 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3528,Z7417,Z3528,Z3528⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5120 u84 84),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1597,Z5858,Z1597,Z1597⟩,⟨(R Z2586 u52 52),Z6940,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3757,(R Z7591 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4174 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z940,(R (R Z5338 u26 26) u90 90),Z940,Z940⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z6454 u28 28),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7103 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4462,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1141 7),Z5452,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6749,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3372,(R Z7282 u119 119),Z3372,Z3372⟩⟩,⟨⟨(R u107 Z526 107),Z4834,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1469 u30 30),Z5656,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2426 u43 43),Z6848,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3594,Z7461,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5193 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1638,(R Z6026 u119 119),Z1638,Z1638⟩,⟨(R Z2665 u119 119),(R Z6978 u108 108),(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨Z3791,(R Z7637 u88 88),Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4256 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5359 u26 26) u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u109 Z1899 109),(R Z6538 u28 28),(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R Z7133 u28 28) u108 108),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4588,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1206 u56 56),Z5502,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u107 Z2232 107),(R Z6769 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3428,Z7313,Z3428,Z3428⟩⟩,⟨⟨Z564,Z4864,Z564,Z564⟩,⟨(R Z1498 u125 125),Z5701,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2458,(R Z6890 u88 88),Z2458,Z2458⟩,⟨Z3635,Z7505,Z3635,Z3635⟩⟩,⟨⟨Z790,Z5218,Z790,Z790⟩,⟨(R u65 Z1704 65),(R Z6086 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2740,(R Z7031 u108 108),Z2740,Z2740⟩,⟨Z3860,(R Z7699 u88 88),Z3860,Z3860⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4287 u26 26) u90 90),Z162,Z162⟩,⟨Z1070,(R (R Z5397 u26 26) u90 90),Z1070,Z1070⟩,⟨(R u104 Z1951 104),(R Z6658 u108 108),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z3205 126),Z7188,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z387,(R Z4751 u84 84),Z387,Z387⟩,⟨(R Z1364 u28 28),Z5537,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2260,Z6798,Z2260,Z2260⟩,⟨Z3498,(R (R Z7358 u28 28) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R Z596 u108 108),(R (R (R Z5074 u26 26) u84 84) u90 90),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1577,Z5748,Z1577,Z1577⟩,⟨(R u121 Z2535 121),Z6919,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3670,(R Z7535 u108 108),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z843 65),Z5264,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1752,Z6245,Z1752,Z1752⟩,⟨Z2836,Z7060,Z2836,Z2836⟩,⟨Z3882,(R (R Z7750 u28 28) u108 108),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3895,Z7769,(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z5276,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1758,(R Z6310 u28 28),Z1758,Z1758⟩,⟨(R Z2848 u56 56),Z7069,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4292 u26 26) u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1076,(R (R Z5403 u26 26) u90 90),Z1076,Z1076⟩,⟨Z1959,Z6714,Z1959,Z1959⟩,⟨Z3231,(R Z7198 u108 108),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z418 65),(R Z4757 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1370,Z5550,Z1370,Z1370⟩,⟨(R Z2267 u43 43),(R Z6805 u119 119),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3506,(R Z7379 u108 108),Z3506,Z3506⟩⟩,⟨⟨(R Z625 u45 45),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1583,Z5773,Z1583,Z1583⟩,⟨(R u121 Z2547 121),Z6925,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3708,(R (R Z7563 u108 108) u119 119),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5323 u26 26) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u107 Z1799 107),(R Z6406 u88 88),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2949 121),Z7088,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u14 Z267 14),Z4347,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1119,Z5430,Z1119,Z1119⟩,⟨(R u71 Z2016 71),Z6734,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3328,(R Z7250 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z4789 u26 26) u90 90),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1427,Z5615,Z1427,Z1427⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6831 u88 88),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3547,(R Z7437 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z713 7),(R Z5136 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1603,Z5958,Z1603,Z1603⟩,⟨(R Z2611 u118 118),Z6953,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3763,(R Z7601 u108 108),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4192 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R (R Z5345 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u104 Z1851 104),(R (R Z6494 u28 28) u88 88),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u57 Z3022 57),Z7110,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4531,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1149 7),Z5466,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z6755,Z2136,Z2136⟩,⟨Z3384,Z7295,Z3384,Z3384⟩⟩,⟨⟨Z540,Z4842,Z540,Z540⟩,⟨Z1475,Z5666,Z1475,Z1475⟩,⟨(R u107 Z2432 107),(R Z6859 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3610,(R Z7475 u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5198 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1657 u88 88) u128 128),Z6038,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6992 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3806,(R Z7656 u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4266 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,(R (R Z5367 u26 26) u90 90),Z1046,Z1046⟩,⟨(R u109 Z1911 109),Z6578,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7151 u119 119),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4660,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1251 57),Z5511,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R u107 (R Z2237 u105 105) 107) u108 108),(R Z6782 u88 88),(R (R u107 (R Z2237 u105 105) 107) u108 108),(R (R u107 (R Z2237 u105 105) 107) u108 108)⟩,⟨Z3446,Z7326,Z3446,Z3446⟩⟩,⟨⟨Z575,Z4887,Z575,Z575⟩,⟨(R (R Z1547 u78 78) u90 90),Z5713,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R (R Z2479 u40 40) u64 64),Z6895,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3647,(R Z7515 u88 88),Z3647,Z3647⟩⟩,⟨⟨(R Z806 u78 78),Z5228,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1724,(R Z6126 u88 88),Z1724,Z1724⟩,⟨(R (R (R Z2766 u118 118) u119 119) u125 125),(R Z7042 u88 88),(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z2766 u118 118) u119 119) u125 125)⟩,⟨Z3866,(R Z7712 u88 88),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3983,(R Z7778 u108 108),(R u1 Z13 1)⟩,⟨Z864,Z5299,Z864,Z864⟩,⟨Z1762,Z6326,Z1762,Z1762⟩,⟨(R u57 Z2933 57),Z7073,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4297 u26 26) u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1082,(R (R Z5408 u26 26) u90 90),Z1082,Z1082⟩,⟨Z1968,Z6718,Z1968,Z1968⟩,⟨Z3256,Z7208,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z430 65),(R Z4764 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1375,Z5587,Z1375,Z1375⟩,⟨(R u109 Z2336 109),Z6809,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3515,(R Z7401 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u14 Z653 14),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1588,Z5788,Z1588,Z1588⟩,⟨Z2556,Z6932,Z2556,Z2556⟩,⟨Z3729,(R (R Z7578 u28 28) u88 88),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4136 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5328 u26 26) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1814,Z6414,Z1814,Z1814⟩,⟨(R u121 Z2957 121),(R Z7094 u119 119),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z292,Z4368,Z292,Z292⟩,⟨(R Z1127 u118 118),Z5436,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6739,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3341,Z7259,Z3341,Z3341⟩⟩,⟨⟨Z514,(R (R Z4795 u26 26) u90 90),Z514,Z514⟩,⟨(R (R Z1442 u84 84) u90 90),Z5636,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2386 126),(R (R Z6838 u88 88) u119 119),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3574,(R Z7445 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z720 7),(R Z5142 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1614,(R Z5986 u88 88),Z1614,Z1614⟩,⟨(R Z2635 u52 52),Z6964,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3780,Z7612,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4231,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z969,(R (R Z5350 u26 26) u90 90),Z969,Z969⟩,⟨(R u116 Z1860 116),(R Z6510 u88 88),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u121 Z3045 121),(R Z7120 u88 88),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4564,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1177 u88 88) u119 119),Z5471,(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨Z2159,(R Z6760 u108 108),Z2159,Z2159⟩,⟨Z3390,Z7300,Z3390,Z3390⟩⟩,⟨⟨Z550,Z4848,Z550,Z550⟩,⟨Z1481,Z5687,Z1481,Z1481⟩,⟨(R u109 (R u107 Z2438 107) 109),(R (R Z6880 u108 108) u119 119),(R u109 (R u107 Z2438 107) 109),(R u109 (R u107 Z2438 107) 109)⟩,⟨Z3615,(R Z7491 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u14 Z770 14),(R (R Z5204 u26 26) u90 90),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R u1 Z1666 1),Z6050,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2706 116),Z7002,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3824,Z7675,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4272 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1053,(R (R Z5372 u26 26) u90 90),Z1053,Z1053⟩,⟨Z1931,(R Z6614 u108 108),Z1931,Z1931⟩,⟨(R (R Z3120 u108 108) u128 128),(R Z7162 u119 119),(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4679,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),Z5520,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2253,(R Z6789 u108 108),Z2253,Z2253⟩,⟨Z3458,Z7336,Z3458,Z3458⟩⟩,⟨⟨Z583,(R Z5061 u84 84),Z583,Z583⟩,⟨Z1559,Z5736,Z1559,Z1559⟩,⟨(R u104 Z2489 104),Z6903,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3654,(R Z7523 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R Z810 u78 78),Z5246,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1734,Z6138,Z1734,Z1734⟩,⟨(R (R Z2771 u119 119) u125 125),(R Z7052 u119 119),(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩,⟨Z3875,(R (R Z7727 u88 88) u108 108),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4022,Z7800,(R u1 Z17 1)⟩,⟨Z880,(R (R Z5313 u26 26) u90 90),Z880,Z880⟩,⟨Z1768,(R Z6362 u28 28),Z1768,Z1768⟩,⟨(R u57 Z2940 57),(R Z7078 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4306 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1095,(R (R Z5414 u26 26) u90 90),Z1095,Z1095⟩,⟨(R u7 Z1992 7),Z6723,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3261 u119 119) u125 125) u128 128),Z7220,(R (R (R Z3261 u119 119) u125 125) u128 128),(R (R (R Z3261 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z453 14),Z4774,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1385,Z5596,Z1385,Z1385⟩,⟨(R (R u109 (R Z2346 u105 105) 109) u125 125),(R Z6814 u108 108),(R (R u109 (R Z2346 u105 105) 109) u125 125),(R (R u109 (R Z2346 u105 105) 109) u125 125)⟩,⟨Z3522,(R Z7412 u88 88),Z3522,Z3522⟩⟩,⟨⟨(R u14 Z663 14),(R Z5105 u84 84),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨Z1592,Z5848,Z1592,Z1592⟩,⟨(R Z2582 u52 52),Z6937,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3754,(R Z7588 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4162 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,(R (R Z5334 u26 26) u90 90),Z926,Z926⟩,⟨Z1827,(R Z6434 u108 108),Z1827,Z1827⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7099,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z297 u78 78),Z4404,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u7 Z1135 7),Z5444,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z6744 u108 108),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨Z3355,(R Z7274 u108 108),Z3355,Z3355⟩⟩,⟨⟨(R Z519 u43 43),Z4827,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5648,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2409,(R Z6842 u28 28),Z2409,Z2409⟩,⟨Z3589,Z7454,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z733 71),(R Z5172 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6002,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2647 116),Z6973,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3786,(R Z7622 u119 119),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4251,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z982,(R (R Z5356 u26 26) u90 90),Z982,Z982⟩,⟨Z1894,(R Z6533 u28 28),Z1894,Z1894⟩,⟨(R u121 Z3055 121),(R (R Z7127 u88 88) u119 119),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4576,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1199,Z5495,Z1199,Z1199⟩,⟨(R (R Z2185 u105 105) u108 108),Z6766,(R (R Z2185 u105 105) u108 108),(R (R Z2185 u105 105) u108 108)⟩,⟨Z3424,Z7308,Z3424,Z3424⟩⟩,⟨⟨Z557,Z4858,Z557,Z557⟩,⟨(R Z1495 u125 125),Z5694,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u107 Z2444 107),Z6887,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3620,(R Z7501 u88 88),Z3620,Z3620⟩⟩,⟨⟨(R u14 Z774 14),Z5209,(R u14 Z774 14),(R u14 Z774 14)⟩,⟨(R u65 Z1695 65),Z6070,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2723,Z7016,Z2723,Z2723⟩,⟨Z3854,(R (R Z7691 u28 28) u88 88),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4276 u26 26) u90 90),Z159,Z159⟩,⟨Z1060,(R (R Z5378 u26 26) u90 90),Z1060,Z1060⟩,⟨(R Z1948 u40 40),(R Z6638 u108 108),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u62 Z3181 62),Z7181,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z365 71),Z4716,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1358,Z5526,Z1358,Z1358⟩,⟨Z2257,(R Z6795 u88 88),Z2257,Z2257⟩,⟨Z3477,(R (R Z7349 u88 88) u108 108),Z3477,Z3477⟩⟩,⟨⟨Z593,(R Z5067 u84 84),Z593,Z593⟩,⟨Z1566,Z5741,Z1566,Z1566⟩,⟨(R u57 Z2509 57),Z6911,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,(R (R Z7530 u28 28) u119 119),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z823 1),Z5252,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1744,Z6206,Z1744,Z1744⟩,⟨(R u62 Z2789 62),(R Z7057 u88 88),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3879,(R Z7741 u28 28),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4047,(R Z7837 u108 108),(R u65 Z21 65)⟩,⟨(R Z889 u26 26),(R (R Z5317 u26 26) u90 90),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨Z1788,Z6378,Z1788,Z1788⟩,⟨(R u57 Z2945 57),(R Z7084 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4316,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1102 u30 30),Z5421,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1997 7),(R Z6730 u119 119),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3321,Z7232,Z3321,Z3321⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4785 u26 26) u90 90),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1391,Z5603,Z1391,Z1391⟩,⟨(R u62 Z2362 62),Z6821,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3531,(R Z7419 u108 108),Z3531,Z3531⟩⟩,⟨⟨(R (R u14 Z678 14) u30 30),(R Z5127 u84 84),(R (R u14 Z678 14) u30 30),(R (R u14 Z678 14) u30 30)⟩,⟨Z1598,Z5859,Z1598,Z1598⟩,⟨(R u116 Z2589 116),(R Z6942 u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3758,(R (R Z7593 u28 28) u108 108),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4176 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z942,(R (R Z5339 u26 26) u90 90),Z942,Z942⟩,⟨(R (R Z1844 u40 40) u52 52),Z6470,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7106 u119 119),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4468,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1143 7),Z5453,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6750,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3373,(R Z7287 u108 108),Z3373,Z3373⟩⟩,⟨⟨(R u107 Z529 107),Z4836,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R Z1470 u30 30),Z5657,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2427 u43 43) u45 45),Z6849,(R (R Z2427 u43 43) u45 45),(R (R Z2427 u43 43) u45 45)⟩,⟨Z3596,Z7462,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5194 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1644,Z6029,Z1644,Z1644⟩,⟨(R u120 (R u116 Z2693 116) 120),(R (R Z6982 u28 28) u88 88),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3792,(R (R Z7639 u88 88) u108 108),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4258 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5361 u26 26) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1900,(R Z6542 u28 28),Z1900,Z1900⟩,⟨(R u121 Z3059 121),Z7139,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4649,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1207 u56 56),Z5504,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u107 Z2233 107),Z6772,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3430,Z7314,Z3430,Z3430⟩⟩,⟨⟨(R Z569 u28 28),Z4866,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1499 u125 125),Z5703,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2461,(R Z6891 u28 28),Z2461,Z2461⟩,⟨Z3637,Z7506,Z3637,Z3637⟩⟩,⟨⟨Z791,Z5221,Z791,Z791⟩,⟨(R Z1706 u105 105),Z6090,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2741,Z7037,Z2741,Z2741⟩,⟨Z3861,(R (R Z7701 u88 88) u108 108),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4288 u26 26) u90 90),Z163,Z163⟩,⟨Z1072,(R (R Z5398 u26 26) u90 90),Z1072,Z1072⟩,⟨(R u104 Z1952 104),(R Z6670 u119 119),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 Z3206 126),Z7189,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1365 u28 28),Z5538,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2261,Z6799,Z2261,Z2261⟩,⟨Z3500,Z7364,Z3500,Z3500⟩⟩,⟨⟨(R Z597 u108 108),(R (R (R Z5075 u26 26) u84 84) u90 90),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1579,Z5749,Z1579,Z1579⟩,⟨(R u121 Z2538 121),Z6920,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3672,Z7539,Z3672,Z3672⟩⟩,⟨⟨(R u65 Z845 65),Z5266,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1753,Z6270,Z1753,Z1753⟩,⟨Z2839,Z7061,Z2839,Z2839⟩,⟨Z3883,(R Z7751 u28 28),Z3883,Z3883⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3903 u84 84),Z7770,(R u1 Z6 1)⟩,⟨(R u65 Z854 65),Z5293,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1759,Z6313,Z1759,Z1759⟩,⟨(R Z2849 u56 56),Z7070,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z189,(R (R Z4293 u26 26) u90 90),Z189,Z189⟩,⟨Z1077,(R (R Z5404 u26 26) u90 90),Z1077,Z1077⟩,⟨(R u104 Z1961 104),Z6715,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R Z3232 u64 64),Z7203,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4761 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1372,Z5576,Z1372,Z1372⟩,⟨(R u109 Z2323 109),Z6806,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3509,Z7398,Z3509,Z3509⟩⟩,⟨⟨(R u109 Z641 109),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1584,Z5777,Z1584,Z1584⟩,⟨(R u121 Z2548 121),Z6926,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3712,(R Z7567 u88 88),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4131 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z913 u84 84),(R (R Z5325 u26 26) u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u107 Z1802 107),(R Z6409 u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u121 Z2951 121),Z7089,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z270,Z4348,Z270,Z270⟩,⟨(R (R Z1124 u88 88) u118 118),Z5431,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u71 Z2018 71),Z6735,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3333,(R Z7251 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R (R Z4792 u26 26) u90 90),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1430,Z5616,Z1430,Z1430⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z6832 u88 88),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3548,(R Z7438 u88 88),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z714 7),(R Z5137 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1604,Z5974,Z1604,Z1604⟩,⟨Z2613,(R Z6955 u108 108),Z2613,Z2613⟩,⟨Z3775,Z7605,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4200,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),(R (R Z5346 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u116 Z1854 116),(R Z6498 u88 88),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u57 Z3029 57),Z7112,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4539,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z5467,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2145,Z6756,Z2145,Z2145⟩,⟨Z3385,(R Z7297 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z546,Z4843,Z546,Z546⟩,⟨Z1476,Z5668,Z1476,Z1476⟩,⟨(R u107 Z2433 107),(R Z6865 u108 108),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3611,Z7476,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5201 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1658 u88 88) u128 128),Z6041,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R u116 Z2700 116),(R Z6993 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3809,(R Z7663 u108 108),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4269 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1047,(R (R Z5368 u26 26) u90 90),Z1047,Z1047⟩,⟨(R u109 Z1914 109),(R Z6586 u108 108),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7152,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4666,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1274 121),Z5514,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u107 (R Z2238 u105 105) 107) u108 108),(R Z6783 u28 28),(R (R u107 (R Z2238 u105 105) 107) u108 108),(R (R u107 (R Z2238 u105 105) 107) u108 108)⟩,⟨Z3451,(R Z7328 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z577,Z4888,Z577,Z577⟩,⟨Z1553,Z5715,Z1553,Z1553⟩,⟨(R (R Z2480 u40 40) u64 64),(R Z6897 u108 108),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,⟨Z3649,(R Z7516 u88 88),Z3649,Z3649⟩⟩,⟨⟨(R Z807 u78 78),Z5231,(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1726,(R Z6130 u28 28),Z1726,Z1726⟩,⟨(R (R (R Z2767 u118 118) u119 119) u125 125),Z7044,(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R Z2767 u118 118) u119 119) u125 125)⟩,⟨Z3868,(R (R Z7714 u88 88) u108 108),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3986 u26 26) u90 90),(R Z7783 u108 108),(R u1 Z14 1)⟩,⟨Z865,Z5301,Z865,Z865⟩,⟨Z1763,(R Z6334 u108 108),Z1763,Z1763⟩,⟨(R u57 Z2937 57),Z7074,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨Z194,(R (R Z4298 u26 26) u90 90),Z194,Z194⟩,⟨Z1083,(R (R Z5410 u26 26) u90 90),Z1083,Z1083⟩,⟨(R Z1975 u118 118),Z6719,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R (R (R Z3258 u119 119) u125 125) u128 128),Z7209,(R (R (R Z3258 u119 119) u125 125) u128 128),(R (R (R Z3258 u119 119) u125 125) u128 128)⟩⟩,⟨⟨(R Z436 u105 105),(R Z4766 u84 84),(R Z436 u105 105),(R Z436 u105 105)⟩,⟨Z1379,Z5588,Z1379,Z1379⟩,⟨(R (R u109 (R Z2342 u105 105) 109) u125 125),Z6810,(R (R u109 (R Z2342 u105 105) 109) u125 125),(R (R u109 (R Z2342 u105 105) 109) u125 125)⟩,⟨Z3517,Z7405,Z3517,Z3517⟩⟩,⟨⟨(R u14 Z654 14),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1589,Z5841,Z1589,Z1589⟩,⟨Z2560,Z6933,Z2560,Z2560⟩,⟨Z3732,(R Z7581 u88 88),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4146 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,(R (R Z5329 u26 26) u90 90),Z917,Z917⟩,⟨Z1818,Z6418,Z1818,Z1818⟩,⟨(R u121 Z2962 121),Z7095,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z294 u78 78),Z4379,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5437,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6740,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3351,(R Z7261 u108 108),Z3351,Z3351⟩⟩,⟨⟨(R Z515 u43 43),(R (R Z4797 u26 26) u90 90),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1443 u90 90),Z5637,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u126 Z2388 126),(R Z6839 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3575,(R Z7446 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z722 7),(R Z5151 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5990 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2637 u52 52),Z6965,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3782,(R Z7614 u108 108),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4238,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z971,(R (R Z5351 u26 26) u90 90),Z971,Z971⟩,⟨(R u116 (R u104 Z1863 104) 116),(R (R Z6518 u88 88) u108 108),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨(R u121 Z3046 121),(R Z7121 u88 88),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4567,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1187,Z5472,Z1187,Z1187⟩,⟨Z2162,(R Z6763 u119 119),Z2162,Z2162⟩,⟨Z3417,Z7301,Z3417,Z3417⟩⟩,⟨⟨Z551,Z4849,Z551,Z551⟩,⟨Z1484,Z5689,Z1484,Z1484⟩,⟨(R u109 (R u107 Z2439 107) 109),Z6884,(R u109 (R u107 Z2439 107) 109),(R u109 (R u107 Z2439 107) 109)⟩,⟨Z3616,Z7494,Z3616,Z3616⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z5206 u26 26) u90 90),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u1 Z1672 1),(R Z6058 u88 88),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7003,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3825,(R (R Z7688 u28 28) u88 88),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4273 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,(R (R Z5375 u26 26) u90 90),Z1054,Z1054⟩,⟨Z1943,Z6618,Z1943,Z1943⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7167 u108 108),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z361 71),Z4680,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),Z5521,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2254,(R Z6792 u119 119),Z2254,Z2254⟩,⟨Z3470,Z7337,Z3470,Z3470⟩⟩,⟨⟨Z584,(R Z5062 u84 84),Z584,Z584⟩,⟨Z1560,Z5737,Z1560,Z1560⟩,⟨(R u104 Z2495 104),Z6905,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3656,(R Z7524 u28 28),Z3656,Z3656⟩⟩,⟨⟨Z811,Z5247,Z811,Z811⟩,⟨Z1737,Z6142,Z1737,Z1737⟩,⟨(R u62 Z2777 62),Z7054,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3876,(R Z7734 u28 28),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4030,(R Z7812 u108 108),(R u1 Z18 1)⟩,⟨(R Z885 u26 26),(R (R Z5314 u26 26) u90 90),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1771,Z6366,Z1771,Z1771⟩,⟨(R u57 Z2941 57),(R Z7081 u119 119),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4307 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1097 u30 30),(R (R Z5417 u26 26) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1993 7),Z6724,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3317,Z7221,Z3317,Z3317⟩⟩,⟨⟨(R Z464 u26 26),Z4777,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1388,Z5597,Z1388,Z1388⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z6817 u119 119),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨Z3524,(R Z7413 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R (R u14 Z675 14) u30 30),(R Z5108 u84 84),(R (R u14 Z675 14) u30 30),(R (R u14 Z675 14) u30 30)⟩,⟨Z1594,Z5852,Z1594,Z1594⟩,⟨(R Z2584 u52 52),Z6938,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3755,(R Z7589 u28 28),Z3755,Z3755⟩⟩⟩,⟨⟨⟨Z35,(R Z4164 u84 84),Z35,Z35⟩,⟨Z928,(R (R Z5335 u26 26) u90 90),Z928,Z928⟩,⟨Z1833,(R Z6446 u119 119),Z1833,Z1833⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7100,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z298 u78 78),Z4407,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u7 Z1137 7),Z5447,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u120 (R u104 Z2072 104) 120),Z6745,(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨Z3357,(R Z7279 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z522,Z4828,Z522,Z522⟩,⟨Z1447,Z5652,Z1447,Z1447⟩,⟨Z2411,(R (R Z6844 u28 28) u108 108),Z2411,Z2411⟩,⟨Z3591,Z7455,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z736 71),(R Z5176 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1633,Z6006,Z1633,Z1633⟩,⟨(R u116 Z2648 116),Z6975,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3787,(R Z7627 u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4254 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5357 u26 26) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1895 u45 45),(R Z6534 u28 28),(R Z1895 u45 45),(R Z1895 u45 45)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7128 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4582,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1203,Z5497,Z1203,Z1203⟩,⟨(R (R Z2186 u105 105) u108 108),Z6767,(R (R Z2186 u105 105) u108 108),(R (R Z2186 u105 105) u108 108)⟩,⟨Z3425,(R Z7309 u88 88),Z3425,Z3425⟩⟩,⟨⟨Z559,Z4861,Z559,Z559⟩,⟨(R Z1496 u125 125),Z5696,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u107 Z2446 107),Z6888,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3632,(R Z7502 u28 28),Z3632,Z3632⟩⟩,⟨⟨Z777,Z5215,Z777,Z777⟩,⟨(R u65 Z1698 65),Z6074,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2731,Z7019,Z2731,Z2731⟩,⟨Z3858,(R (R (R Z7693 u28 28) u88 88) u108 108),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4285 u26 26) u90 90),Z160,Z160⟩,⟨Z1064,(R (R Z5380 u26 26) u90 90),Z1064,Z1064⟩,⟨Z1949,Z6642,Z1949,Z1949⟩,⟨(R u62 Z3191 62),Z7182,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4719,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1362 u28 28),Z5530,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2258,(R Z6796 u28 28),Z2258,Z2258⟩,⟨Z3489,(R Z7353 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z594 u108 108),(R Z5069 u84 84),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1569,Z5742,Z1569,Z1569⟩,⟨(R u57 Z2512 57),(R Z6913 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3665,Z7532,Z3665,Z3665⟩⟩,⟨⟨Z833,Z5257,Z833,Z833⟩,⟨Z1746,(R Z6218 u108 108),Z1746,Z1746⟩,⟨(R u62 Z2790 62),(R Z7058 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3880,(R (R Z7744 u28 28) u108 108),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4048,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,(R (R Z5320 u26 26) u90 90),Z897,Z897⟩,⟨(R Z1789 u43 43),(R Z6386 u108 108),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z2946 57),(R Z7085 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4320,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1107,Z5424,Z1107,Z1107⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6731,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3322,(R Z7241 u88 88),Z3322,Z3322⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4786 u26 26) u90 90),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1392,Z5606,Z1392,Z1392⟩,⟨(R u62 (R u14 Z2364 14) 62),Z6822,(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3534,(R Z7424 u28 28),Z3534,Z3534⟩⟩,⟨⟨Z705,(R Z5128 u84 84),Z705,Z705⟩,⟨Z1600,Z5862,Z1600,Z1600⟩,⟨(R u116 Z2590 116),Z6947,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3759,(R Z7594 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4182 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,(R (R Z5340 u26 26) u90 90),Z943,Z943⟩,⟨(R u104 Z1845 104),(R Z6478 u108 108),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z3018,(R Z7107 u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z315 7),Z4511,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1145 7),Z5454,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 Z2078 104),Z6751,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z3375,(R (R Z7289 u108 108) u119 119),Z3375,Z3375⟩⟩,⟨⟨Z531,Z4837,Z531,Z531⟩,⟨(R Z1471 u30 30),Z5661,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u109 (R u107 Z2428 107) 109),Z6850,(R u109 (R u107 Z2428 107) 109),(R u109 (R u107 Z2428 107) 109)⟩,⟨Z3606,(R Z7464 u108 108),Z3606,Z3606⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5195 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1654 u88 88) u128 128),Z6030,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u116 Z2694 116),(R Z6985 u88 88),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3801,(R Z7644 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4259 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1023,(R (R Z5362 u26 26) u90 90),Z1023,Z1023⟩,⟨(R u109 Z1902 109),(R Z6546 u28 28),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7141 u108 108),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4652,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1235,Z5508,Z1235,Z1235⟩,⟨(R u107 Z2234 107),Z6773,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3434,Z7320,Z3434,Z3434⟩⟩,⟨⟨(R Z572 u28 28),Z4867,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R u126 Z1530 126),Z5707,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6892,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,⟨Z3642,(R Z7508 u108 108),Z3642,Z3642⟩⟩,⟨⟨Z801,Z5222,Z801,Z801⟩,⟨Z1712,Z6111,Z1712,Z1712⟩,⟨Z2744,Z7038,Z2744,Z2744⟩,⟨Z3862,(R Z7705 u88 88),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4289 u26 26) u90 90),Z164,Z164⟩,⟨Z1073,(R (R Z5399 u26 26) u90 90),Z1073,Z1073⟩,⟨(R u104 Z1954 104),(R Z6690 u108 108),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z3209 126),(R Z7192 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4754 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1366 u28 28),Z5541,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2262,Z6800,Z2262,Z2262⟩,⟨Z3501,Z7370,Z3501,Z3501⟩⟩,⟨⟨(R Z598 u108 108),(R (R (R Z5076 u26 26) u84 84) u90 90),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1580,Z5768,Z1580,Z1580⟩,⟨(R u121 Z2541 121),(R Z6922 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3674,(R Z7542 u108 108),Z3674,Z3674⟩⟩,⟨⟨(R u65 Z847 65),Z5267,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1755,Z6294,Z1755,Z1755⟩,⟨Z2842,Z7062,Z2842,Z2842⟩,⟨Z3884,(R (R Z7753 u28 28) u119 119),Z3884,Z3884⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3918,(R Z7772 u108 108),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),Z5296,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1760,Z6315,Z1760,Z1760⟩,⟨(R Z2850 u56 56),(R Z7071 u88 88),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4294 u26 26) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1079,(R (R Z5406 u26 26) u90 90),Z1079,Z1079⟩,⟨(R u104 Z1963 104),Z6716,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z3233 u64 64),(R Z7204 u88 88),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4762 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,Z5583,Z1373,Z1373⟩,⟨(R u109 Z2325 109),(R Z6807 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3510,Z7399,Z3510,Z3510⟩⟩,⟨⟨(R u109 Z644 109),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1585,Z5782,Z1585,Z1585⟩,⟨(R u121 Z2550 121),(R Z6928 u108 108),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3713,(R Z7568 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4132 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5326 u26 26) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u107 Z1805 107),(R Z6410 u28 28),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 Z2953 121),(R Z7091 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z285,Z4356,Z285,Z285⟩,⟨(R (R Z1125 u88 88) u118 118),Z5432,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u71 Z2021 71),(R Z6737 u88 88),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3337,(R (R Z7253 u28 28) u108 108),Z3337,Z3337⟩⟩,⟨⟨Z493,(R (R Z4793 u26 26) u90 90),Z493,Z493⟩,⟨Z1439,Z5632,Z1439,Z1439⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z6833 u88 88),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3550,(R (R Z7440 u88 88) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z716 7),(R Z5138 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1605,Z5978,Z1605,Z1605⟩,⟨Z2632,Z6959,Z2632,Z2632⟩,⟨Z3776,Z7606,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4207,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z967 u84 84),(R (R Z5347 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u116 (R u104 Z1856 104) 116),(R Z6502 u88 88),(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨(R u57 Z3031 57),(R Z7114 u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4540,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),Z5468,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2151,Z6757,Z2151,Z2151⟩,⟨Z3386,Z7298,Z3386,Z3386⟩⟩,⟨⟨Z547,Z4845,Z547,Z547⟩,⟨Z1478,Z5670,Z1478,Z1478⟩,⟨Z2435,(R Z6868 u119 119),Z2435,Z2435⟩,⟨Z3613,(R (R Z7485 u108 108) u119 119),Z3613,Z3613⟩⟩,⟨⟨Z758,(R (R Z5202 u26 26) u90 90),Z758,Z758⟩,⟨Z1659,Z6042,Z1659,Z1659⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6995 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3818,(R Z7669 u108 108),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4270 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,(R (R Z5369 u26 26) u90 90),Z1049,Z1049⟩,⟨Z1920,Z6602,Z1920,Z1920⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7155,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),Z4671,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1276 121),Z5515,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u107 (R Z2239 u105 105) 107) u108 108),Z6786,(R (R u107 (R Z2239 u105 105) 107) u108 108),(R (R u107 (R Z2239 u105 105) 107) u108 108)⟩,⟨Z3452,(R Z7332 u88 88),Z3452,Z3452⟩⟩,⟨⟨Z578,(R (R (R Z5057 u26 26) u84 84) u90 90),Z578,Z578⟩,⟨Z1554,Z5716,Z1554,Z1554⟩,⟨(R u104 Z2482 104),Z6898,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3651,(R (R Z7518 u88 88) u108 108),Z3651,Z3651⟩⟩,⟨⟨(R Z808 u78 78),Z5234,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1728,(R Z6131 u28 28),Z1728,Z1728⟩,⟨(R (R (R Z2769 u118 118) u119 119) u125 125),Z7047,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z2769 u118 118) u119 119) u125 125)⟩,⟨Z3873,(R (R Z7717 u88 88) u119 119),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3988 u26 26) u90 90),Z7784,(R u1 Z15 1)⟩,⟨Z868,Z5302,Z868,Z868⟩,⟨Z1764,Z6350,Z1764,Z1764⟩,⟨(R u57 Z2938 57),Z7075,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4299 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,(R (R Z5411 u26 26) u90 90),Z1088,Z1088⟩,⟨Z1977,(R Z6720 u88 88),Z1977,Z1977⟩,⟨(R (R (R Z3259 u119 119) u125 125) u128 128),(R Z7211 u108 108),(R (R (R Z3259 u119 119) u125 125) u128 128),(R (R (R Z3259 u119 119) u125 125) u128 128)⟩⟩,⟨⟨Z440,(R (R Z4768 u26 26) u90 90),Z440,Z440⟩,⟨Z1381,Z5591,Z1381,Z1381⟩,⟨(R (R u109 (R Z2344 u105 105) 109) u125 125),Z6811,(R (R u109 (R Z2344 u105 105) 109) u125 125),(R (R u109 (R Z2344 u105 105) 109) u125 125)⟩,⟨Z3519,(R Z7407 u108 108),Z3519,Z3519⟩⟩,⟨⟨(R u14 Z656 14),(R Z5092 u84 84),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨Z1590,Z5842,Z1590,Z1590⟩,⟨Z2579,Z6934,Z2579,Z2579⟩,⟨Z3750,(R Z7582 u88 88),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4150 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z919,(R (R Z5330 u26 26) u90 90),Z919,Z919⟩,⟨Z1820,Z6422,Z1820,Z1820⟩,⟨(R (R u121 (R Z2964 u105 105) 121) u125 125),(R Z7096 u88 88),(R (R u121 (R Z2964 u105 105) 121) u125 125),(R (R u121 (R Z2964 u105 105) 121) u125 125)⟩⟩,⟨⟨(R Z295 u78 78),Z4399,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1129,Z5441,Z1129,Z1129⟩,⟨(R u104 Z2067 104),Z6741,(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨Z3352,Z7265,Z3352,Z3352⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4798 u26 26) u90 90),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5641,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u126 Z2391 126),(R Z6840 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3577,(R Z7447 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u7 Z723 7),(R Z5153 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5994,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2642 116),(R Z6967 u108 108),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3783,(R Z7619 u108 108),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4239,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z973,(R (R Z5352 u26 26) u90 90),Z973,Z973⟩,⟨Z1871,(R Z6522 u88 88),Z1871,Z1871⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z7122 u88 88),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4568,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1193,Z5488,Z1193,Z1193⟩,⟨Z2180,Z6764,Z2180,Z2180⟩,⟨Z3418,(R Z7303 u108 108),Z3418,Z3418⟩⟩,⟨⟨Z553,Z4852,Z553,Z553⟩,⟨Z1487,Z5691,Z1487,Z1487⟩,⟨(R u109 (R u107 Z2440 107) 109),Z6885,(R u109 (R u107 Z2440 107) 109),(R u109 (R u107 Z2440 107) 109)⟩,⟨Z3618,Z7495,Z3618,Z3618⟩⟩,⟨⟨(R u14 Z772 14),(R (R Z5207 u26 26) u90 90),(R u14 Z772 14),(R u14 Z772 14)⟩,⟨(R u65 Z1689 65),(R Z6059 u88 88),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7005 u108 108),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3830,(R (R Z7689 u28 28) u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4274 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1056,(R (R Z5376 u26 26) u90 90),Z1056,Z1056⟩,⟨(R Z1945 u40 40),(R Z6626 u119 119),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z7169 u108 108) u119 119),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z362 71),Z4691,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1282 u90 90),Z5522,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2255,Z6793,Z2255,Z2255⟩,⟨Z3471,(R Z7346 u88 88),Z3471,Z3471⟩⟩,⟨⟨Z586,(R Z5063 u84 84),Z586,Z586⟩,⟨Z1562,Z5738,Z1562,Z1562⟩,⟨(R (R Z2503 u108 108) u128 128),(R Z6906 u88 88),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3658,(R Z7525 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u1 Z814 1),Z5248,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1740,(R Z6154 u108 108),Z1740,Z1740⟩,⟨(R u62 Z2780 62),Z7055,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3877,(R Z7735 u28 28),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4042,(R (R Z7814 u108 108) u119 119),(R u65 Z19 65)⟩,⟨Z887,(R (R Z5315 u26 26) u90 90),Z887,Z887⟩,⟨Z1777,Z6370,Z1777,Z1777⟩,⟨(R u57 Z2942 57),Z7082,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4308 u26 26) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1098 u30 30),Z5419,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u7 Z1995 7),Z6725,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3318,(R Z7223 u108 108),Z3318,Z3318⟩⟩,⟨⟨Z470,Z4782,Z470,Z470⟩,⟨Z1389,Z5598,Z1389,Z1389⟩,⟨Z2348,(R Z6818 u88 88),Z2348,Z2348⟩,⟨Z3525,Z7416,Z3525,Z3525⟩⟩,⟨⟨(R (R u14 Z676 14) u30 30),(R Z5114 u84 84),(R (R u14 Z676 14) u30 30),(R (R u14 Z676 14) u30 30)⟩,⟨Z1595,Z5856,Z1595,Z1595⟩,⟨Z2585,Z6939,Z2585,Z2585⟩,⟨Z3756,(R Z7590 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4170 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z938,(R (R Z5336 u26 26) u90 90),Z938,Z938⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z6450 u88 88),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7101,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4416,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),Z5448,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R Z6747 u119 119),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3359,Z7280,Z3359,Z3359⟩⟩,⟨⟨(R u107 Z523 107),Z4832,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1461,Z5653,Z1461,Z1461⟩,⟨(R (R Z2423 u43 43) u45 45),(R (R Z6847 u28 28) u119 119),(R (R Z2423 u43 43) u45 45),(R (R Z2423 u43 43) u45 45)⟩,⟨Z3593,(R Z7457 u108 108),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z739 71),(R Z5177 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1635,(R Z6014 u108 108),Z1635,Z1635⟩,⟨(R u116 Z2649 116),Z6976,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3789,(R Z7636 u88 88),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4255 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5358 u26 26) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z1897 u45 45),(R Z6535 u28 28),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u121 Z3057 121),(R Z7131 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4587,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1205 u56 56),Z5498,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2187 u105 105),(R Z6768 u88 88),(R Z2187 u105 105),(R Z2187 u105 105)⟩,⟨Z3427,(R Z7310 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z561,Z4862,Z561,Z561⟩,⟨(R Z1497 u125 125),Z5697,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2454,Z6889,Z2454,Z2454⟩,⟨Z3633,Z7503,Z3633,Z3633⟩⟩,⟨⟨Z783,Z5216,Z783,Z783⟩,⟨(R u65 Z1701 65),Z6078,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2735,(R Z7023 u108 108),Z2735,Z2735⟩,⟨Z3859,(R Z7698 u88 88),Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4286 u26 26) u90 90),Z161,Z161⟩,⟨Z1067,(R (R Z5381 u26 26) u90 90),Z1067,Z1067⟩,⟨(R Z1950 u40 40),(R Z6650 u119 119),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7184 u108 108),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4720,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1363 u28 28),Z5531,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2259,Z6797,Z2259,Z2259⟩,⟨Z3491,(R Z7356 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R Z595 u108 108),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1574,Z5746,Z1574,Z1574⟩,⟨(R u57 Z2518 57),Z6918,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3668,Z7533,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z840 65),Z5262,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1749,Z6234,Z1749,Z1749⟩,⟨(R u62 Z2792 62),Z7059,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3881,(R (R Z7747 u28 28) u119 119),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4122 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z909,(R (R Z5321 u26 26) u90 90),Z909,Z909⟩,⟨(R Z1790 u43 43),Z6390,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z2947 57),Z7086,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z247,Z4332,Z247,Z247⟩,⟨Z1108,Z5425,Z1108,Z1108⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6732,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3323,(R Z7242 u88 88),Z3323,Z3323⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R (R Z4787 u26 26) u90 90),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1393,Z5607,Z1393,Z1393⟩,⟨(R u62 Z2365 62),Z6823,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3545,Z7427,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z707 7),(R Z5132 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1601,Z5871,Z1601,Z1601⟩,⟨Z2596,(R Z6949 u28 28),Z2596,Z2596⟩,⟨Z3760,(R (R Z7596 u28 28) u119 119),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4187 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z956,(R (R Z5341 u26 26) u90 90),Z956,Z956⟩,⟨(R u116 Z1847 116),(R Z6490 u119 119),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z3019 57),(R Z7108 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4516,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z5457,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2091 57),(R Z6753 u88 88),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3378,Z7293,Z3378,Z3378⟩⟩,⟨⟨(R u107 Z535 107),Z4838,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1472 u30 30),Z5662,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u109 Z2430 109),(R Z6852 u108 108),(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨Z3608,Z7468,Z3608,Z3608⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5196 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1655 u128 128),Z6031,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u116 Z2695 116),(R Z6986 u88 88),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3803,(R Z7646 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4260 u26 26) u90 90),Z88,Z88⟩,⟨Z1032,(R (R Z5363 u26 26) u90 90),Z1032,Z1032⟩,⟨Z1903,(R (R Z6554 u28 28) u108 108),Z1903,Z1903⟩,⟨Z3071,Z7146,Z3071,Z3071⟩⟩,⟨⟨Z334,Z4654,Z334,Z334⟩,⟨(R u57 Z1248 57),Z5509,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2235 107),Z6779,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3437,(R Z7322 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z573,Z4883,Z573,Z573⟩,⟨(R u126 Z1535 126),Z5710,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2477 u64 64),Z6893,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3644,(R Z7511 u119 119),Z3644,Z3644⟩⟩,⟨⟨Z803,Z5223,Z803,Z803⟩,⟨Z1717,Z6114,Z1717,Z1717⟩,⟨Z2745,Z7040,Z2745,Z2745⟩,⟨Z3863,(R Z7706 u88 88),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z165,(R (R Z4290 u26 26) u90 90),Z165,Z165⟩,⟨Z1074,(R (R Z5401 u26 26) u90 90),Z1074,Z1074⟩,⟨Z1955,(R (R Z6698 u108 108) u119 119),Z1955,Z1955⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7195,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4755 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1368,Z5544,Z1368,Z1368⟩,⟨(R Z2264 u43 43),(R Z6802 u108 108),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3503,(R Z7373 u108 108),Z3503,Z3503⟩⟩,⟨⟨Z599,(R (R (R Z5077 u26 26) u84 84) u90 90),Z599,Z599⟩,⟨Z1581,Z5770,Z1581,Z1581⟩,⟨(R u121 Z2542 121),Z6923,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3675,(R Z7548 u108 108),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z849 65),Z5270,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1756,Z6298,Z1756,Z1756⟩,⟨Z2843,(R Z7064 u108 108),Z2843,Z2843⟩,⟨Z3885,(R (R Z7755 u28 28) u108 108),Z3885,Z3885⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37221 ok37221)
