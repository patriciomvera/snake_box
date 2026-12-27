import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1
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
private def s36935 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244351) (lf 7305793448880598712356) (lf 90117)) (node (lf 12953329823) (lf 1117009263874179096) (lf 12953329823) (lf 12953329823)) (node (lf 97926681079912863791333380) (lf 1035945568885194804) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15504007363) (lf 828752500516749320) (lf 15504007363) (lf 15504007363))) (node (node (lf 79791760605864921497911300) (lf 3391859) (lf 7969903275824812474438) (lf 79791760605864921497911300)) (node (lf 10994466657705893576714) (lf 7527136358968959959068) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121509793849485) (lf 1035945568885194810) (lf 121509793849485) (lf 121509793849485)) (node (lf 16175177901) (lf 6125012663782550487052) (lf 16175177901) (lf 16175177901))) (node (node (lf 1187981) (lf 94567328596012) (lf 1187981) (lf 1187981)) (node (lf 106114751766673) (lf 963875879145439272) (lf 106114751766673) (lf 106114751766673)) (node (lf 119311307415701) (lf 134702523547656) (lf 119311307415701) (lf 119311307415701)) (node (lf 8121147495) (lf 7231871355800711905300) (lf 8121147495) (lf 8121147495))) (node (node (lf 48930482233353) (lf 131948911853592) (lf 48930482233353) (lf 48930482233353)) (node (lf 434221) (lf 8855401020266358947884) (lf 434221) (lf 434221)) (node (lf 121510733373595) (lf 1103512764146368586) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 7231844337501482516506) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597573) (lf 3162443) (lf 7305793449980110340134) (lf 1597573)) (node (lf 15235063971) (lf 918820090991149084) (lf 15235063971) (lf 15235063971)) (node (lf 47834058006599) (lf 100060390441014) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074083391570215076) (lf 7969759126551875895304) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1663115) (lf 3473791) (lf 1663115) (lf 1663115)) (node (lf 95119232770189) (lf 8486457122796149047324) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 1144019866924679232) (lf 7449862223) (lf 7449862223)) (node (lf 16175194287) (lf 828755799320117260) (lf 16175194287) (lf 16175194287))) (node (node (lf 10403111059) (lf 125351036878859) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 1026938369496236072) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151174) (lf 1103489670912180246) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781975) (lf 7969876226739257507860) (lf 16577781975) (lf 16577781975))) (node (node (lf 981871590588432522) (lf 112155286732824) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 140200686117047) (lf 1116992771199516724) (lf 140200686117047) (lf 140200686117047)) (node (lf 1810589) (lf 5534689829625983565832) (lf 1810589) (lf 1810589)) (node (lf 3227927) (lf 7305649331493499338784) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1409392645) (lf 3178841) (lf 7969849220534656024624) (lf 1409392645)) (node (lf 94569074278532) (lf 9150359765465805717532) (lf 94569074278532) (lf 94569074278532)) (node (lf 40136939708425) (lf 8855401025763917086774) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941383) (lf 7305793433487435923464) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 253969) (lf 4832034827) (lf 253969) (lf 253969)) (node (lf 7449485359) (lf 963864884028997672) (lf 7449485359) (lf 7449485359)) (node (lf 16174915729) (lf 963886874261880904) (lf 16174915729) (lf 16174915729)) (node (lf 16175194349) (lf 6493929535256949604372) (lf 16175194349) (lf 16175194349))) (node (node (lf 954848892909928580) (lf 126450682773515) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015777091735) (lf 1080958476085526572) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061571270) (lf 1103478676869480486) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2089087) (lf 6272631657866327261206) (lf 2089087) (lf 2089087))) (node (node (lf 990878240020267148) (lf 112155286781976) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 106115691389089) (lf 963875879145439284) (lf 106115691389089) (lf 106115691389089)) (node (lf 17114587355) (lf 5903633718300100444168) (lf 17114587355) (lf 17114587355)) (node (lf 3162407) (lf 7305766425083811184672) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1105927) (lf 3506533) (lf 909835988728627270) (lf 1105927)) (node (lf 127005875298467) (lf 7822239228152575868956) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198019) (lf 119852807815226) (lf 13893198019) (lf 13893198019)) (node (lf 16040960171) (lf 6493920523659648335884) (lf 16040960171) (lf 16040960171))) (node (node (lf 1433735) (lf 85771235573788) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 139646432870440) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 8043744303011894837332) (lf 14698569875) (lf 14698569875)) (node (lf 2023669) (lf 828750302298767380) (lf 2023669) (lf 2023669))) (node (node (lf 118209782145171) (lf 918820090991050776) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653868811560468630) (lf 864785691287486508) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426767385) (lf 134703463465030) (lf 66526426767385) (lf 66526426767385)) (node (lf 3227907) (lf 855785094336987158) (lf 3227907) (lf 3227907))) (node (node (lf 14966595743) (lf 1144019866924613656) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 954875276826345524) (lf 14161584323) (lf 14161584323)) (node (lf 1827033) (lf 7231817306008113594376) (lf 1827033) (lf 1827033)) (node (lf 3178801) (lf 7010528450110397169700) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 155655) (lf 3547567) (lf 7969759143044550311974) (lf 155655)) (node (lf 12953329809) (lf 1117010363385823256) (lf 12953329809) (lf 12953329809)) (node (lf 125908377247941) (lf 1035947767908483124) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 7969732104954111623176) (lf 1876069) (lf 1876069))) (node (node (lf 79174032212100) (lf 3408249) (lf 79174032212100) (lf 79174032212100)) (node (lf 11611234467) (lf 9371810766343270563868) (lf 11611234467) (lf 11611234467)) (node (lf 13758931085) (lf 1080983764853276730) (lf 13758931085) (lf 13758931085)) (node (lf 1957999) (lf 7969687071156861091852) (lf 1957999) (lf 1957999))) (node (node (lf 11879587985) (lf 100064886702132) (lf 11879587985) (lf 11879587985)) (node (lf 864788446912544912) (lf 112155286896680) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9002984002601856041108) (lf 1103500665089097736) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523800663) (lf 6494019607249497178132) (lf 8523800663) (lf 8523800663))) (node (node (lf 50031738724379) (lf 864785690750451736) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356244535) (lf 9371972904725949218860) (lf 35738356244535) (lf 35738356244535)) (node (lf 120410684874907) (lf 5460866824533992112136) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326221) (lf 6272631660065350516762) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1204363) (lf 3342667) (lf 828759099868315690) (lf 1204363)) (node (lf 12013887651) (lf 1026906483658653724) (lf 12013887651) (lf 12013887651)) (node (lf 98531217785703672605851654) (lf 1026920777309962294) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13208400238163494748198) (lf 7305703361494888349704) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 81000834017446539126980612) (lf 117656804573195) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577765) (lf 8412679153700431380508) (lf 130304007577765) (lf 130304007577765)) (node (lf 1958095) (lf 7896161332227578953792) (lf 1958095) (lf 1958095)) (node (lf 17114718439) (lf 7305703363693911605260) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161240211) (lf 136348502523956) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 1144039658134208552) (lf 1499191) (lf 1499191)) (node (lf 122610110881991) (lf 1103490770692259866) (lf 122610110881991) (lf 122610110881991)) (node (lf 206716307161176) (lf 8191264177221939052564) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 2214830107) (lf 125351036878872) (lf 2214830107) (lf 2214830107)) (node (lf 140200551833759) (lf 112155286782004) (lf 140200551833759) (lf 140200551833759)) (node (lf 1826911) (lf 6124985639985762959368) (lf 1826911) (lf 1826911)) (node (lf 3522841) (lf 7231871362397781671968) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 7969885249331675054128) (lf 4630683653)) (node (lf 1026915284114751620) (lf 85766739230748) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1477220814650114056) (lf 918839882200645690) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 9076870067985174806694) (lf 8781532959386884407304) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647199) (lf 117656804573208) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 1144008871808172072) (lf 4228243495) (lf 4228243495)) (node (lf 5839167571) (lf 1144030862041055304) (lf 5839167571) (lf 5839167571)) (node (lf 16175194289) (lf 7305586274501646270484) (lf 16175194289) (lf 16175194289))) (node (node (lf 116558702747780) (lf 136347495383051) (lf 116558702747780) (lf 116558702747780)) (node (lf 135802102669463) (lf 7896026213243641315372) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061472918) (lf 1103500667102363686) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1720444884563509310) (lf 7305649325995941199894) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2214846487) (lf 125351036928024) (lf 2214846487) (lf 2214846487)) (node (lf 106115624272048) (lf 1080969471201902644) (lf 106115624272048) (lf 106115624272048)) (node (lf 14967038111) (lf 6493929528659879837704) (lf 14967038111) (lf 14967038111)) (node (lf 3309863) (lf 8191237162221244547104) (lf 3309863) (lf 3309863)))) (node (node (node (lf 581639) (lf 3424615) (lf 972888582535184458) (lf 581639)) (node (lf 1035927981061849222) (lf 864776894657544220) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 136347495497786) (lf 42336231399437) (lf 42336231399437)) (node (lf 15235375275) (lf 7305577262904345001996) (lf 15235375275) (lf 15235375275))) (node (node (lf 1695919) (lf 3489988619) (lf 1695919) (lf 1695919)) (node (lf 62125695688745) (lf 1026920777309929512) (lf 62125695688745) (lf 62125695688745)) (node (lf 48933972254741) (lf 9150566961834990714964) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 8191075026037589147668) (lf 2023651) (lf 2023651))) (node (node (lf 963870385950048390) (lf 1026906483658555416) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 136352328261814) (lf 8412580083304722071596) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564384981) (lf 1103489673596534846) (lf 14564384981) (lf 14564384981)) (node (lf 3350935) (lf 999900282413105174) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 125351037042712) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 1035940071326974004) (lf 15235342531) (lf 15235342531)) (node (lf 14832836769) (lf 6125039683181291503624) (lf 14832836769) (lf 14832836769)) (node (lf 3309873) (lf 7010555471708161441828) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286739) (lf 3211591) (lf 855785095410728998) (lf 286739)) (node (lf 2885984291) (lf 1117019159478976536) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276964839618) (lf 1080989262411497524) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1603336999258325028) (lf 828753600028393480) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9664798852) (lf 3506553) (lf 9664798852) (lf 9664798852)) (node (lf 26941055131661) (lf 1026906483658915868) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 1117019159478976570) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438291535) (lf 7231844329804901122060) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1543675923) (lf 9060286516) (lf 1543675923) (lf 1543675923)) (node (lf 1080969475564880016) (lf 954875276826345512) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 52232775721031) (lf 1103490769752735756) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986667575) (lf 7969786154746709934100) (lf 7986667575) (lf 7986667575))) (node (node (lf 85232590957989897477251082) (lf 981879282806915096) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 69823350956063) (lf 864791188308672564) (lf 69823350956063) (lf 69823350956063)) (node (lf 990912328639266970) (lf 6124949611188743929864) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3260687) (lf 855785094605422618) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597587) (lf 3375445) (lf 7969849217236121141290) (lf 1597587)) (node (lf 29140078370853) (lf 774704901707366428) (lf 29140078370853) (lf 29140078370853)) (node (lf 127008023044291) (lf 7527136373262611120182) (lf 127008023044291) (lf 127008023044291)) (node (lf 16577847527) (lf 891813890416492552) (lf 16577847527) (lf 16577847527))) (node (node (lf 112711552868493) (lf 9060024344) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693907620) (lf 9372062967922403770396) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972615) (lf 8855401031261475225664) (lf 14966972615) (lf 14966972615)) (node (lf 17114718383) (lf 972878683977744396) (lf 17114718383) (lf 17114718383))) (node (node (lf 46731190542357) (lf 100064886734902) (lf 46731190542357) (lf 46731190542357)) (node (lf 11437260579116744491030) (lf 864785690750517292) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 135804250415255) (lf 134702523744288) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130777) (lf 6493974572352735019030) (lf 16712130777) (lf 16712130777))) (node (node (lf 88521223397525) (lf 139646432870424) (lf 88521223397525) (lf 88521223397525)) (node (lf 1144019871287591070) (lf 125351036928052) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 69825364418639) (lf 7010429355525432049672) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277083) (lf 7231916398394055458848) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221568645) (lf 3277151) (lf 972881985465417790) (lf 13221568645)) (node (lf 56628540153895) (lf 981870486713958428) (lf 56628540153895) (lf 56628540153895)) (node (lf 50033081294923) (lf 1026926274868150330) (lf 50033081294923) (lf 50033081294923)) (node (lf 16712081637) (lf 8191327221019652587528) (lf 16712081637) (lf 16712081637))) (node (node (lf 1187975) (lf 125353386082328) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 4832264232) (lf 11879702695) (lf 11879702695)) (node (lf 14430150867) (lf 1035947767908483144) (lf 14430150867) (lf 14430150867)) (node (lf 1974449) (lf 6125012668180596998164) (lf 1974449) (lf 1974449))) (node (node (lf 47832447000599) (lf 963886877550231636) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015642742935) (lf 918828887084318764) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882133) (lf 1103512761998884906) (lf 66526426882133) (lf 66526426882133)) (node (lf 140204243271902) (lf 7231871356900223533078) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 4228112411) (lf 139646432919576) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 116553870278708) (lf 1597507) (lf 1597507)) (node (lf 140202699612367) (lf 7305586267904576503816) (lf 140202699612367) (lf 140202699612367)) (node (lf 3522857) (lf 8781623044573571514400) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1630343) (lf 3285391) (lf 7969876249829001691198) (lf 1630343)) (node (lf 22542605918217) (lf 963856087936090140) (lf 22542605918217) (lf 22542605918217)) (node (lf 182524098150412) (lf 1035940071326974010) (lf 182524098150412) (lf 182524098150412)) (node (lf 129757540335786) (lf 8781316788803793485836) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 2214731789) (lf 9328607272) (lf 2214731789) (lf 2214731789)) (node (lf 62126769446953) (lf 4832313384) (lf 62126769446953) (lf 62126769446953)) (node (lf 1531270608053633044) (lf 9371927891819419615318) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859763) (lf 828752501322055700) (lf 1859763) (lf 1859763))) (node (node (lf 13745439023113) (lf 1144000075715018776) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576050203) (lf 954857684640268332) (lf 34638576050203) (lf 34638576050203)) (node (lf 136354006221012) (lf 1103500669115629636) (lf 136354006221012) (lf 136354006221012)) (node (lf 3383707) (lf 7969876227838769135638) (lf 3383707) (lf 3383707))) (node (node (lf 35736342749213) (lf 1026932871938015256) (lf 35736342749213) (lf 35736342749213)) (node (lf 1613893) (lf 981901273039798324) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 7231844327605877866504) (lf 1859683) (lf 1859683)) (node (lf 3522869) (lf 7969786163542802956324) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 972878685722574886) (lf 1106053)) (node (lf 6644097059) (lf 85765396955164) (lf 6644097059) (lf 6644097059)) (node (lf 8412670172895966150788) (lf 1144040757645852724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369789605) (lf 7969741112153366380552) (lf 15369789605) (lf 15369789605))) (node (node (lf 614411) (lf 3416479) (lf 614411) (lf 614411)) (node (lf 11068262641749675245580) (lf 8412634117704157593628) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6375989323) (lf 963875879145504832) (lf 6375989323) (lf 6375989323)) (node (lf 13503584176538181550126) (lf 828752500785184780) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10134659219) (lf 116553870114827) (lf 10134659219) (lf 10134659219)) (node (lf 3959857203) (lf 981901273039798312) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470487) (lf 1103490770289606676) (lf 52232641470487) (lf 52232641470487)) (node (lf 16712130743) (lf 972878684514615316) (lf 16712130743) (lf 16712130743))) (node (node (lf 711654513434574986) (lf 100059182432280) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 96114251527134608588390430) (lf 981884780365135924) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 14832853197) (lf 7231754255613330292744) (lf 14832853197) (lf 14832853197)) (node (lf 3195157) (lf 7969885237237047148570) (lf 3195157) (lf 3195157)))) (node (node (node (lf 872488965) (lf 3490133) (lf 891813893100847152) (lf 872488965)) (node (lf 88253503491431971867082756) (lf 7822194192156302082076) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1035945575395639430) (lf 1144014369366540342) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 1071957875511640072) (lf 16577781927) (lf 16577781927))) (node (node (lf 7526974222789667537028) (lf 100064618266648) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1433647) (lf 864785690750451752) (lf 1433647) (lf 1433647)) (node (lf 16174932173) (lf 8855473088855513284672) (lf 16174932173) (lf 16174932173)) (node (lf 1974385) (lf 8191246158425383026700) (lf 1974385) (lf 1974385))) (node (node (lf 83418980732527781374738436) (lf 112155286781963) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 105015777091763) (lf 963864884029063212) (lf 105015777091763) (lf 105015777091763)) (node (lf 135804653068487) (lf 1103503965234642976) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007277) (lf 7305631311597431685142) (lf 2007277) (lf 2007277))) (node (node (lf 121506840682637) (lf 954863182198259736) (lf 121506840682637) (lf 121506840682637)) (node (lf 4362592305) (lf 139646432919604) (lf 4362592305) (lf 4362592305)) (node (lf 12913288357382309134366) (lf 7969660047360073564168) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3244321) (lf 882806692772347936) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074183301) (lf 3375461) (lf 909834889216999492) (lf 11074183301)) (node (lf 88859811120685952419553286) (lf 1116978477548339228) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12175256455500754599946) (lf 1144019866924613690) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16644882660) (lf 5903624713299868942348) (lf 16644882660) (lf 16644882660))) (node (node (lf 1302667) (lf 139647037456408) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 119852807651368) (lf 12819226795) (lf 12819226795)) (node (lf 14698602707) (lf 9371900864724097204300) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 7969687075554907602964) (lf 811091) (lf 811091))) (node (node (lf 84023517546408279848181766) (lf 819740897712504856) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 9076653869361651925158) (lf 1026915279751823404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526426882073) (lf 1103500667773452336) (lf 66526426882073) (lf 66526426882073)) (node (lf 1148553160883421374) (lf 7969759134248457289750) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6375858207) (lf 963875879145439256) (lf 6375858207) (lf 6375858207)) (node (lf 5570617411) (lf 126450682888244) (lf 5570617411) (lf 5570617411)) (node (lf 9371950412022486253726) (lf 6051225685288554807304) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3309867) (lf 7231871364596804927524) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40134926016521) (lf 3441009) (lf 8191246189211708604484) (lf 40134926016521)) (node (lf 1333091880732491784) (lf 1080949679992553500) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 13758980237) (lf 1080980466318344250) (lf 13758980237) (lf 13758980237)) (node (lf 1941709) (lf 7231799293808627335180) (lf 1941709) (lf 1941709))) (node (node (lf 3288604689) (lf 126452897726504) (lf 3288604689) (lf 3288604689)) (node (lf 91882494649641645491159056) (lf 119852807700520) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 121510330785941) (lf 1103466580228128776) (lf 121510330785941) (lf 121510330785941)) (node (lf 2007269) (lf 8191093040436098662420) (lf 2007269) (lf 2007269))) (node (node (lf 48929945346057) (lf 105557411561496) (lf 48929945346057) (lf 48929945346057)) (node (lf 483357) (lf 8855392013067104190508) (lf 483357) (lf 483357)) (node (lf 1558297154224275482) (lf 1103503967784779846) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260681) (lf 8191246163922941165590) (lf 3260681) (lf 3260681))) (node (node (lf 10625612834976808796176) (lf 981901273039798296) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 55530505183301) (lf 1117009263874179124) (lf 55530505183301) (lf 55530505183301)) (node (lf 1876195) (lf 8781370829800298774536) (lf 1876195) (lf 1876195)) (node (lf 3473719) (lf 972878685588357156) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 155653) (lf 3277119) (lf 7969876235535350530084) (lf 155653)) (node (lf 106113677893777) (lf 1144030862041055256) (lf 106113677893777) (lf 106113677893777)) (node (lf 97926681115941660810297348) (lf 1117010363385823284) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504007331) (lf 7010501413119470108680) (lf 15504007331) (lf 15504007331))) (node (node (lf 79791760605869319544422404) (lf 3506547) (lf 8191327255104513048646) (lf 79791760605869319544422404)) (node (lf 10994520702001000833034) (lf 7822284264148849655836) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 130305886871693) (lf 1117010363385823290) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906676941) (lf 828747003226963980) (lf 15906676941) (lf 15906676941))) (node (node (lf 10805715081) (lf 864785695783780396) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607917) (lf 1026926274868150312) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510330671253) (lf 1103489669972656136) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147479) (lf 7305658332095684329492) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330573015638421454868) (lf 136347495235608) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 434205) (lf 9371909854331165917228) (lf 434205) (lf 434205)) (node (lf 122610245066955) (lf 1103503968992739416) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 7305631313796454940698) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204359) (lf 3195211) (lf 7969876236634862157862) (lf 1204359)) (node (lf 11476983971) (lf 954848888546983964) (lf 11476983971) (lf 11476983971)) (node (lf 56630151028807) (lf 918834384642457654) (lf 56630151028807) (lf 56630151028807)) (node (lf 1892455) (lf 828759097586614280) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 9059893259) (lf 1155085) (lf 1155085)) (node (lf 130303739125925) (lf 8855392004271011168284) (lf 130303739125925) (lf 130303739125925)) (node (lf 1695947) (lf 8412634137495366893632) (lf 1695947) (lf 1695947)) (node (lf 140203907735783) (lf 7969759128750899150860) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013723795) (lf 125353654517812) (lf 12013723795) (lf 12013723795)) (node (lf 100067571941522) (lf 1080981565829988392) (lf 100067571941522) (lf 100067571941522)) (node (lf 103367511432038939215151126) (lf 1103490770423824406) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577781943) (lf 8191237155624174780436) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 116553870114840) (lf 1286173) (lf 1286173)) (node (lf 140200686117039) (lf 1144014369366392884) (lf 140200686117039) (lf 140200686117039)) (node (lf 14832804045) (lf 5682263782215928414216) (lf 14832804045) (lf 14832804045)) (node (lf 3277079) (lf 7969732118148251156512) (lf 3277079) (lf 3277079)))) (node (node (node (lf 2483134469) (lf 3227993) (lf 7305793455477668479024) (lf 2483134469)) (node (lf 125355869642914) (lf 819740897712701468) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166964745) (lf 9371909859828724056118) (lf 48933166964745) (lf 48933166964745)) (node (lf 135805726941351) (lf 7453367386077380771848) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 385041) (lf 112159246352408) (lf 385041) (lf 385041)) (node (lf 3154468903) (lf 981879282806915112) (lf 3154468903) (lf 3154468903)) (node (lf 1974417) (lf 981901273039798344) (lf 1974417) (lf 1974417)) (node (lf 16175194349) (lf 828744804740546580) (lf 16175194349) (lf 16175194349))) (node (node (lf 116558702747794) (lf 131948912001035) (lf 116558702747794) (lf 116558702747794)) (node (lf 135802505339063) (lf 1116987273641361452) (lf 135802505339063) (lf 135802505339063)) (node (lf 8191327264458147414166) (lf 134702523793446) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 69826438225983) (lf 6493992586751244533782) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 990879889489035404) (lf 116553870163992) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 106115691323553) (lf 981890277923356724) (lf 106115691323553) (lf 106115691323553)) (node (lf 14967070879) (lf 6051207670890045292552) (lf 14967070879) (lf 14967070879)) (node (lf 3211559) (lf 7969849211738563002400) (lf 3211559) (lf 3211559)))) (node (node (node (lf 73735) (lf 3539301) (lf 972886383511928902) (lf 73735)) (node (lf 127005875364007) (lf 7896026204447548293148) (lf 127005875364007) (lf 127005875364007)) (node (lf 14698504387) (lf 125351037042746) (lf 14698504387) (lf 14698504387)) (node (lf 16040878283) (lf 828743704692031500) (lf 16040878283) (lf 16040878283))) (node (node (lf 1695879) (lf 954848888546885643) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 100059450884136) (lf 1450033) (lf 1450033)) (node (lf 8043744303020015894674) (lf 8486466160781729382484) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2007267) (lf 7231844334202947633172) (lf 2007267) (lf 2007267))) (node (node (lf 118209782210711) (lf 954848888546885656) (lf 118209782210711) (lf 118209782210711)) (node (lf 136902151184567) (lf 7527136367765052981292) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691760790363645214744) (lf 134704671424600) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3252619) (lf 882806692101259286) (lf 3252619) (lf 3252619))) (node (node (lf 10671579287) (lf 112155286896664) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 963882476215304244) (lf 15235326147) (lf 15235326147)) (node (lf 14967054497) (lf 7305604282303086018568) (lf 14967054497) (lf 14967054497)) (node (lf 3211569) (lf 7305676355290286866468) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 155659) (lf 3195205) (lf 828759099599880230) (lf 155659)) (node (lf 864779649745649808) (lf 1144031961552699416) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 117111747289221) (lf 1080983764853276724) (lf 117111747289221) (lf 117111747289221)) (node (lf 55531981545509) (lf 8191093033839028895752) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 79174032212100) (lf 3424633) (lf 79174032212100) (lf 79174032212100)) (node (lf 783720904639398026) (lf 918820090991411228) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14832738445) (lf 1117012562409111610) (lf 14832738445) (lf 14832738445)) (node (lf 69826572574823) (lf 6051252709085342334988) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1319057) (lf 3892740107) (lf 1319057) (lf 1319057)) (node (lf 1080969475564880044) (lf 116553870278696) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 9003002017000365523092) (lf 1103503963624030216) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800631) (lf 7969759133148945661972) (lf 8523800631) (lf 8523800631))) (node (node (lf 50031738740763) (lf 94562832187416) (lf 50031738740763) (lf 50031738740763)) (node (lf 69823350956091) (lf 8855473077860397006892) (lf 69823350956091) (lf 69823350956091)) (node (lf 999920078253867210) (lf 5682227753418909384712) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162383) (lf 6493992588950267789338) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1335435) (lf 3391821) (lf 7969786166841337839658) (lf 1335435)) (node (lf 15235113123) (lf 1144000075715117084) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821732469624815622) (lf 1080963973643714614) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911075) (lf 7969786148149640167432) (lf 16040911075) (lf 16040911075))) (node (node (lf 86321394720901) (lf 85770966892568) (lf 86321394720901) (lf 86321394720901)) (node (lf 130304007577741) (lf 8486466129995403804700) (lf 130304007577741) (lf 130304007577741)) (node (lf 13893198023) (lf 8412670166292385923136) (lf 13893198023) (lf 13893198023)) (node (lf 16040911055) (lf 7969786150348663422988) (lf 16040911055) (lf 16040911055))) (node (node (lf 7748434236364146507923) (lf 136347495333899) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307680295) (lf 1144046255204073512) (lf 34638307680295) (lf 34638307680295)) (node (lf 122610110881943) (lf 1103500666297057306) (lf 122610110881943) (lf 122610110881943)) (node (lf 25233924214) (lf 8191327227616722354196) (lf 25233924214) (lf 25233924214))) (node (node (lf 15944730714125) (lf 126450682724376) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144030826654) (lf 116553870164020) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 52232909938767) (lf 6272559592575707807752) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162395) (lf 7305658338692754096160) (lf 3162395) (lf 3162395)))) (node (node (node (lf 9463472261) (lf 3440987) (lf 8191246178216592326704) (lf 9463472261)) (node (lf 125355869642884) (lf 918820090991247388) (lf 125355869642884) (lf 125355869642884)) (node (lf 1477229061188665352) (lf 954868679756480570) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 16175128805) (lf 7969885227341442498568) (lf 16175128805) (lf 16175128805))) (node (node (lf 647215) (lf 119855827861528) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 100059182432296) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 981902372551442504) (lf 6107603027) (lf 6107603027)) (node (lf 1974509) (lf 7969669061156398088212) (lf 1974509) (lf 1974509))) (node (node (lf 1237015) (lf 139646432919563) (lf 1237015) (lf 1237015)) (node (lf 105015642841255) (lf 8412535047308448284716) (lf 105015642841255) (lf 105015642841255)) (node (lf 9076798001593970114710) (lf 1103503965637296166) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140204310388959) (lf 7969732112650693017622) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 4228128799) (lf 126450682773528) (lf 4228128799) (lf 4228128799)) (node (lf 106115624272032) (lf 1116998268757737524) (lf 106115624272032) (lf 106115624272032)) (node (lf 17114587343) (lf 828744803935240200) (lf 17114587343) (lf 17114587343)) (node (lf 3326247) (lf 7453376406470775062560) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1122439) (lf 3457383) (lf 999917876880851032) (lf 1122439)) (node (lf 1035927981531652230) (lf 85766739279900) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 182524098199620) (lf 139646433034298) (lf 182524098199620) (lf 182524098199620)) (node (lf 130857723248842) (lf 7453151215494289850380) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 7600842271574581133446) (lf 9328558120) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 35737416605737) (lf 1035927976698888232) (lf 35737416605737) (lf 35737416605737)) (node (lf 1531272257522516036) (lf 8855464092651374805076) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023635) (lf 6125057704176870785044) (lf 2023635) (lf 2023635))) (node (node (lf 963870386419851398) (lf 1035913683047514136) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 16644513974) (lf 8486367059599694495788) (lf 16644513974) (lf 16644513974)) (node (lf 136903762043093) (lf 1103500668712976446) (lf 136903762043093) (lf 136903762043093)) (node (lf 3482023) (lf 7305766419586253045782) (lf 3482023) (lf 3482023))) (node (node (lf 14966579351) (lf 136347495497752) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 1117004865827602484) (lf 14161633475) (lf 14161633475)) (node (lf 1810593) (lf 6493974564656153624584) (lf 1810593) (lf 1810593)) (node (lf 3391797) (lf 7231916400593078714404) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548883) (lf 3227975) (lf 882806693175001126) (lf 548883)) (node (lf 6644080675) (lf 1144040757645852696) (lf 6644080675) (lf 6644080675)) (node (lf 954875284410613892) (lf 1117018059967332404) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1603336999258325028) (lf 7010510420318724866056) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 106507) (lf 3539321) (lf 106507) (lf 106507)) (node (lf 24741897609229) (lf 1035913683047874588) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 1144046255204073530) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826438291503) (lf 7305631306099873546252) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1812111379) (lf 4832264203) (lf 1812111379) (lf 1812111379)) (node (lf 1080969475564863632) (lf 1026932871938015272) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 52232775720983) (lf 1103503963892465676) (lf 52232775720983) (lf 52232775720983)) (node (lf 17114800375) (lf 855785094202769428) (lf 17114800375) (lf 17114800375))) (node (node (lf 85232590957989897410068490) (lf 1026915279751708696) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 100060390408244) (lf 69823216705591) (lf 69823216705591)) (node (lf 999919527894007962) (lf 6272523563778688778248) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293455) (lf 882806692369694746) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597603) (lf 3391829) (lf 7969885246033140170794) (lf 1597603)) (node (lf 55528357437477) (lf 7084324429206577840156) (lf 55528357437477) (lf 55528357437477)) (node (lf 127008023109831) (lf 7896071254737473241142) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 909828288926007304) (lf 16040911047) (lf 16040911047))) (node (node (lf 95118293049477) (lf 2684551179) (lf 95118293049477) (lf 95118293049477)) (node (lf 1062946280693907596) (lf 94561490010152) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714439) (lf 9371909865326282195008) (lf 16040714439) (lf 16040714439)) (node (lf 140203773452495) (lf 7305793435686459179020) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46732801155093) (lf 105557411708939) (lf 46732801155093) (lf 46732801155093)) (node (lf 11437512784544503578662) (lf 94562832252972) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122609976631495) (lf 1103489671583268896) (lf 122609976631495) (lf 122609976631495)) (node (lf 16712130745) (lf 828750302432985110) (lf 16712130745) (lf 16712130745))) (node (node (lf 88521223397517) (lf 100059450884120) (lf 88521223397517) (lf 88521223397517)) (node (lf 9371810785588483047582) (lf 126450682773556) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 69825364418591) (lf 7231790284410349322248) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293467) (lf 7305703374689027883040) (lf 3293467) (lf 3293467)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 999903583229689918) (lf 10000375941)) (node (lf 30239724199971) (lf 1026906483658752028) (lf 30239724199971) (lf 30239724199971)) (node (lf 99739700883462732043010058) (lf 1035933474257109050) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355549855972) (lf 8781623031379431981064) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1302673) (lf 126452897726488) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 112155286732840) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 1117018059967332424) (lf 14698586323) (lf 14698586323)) (node (lf 974947) (lf 828747003763834900) (lf 974947) (lf 974947))) (node (node (lf 84022336846697872777953286) (lf 1144031961552699403) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 135802505322663) (lf 954857684640153644) (lf 135802505322663) (lf 135802505322663)) (node (lf 48934106603545) (lf 134702523875376) (lf 48934106603545) (lf 48934106603545)) (node (lf 140204243271870) (lf 7305658333195195957270) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6375596059) (lf 105557948629016) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 117653516124212) (lf 4765294659) (lf 4765294659)) (node (lf 140202699612319) (lf 7969669054559328321544) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162411) (lf 6272640672762163413028) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3309935) (lf 8191237178713918963774) (lf 1122313)) (node (lf 26940786663433) (lf 981870486714007580) (lf 26940786663433) (lf 26940786663433)) (node (lf 13758980293) (lf 1144026463994478650) (lf 13758980293) (lf 13758980293)) (node (lf 130857051963562) (lf 6051207673089068548108) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 3288473613) (lf 9060286504) (lf 3288473613) (lf 3288473613)) (node (lf 91880723694654925561987088) (lf 112155286781992) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1531272257522401300) (lf 1103458883646619656) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1728691) (lf 7010501419716539875348) (lf 1728691) (lf 1728691))) (node (node (lf 48929945346069) (lf 94560953106456) (lf 48929945346069) (lf 48929945346069)) (node (lf 532539) (lf 963864884029227052) (lf 532539) (lf 532539)) (node (lf 1794139) (lf 1103503967650562116) (lf 1794139) (lf 1794139)) (node (lf 3178761) (lf 8191237156723686408214) (lf 3178761) (lf 3178761))) (node (node (lf 35736342732825) (lf 1117004865827602456) (lf 35736342732825) (lf 35736342732825)) (node (lf 42336097181763) (lf 1026937269984591924) (lf 42336097181763) (lf 42336097181763)) (node (lf 6913040483) (lf 7305631303900850290696) (lf 6913040483) (lf 6913040483)) (node (lf 3359031) (lf 855785095276511268) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3408201) (lf 999900283486847014) (lf 1138821)) (node (lf 11208532131) (lf 819740897712603164) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276964839556) (lf 1117024657037197364) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906676933) (lf 8781397851398063046664) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155211) (lf 3359103) (lf 1155211) (lf 1155211)) (node (lf 97318390292645) (lf 7896161312436369653788) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 1026926274868215872) (lf 7449731147) (lf 7449731147)) (node (lf 16175194343) (lf 7969732107153134878732) (lf 16175194343) (lf 16175194343))) (node (node (lf 10403094675) (lf 116557561364532) (lf 10403094675) (lf 10403094675)) (node (lf 3959873587) (lf 1026937269984591912) (lf 3959873587) (lf 3959873587)) (node (lf 47834326425623) (lf 1103469879702585366) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114783975) (lf 999900282278887444) (lf 17114783975) (lf 17114783975))) (node (node (lf 8043492070650799079562) (lf 3892740120) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 96114251522628260181950494) (lf 1026920777309929524) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 14832853149) (lf 7305541231908302716936) (lf 14832853149) (lf 14832853149)) (node (lf 3227925) (lf 6125057710773940551712) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409359877) (lf 3539285) (lf 972878686393663536) (lf 1409359877)) (node (lf 88255274378863047984037892) (lf 7895981168451274506268) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035945575865442438) (lf 9371864823832450269238) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 15503777959) (lf 7231979435594699227144) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046280383705464964) (lf 9328607256) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288719403) (lf 94562832187432) (lf 3288719403) (lf 3288719403)) (node (lf 1974479) (lf 9372026958916594040896) (lf 1974479) (lf 1974479)) (node (lf 24696987758) (lf 5903633724897170210836) (lf 24696987758) (lf 24696987758))) (node (node (lf 117108525670547) (lf 116553870163979) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957927) (lf 981879282806980652) (lf 101717107957927) (lf 101717107957927)) (node (lf 122609976533143) (lf 134702523777060) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007261) (lf 7969714098252183502870) (lf 2007261) (lf 2007261))) (node (node (lf 720662262378037388) (lf 1144014369366392856) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356162593) (lf 105557948629044) (lf 35738356162593) (lf 35738356162593)) (node (lf 105785658223678075989245982) (lf 8191020976244990836744) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3277089) (lf 891813892027105312) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221666949) (lf 3391845) (lf 972885284000301124) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 1144000075715215388) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416455883) (lf 112155286896698) (lf 120410416455883) (lf 120410416455883)) (node (lf 16644964582) (lf 6051198665889813790732) (lf 16644964582) (lf 16644964582))) (node (node (lf 1433739) (lf 85765396856843) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 125351036878888) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 8486466156383682871372) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 8191048004439824875540) (lf 811059) (lf 811059))) (node (node (lf 84023517546408279781031942) (lf 85765799510040) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 1035922479140782124) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426865737) (lf 1103503966308384816) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162371) (lf 828759098526138390) (lf 3162371) (lf 3162371))) (node (node (lf 10805829787) (lf 1026926274868150296) (lf 10805829787) (lf 10805829787)) (node (lf 6644359235) (lf 131948912115764) (lf 6644359235) (lf 6644359235)) (node (lf 14967087321) (lf 6125012661583527231496) (lf 14967087321) (lf 14967087321)) (node (lf 3326251) (lf 7305658340891777351716) (lf 3326251) (lf 3326251)))) (node (node (node (lf 40134926082057) (lf 3457393) (lf 7969903274725300846660) (lf 40134926082057)) (node (lf 1400875) (lf 1116978477548388380) (lf 1400875) (lf 1400875)) (node (lf 121509793849541) (lf 1117009263874179130) (lf 121509793849541) (lf 121509793849541)) (node (lf 1941677) (lf 7305586270103599759372) (lf 1941677) (lf 1941677))) (node (node (lf 9731940489) (lf 94561490010123) (lf 9731940489) (lf 9731940489)) (node (lf 106114751783085) (lf 131948912001064) (lf 106114751783085) (lf 106114751783085)) (node (lf 117112149942421) (lf 1103469878763061256) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007253) (lf 6494001592850987663380) (lf 2007253) (lf 2007253))) (node (node (lf 18143619751945) (lf 4832165912) (lf 18143619751945) (lf 18143619751945)) (node (lf 532533) (lf 9150539918246993887276) (lf 532533) (lf 532533)) (node (lf 1558295504352788506) (lf 1103512763877933126) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293449) (lf 6051252716781923729434) (lf 3293449) (lf 3293449))) (node (node (lf 10625612834976808763408) (lf 1026937269984591896) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 55531042054213) (lf 1144030862041055284) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369789635) (lf 6125057697579801018376) (lf 15369789635) (lf 15369789635)) (node (lf 3522871) (lf 1071957877390688292) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 286725) (lf 3309887) (lf 7969885242734605287460) (lf 286725)) (node (lf 10805813393) (lf 1026938369496236056) (lf 10805813393) (lf 10805813393)) (node (lf 117111747289283) (lf 1144031961552699444) (lf 117111747289283) (lf 117111747289283)) (node (lf 1859779) (lf 7231862342004387381256) (lf 1859779) (lf 1859779))) (node (node (lf 79791760605869320014209030) (lf 3252619) (lf 8781623065464292442182) (lf 79791760605869320014209030)) (node (lf 10994520702000933650442) (lf 8855301932278463594524) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 14832738501) (lf 1144031961552699450) (lf 14832738501) (lf 14832738501)) (node (lf 15906676909) (lf 7231817308207136849932) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456905) (lf 1144008872681259052) (lf 11879456905) (lf 11879456905)) (node (lf 132503030833297) (lf 1035933474257109032) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834406084) (lf 1103490769484300296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147447) (lf 7969741118750436147220) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573011789929414664) (lf 94561490010136) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 368669) (lf 8855419034664868462636) (lf 368669) (lf 368669)) (node (lf 122610245066907) (lf 1103512765085892696) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260685) (lf 7969714100451206758426) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335431) (lf 3244363) (lf 8191237165519779430438) (lf 1335431)) (node (lf 12013854883) (lf 963856087935942684) (lf 12013854883) (lf 12013854883)) (node (lf 56630687899719) (lf 963870381587251254) (lf 56630687899719) (lf 56630687899719)) (node (lf 61029808136231) (lf 7010555456314998652936) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 80999653353768227677749252) (lf 85771235328007) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130303739125901) (lf 9150539909450900865052) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695943) (lf 8855355995265201438784) (lf 1695943) (lf 1695943)) (node (lf 140203907735759) (lf 828759097855049740) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14161207443) (lf 126450682724363) (lf 14161207443) (lf 14161207443)) (node (lf 3557072917) (lf 1035953265466703912) (lf 3557072917) (lf 3557072917)) (node (lf 119311441748167) (lf 1103500666028621846) (lf 119311441748167) (lf 119311441748167)) (node (lf 16577650871) (lf 7969885233938512265236) (lf 16577650871) (lf 16577650871))) (node (node (lf 18143888236565) (lf 117653515960344) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117023) (lf 105557411708980) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832803997) (lf 5903624711100845686792) (lf 14832803997) (lf 14832803997)) (node (lf 3293463) (lf 6494001599448057430048) (lf 3293463) (lf 3293463)))) (node (node (node (lf 4630618117) (lf 3277145) (lf 7969876242132420296752) (lf 4630618117)) (node (lf 1026915284114751620) (lf 85765799706652) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 8855464076158700388406) (lf 48933166948361) (lf 48933166948361)) (node (lf 131407143297191) (lf 7969876220142187741192) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 647185) (lf 116557292929048) (lf 647185) (lf 647185)) (node (lf 4228243499) (lf 1026915279751708712) (lf 4228243499) (lf 4228243499)) (node (lf 131955221430416) (lf 1080980466318344264) (lf 131955221430416) (lf 131955221430416)) (node (lf 1974511) (lf 7010438369321756573716) (lf 1974511) (lf 1974511))) (node (node (lf 116558232961156) (lf 131950724382778) (lf 116558232961156) (lf 116558232961156)) (node (lf 101717107859607) (lf 1144008871808237612) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 1103489671985922086) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1720444884563640414) (lf 828752501456273430) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1302559) (lf 117653516009496) (lf 1302559) (lf 1302559)) (node (lf 106115288670369) (lf 1026926274868150324) (lf 106115288670369) (lf 106115288670369)) (node (lf 14967038159) (lf 6124994647185017716744) (lf 14967038159) (lf 14967038159)) (node (lf 3227943) (lf 7305793446681575456800) (lf 3227943) (lf 3227943)))) (node (node (node (lf 188423) (lf 3359079) (lf 999907981276201030) (lf 188423)) (node (lf 819750800901554310) (lf 8412535038512355262492) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8043708269824413548682) (lf 126450682888250) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040878251) (lf 7010429357724455305228) (lf 16040878251) (lf 16040878251))) (node (node (lf 1433759) (lf 954848892238331932) (lf 1433759) (lf 1433759)) (node (lf 26941189365801) (lf 864791188308672552) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 9150548947436481200212) (lf 1744981) (lf 1744981)) (node (lf 2007251) (lf 7305631310497920057364) (lf 2007251) (lf 2007251))) (node (node (lf 819742003734659206) (lf 963856087935844376) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12886417590) (lf 7822284272944942678060) (lf 12886417590) (lf 12886417590)) (node (lf 103972048106303450790821912) (lf 134705074077790) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3293443) (lf 891813891356016662) (lf 3293443) (lf 3293443))) (node (node (lf 12819095707) (lf 116553870278680) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 981896874993221684) (lf 13624729795) (lf 13624729795)) (node (lf 1826977) (lf 7969687068957837836296) (lf 1826977) (lf 1826977)) (node (lf 3244337) (lf 7969759141945038684196) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286731) (lf 3342661) (lf 7305703377987562766374) (lf 286731)) (node (lf 1335331) (lf 1117018059967332376) (lf 1335331) (lf 1335331)) (node (lf 125907840311429) (lf 1117012562409111604) (lf 125907840311429) (lf 125907840311429)) (node (lf 195719848542276) (lf 8781388844198808289288) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 9195012228) (lf 3449251) (lf 9195012228) (lf 9195012228)) (node (lf 1417261) (lf 954848888547246108) (lf 1417261) (lf 1417261)) (node (lf 15906480269) (lf 1117018059967332410) (lf 15906480269) (lf 15906480269)) (node (lf 62129856897071) (lf 6125039685380314759180) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1450129) (lf 9328607284) (lf 1450129) (lf 1450129)) (node (lf 1080961229026328720) (lf 125351037042728) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9003002018649834291348) (lf 1103512759717183496) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7986798679) (lf 828759098391920660) (lf 7986798679) (lf 7986798679))) (node (node (lf 85231410240267290920763402) (lf 954857684640038936) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956087) (lf 9372026947921477763116) (lf 69823350956087) (lf 69823350956087)) (node (lf 999920078253867162) (lf 5903588682303826657288) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3211535) (lf 828753601236353050) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597579) (lf 3457357) (lf 882806693443436586) (lf 1597579)) (node (lf 1351717) (lf 774704901304713244) (lf 1351717) (lf 1351717)) (node (lf 98531217821735768226848774) (lf 1116992771199549494) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007367) (lf 855785093397463048) (lf 15504007367) (lf 15504007367))) (node (node (lf 95117487743109) (lf 85763786211339) (lf 95117487743109) (lf 95117487743109)) (node (lf 130303739076749) (lf 9150548916650155622428) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972619) (lf 8855392024062220468288) (lf 14966972619) (lf 14966972619)) (node (lf 16040911023) (lf 882806691430170636) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 139646432870411) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 819749693805723692) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804250415303) (lf 1103473178908606496) (lf 135804250415303) (lf 135804250415303)) (node (lf 206716307161176) (lf 7969687076654419230742) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 18143888187405) (lf 131948911951896) (lf 18143888187405) (lf 18143888187405)) (node (lf 1144019871287656622) (lf 117653516009524) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 69825364451415) (lf 6493920521460625080328) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195163) (lf 7969741125347505913888) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000343173) (lf 3162463) (lf 882809992917844030) (lf 10000343173)) (node (lf 1368103) (lf 954848888547082268) (lf 1368103) (lf 1368103)) (node (lf 1477229061188648968) (lf 963875879145439290) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 16711999717) (lf 8191246156226359771144) (lf 16711999717) (lf 16711999717))) (node (node (lf 81605370723245044590002182) (lf 119852807421963) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 3892740136) (lf 7449600047) (lf 7449600047)) (node (lf 5704933395) (lf 1117010363385823304) (lf 5704933395) (lf 5704933395)) (node (lf 16175177905) (lf 8191029990041315360788) (lf 16175177905) (lf 16175177905))) (node (node (lf 30238650343447) (lf 116553870278663) (lf 30238650343447) (lf 30238650343447)) (node (lf 105015642841239) (lf 864785690750566444) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 1103512761730449446) (lf 1777753) (lf 1777753)) (node (lf 140204310388927) (lf 6494001593950499291158) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6375612447) (lf 131948912001048) (lf 6375612447) (lf 6375612447)) (node (lf 106115624206496) (lf 1144019866924613684) (lf 106115624206496) (lf 106115624206496)) (node (lf 17114587295) (lf 7010438362724686807048) (lf 17114587295) (lf 17114587295)) (node (lf 3408169) (lf 7969885240535582031904) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1237127) (lf 3539303) (lf 1071975470918910040) (lf 1237127)) (node (lf 8486322024707295297670) (lf 918820090991296540) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 182524098199564) (lf 954875276826345530) (lf 182524098199564) (lf 182524098199564)) (node (lf 130857723248810) (lf 7969660049559096819724) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1187857) (lf 100059182333963) (lf 1187857) (lf 1187857)) (node (lf 62125695672361) (lf 1144014369366392872) (lf 62125695672361) (lf 62125695672361)) (node (lf 1531272257522515988) (lf 9150611997831264501844) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023603) (lf 6272631656766815633428) (lf 2023603) (lf 2023603))) (node (node (lf 7896026205551422750854) (lf 1080949679992307736) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 136352328261814) (lf 8855301941074556616748) (lf 136352328261814) (lf 136352328261814)) (node (lf 16711885015) (lf 1103490773510832196) (lf 16711885015) (lf 16711885015)) (node (lf 3514795) (lf 7969849206241004863510) (lf 3514795) (lf 3514795))) (node (node (lf 14966841503) (lf 139646433034264) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 1144026463994478644) (lf 15235375299) (lf 15235375299)) (node (lf 1777825) (lf 828750301493461000) (lf 1777825) (lf 1777825)) (node (lf 3473717) (lf 7305703376888051138596) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548899) (lf 3260743) (lf 891813892429758502) (lf 548899)) (node (lf 2886000675) (lf 1144046255204073496) (lf 2886000675) (lf 2886000675)) (node (lf 1026932878448541828) (lf 1144039658134208564) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 195719848296484) (lf 7231871349203642138632) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 221195) (lf 3187075) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 1144000075715379228) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 918839882200711232) (lf 1695823) (lf 1695823)) (node (lf 13503521126143398363182) (lf 7969714092754625363980) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1812127763) (lf 9328721972) (lf 1812127763) (lf 1812127763)) (node (lf 1466419) (lf 1035940071326973992) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 134702523645972) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712130791) (lf 882806691967041556) (lf 16712130791) (lf 16712130791))) (node (node (lf 120407194837147) (lf 1080958476085461016) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216705567) (lf 954863182198259764) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810651) (lf 6493884492663606050824) (lf 1810651) (lf 1810651)) (node (lf 3326223) (lf 891813891624452122) (lf 3326223) (lf 3326223)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 855785096081817648) (lf 7158066364012550996100)) (node (lf 55528894308389) (lf 774704902646890524) (lf 55528894308389) (lf 55528894308389)) (node (lf 963883583311200390) (lf 9371810780636921724982) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911015) (lf 972878683709308936) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552966797) (lf 94567060045848) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 819749693805658152) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040845519) (lf 9371927879724791709760) (lf 16040845519) (lf 16040845519)) (node (lf 140203773452463) (lf 7453376395475658784780) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 46732801187861) (lf 9060286522) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503578646) (lf 918828887084269612) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122609976631447) (lf 1103490771094913056) (lf 122609976631447) (lf 122609976631447)) (node (lf 16711884985) (lf 7010483406417541988374) (lf 16711884985) (lf 16711884985))) (node (node (lf 86322065875085) (lf 864791188308672536) (lf 86322065875085) (lf 86322065875085)) (node (lf 1144019320927797406) (lf 131948912001076) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 12913148743045081579550) (lf 7305577260705321746440) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3178785) (lf 7969786161343779700768) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074117765) (lf 3342687) (lf 1071961177267748926) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 1035913683047710748) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12175202411205714526218) (lf 1080969471201902650) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136355549855972) (lf 5534689831825006821388) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1433745) (lf 131950455947288) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 116553870114856) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 8855392030659290234956) (lf 14295916739) (lf 14295916739)) (node (lf 974931) (lf 7231817312605183361044) (lf 974931) (lf 974931))) (node (node (lf 84023517438318590189256710) (lf 774704900767711256) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 135802505322647) (lf 963864884029112364) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882121) (lf 1103489672657010736) (lf 66526426882121) (lf 66526426882121)) (node (lf 140204243140798) (lf 7969741119849947774998) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 4228112407) (lf 918839882200645656) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 119852807815220) (lf 5033730115) (lf 5033730115)) (node (lf 140202699579599) (lf 8191029983444245594120) (lf 140202699579599) (lf 140202699579599)) (node (lf 3195179) (lf 828753601907441700) (lf 3195179) (lf 3195179)))) (node (node (node (lf 22541666230281) (lf 3342703) (lf 7969885257028256448574) (lf 22541666230281)) (node (lf 26940786647049) (lf 1026906483658801180) (lf 26940786647049) (lf 26940786647049)) (node (lf 14832738507) (lf 963886874261880890) (lf 14832738507) (lf 14832738507)) (node (lf 1974509) (lf 6272568601973985820684) (lf 1974509) (lf 1974509))) (node (node (lf 2214731785) (lf 9328721960) (lf 2214731785) (lf 2214731785)) (node (lf 91882494582086001678942224) (lf 116553870164008) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307530437) (lf 1103463281693196296) (lf 119311307530437) (lf 119311307530437)) (node (lf 1108019663920054450) (lf 7305649324896429572116) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 18143619768329) (lf 3489988632) (lf 18143619768329) (lf 18143619768329)) (node (lf 483381) (lf 9150503889449974857772) (lf 483381) (lf 483381)) (node (lf 52232909840411) (lf 1103512763743715396) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211529) (lf 7453376400973216923670) (lf 3211529) (lf 3211529))) (node (node (lf 87045020344130017658339344) (lf 1144026463994478616) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 46734143692867) (lf 1035944469373550644) (lf 46734143692867) (lf 46734143692867)) (node (lf 6913024035) (lf 7969714090555602108424) (lf 6913024035) (lf 6913024035)) (node (lf 3408183) (lf 882806693040783396) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3457353) (lf 1071957877524906022) (lf 1204357)) (node (lf 11476967587) (lf 85765799608348) (lf 11476967587) (lf 11476967587)) (node (lf 1630279) (lf 1144046255204073524) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 6494019600652427411464) (lf 15906676901) (lf 15906676901))) (node (node (lf 1269899) (lf 3383707) (lf 1269899) (lf 1269899)) (node (lf 97318390292621) (lf 8043735265026314502172) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 1035933474257174592) (lf 6375989319) (lf 6375989319)) (node (lf 17114734831) (lf 828753600296828940) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013707411) (lf 117656804573236) (lf 12013707411) (lf 12013707411)) (node (lf 3959840803) (lf 1117009263874179112) (lf 3959840803) (lf 3959840803)) (node (lf 52232641372183) (lf 1103478675795738646) (lf 52232641372183) (lf 52232641372183)) (node (lf 17114783959) (lf 7969849205141493235732) (lf 17114783959) (lf 17114783959))) (node (node (lf 981871590655615114) (lf 105557411659800) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115691372719) (lf 1035927976698888244) (lf 106115691372719) (lf 106115691372719)) (node (lf 1810645) (lf 7969624018563054534664) (lf 1810645) (lf 1810645)) (node (lf 3162391) (lf 6493992592248802672672) (lf 3162391) (lf 3162391)))) (node (node (node (lf 2483101701) (lf 3359063) (lf 1071957878195994672) (lf 2483101701)) (node (lf 125905692565667) (lf 8043555121041219354652) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466157489704943750) (lf 8043735279319965663286) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143526599) (lf 7305766411889671651336) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7527046286980976582794) (lf 105562176487448) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3288719399) (lf 918828887084204072) (lf 3288719399) (lf 3288719399)) (node (lf 1974477) (lf 1080976068271767624) (lf 1974477) (lf 1974477)) (node (lf 202317723713584) (lf 6051207677487115059220) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 117108525670533) (lf 119852807700491) (lf 117108525670533) (lf 117108525670533)) (node (lf 101717107957911) (lf 1026915279751774252) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804653068439) (lf 1103489671851704356) (lf 135804653068439) (lf 135804653068439)) (node (lf 1941725) (lf 8781370837496880168982) (lf 1941725) (lf 1941725))) (node (node (lf 990879889489084564) (lf 105557411708952) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 4362477601) (lf 918839882200645684) (lf 4362477601) (lf 4362477601)) (node (lf 14967070935) (lf 8781316786604770230280) (lf 14967070935) (lf 14967070935)) (node (lf 3195173) (lf 972878685319921696) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221798021) (lf 3424613) (lf 999906881764573252) (lf 13221798021)) (node (lf 100617059360931) (lf 819740897981153308) (lf 100617059360931) (lf 100617059360931)) (node (lf 13893214411) (lf 116553870278714) (lf 13893214411) (lf 13893214411)) (node (lf 16644964580) (lf 6124985642184786214924) (lf 16644964580) (lf 16644964580))) (node (node (lf 1695883) (lf 85771235524636) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 126450682724392) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 8855464088253328293964) (lf 14430134419) (lf 14430134419)) (node (lf 679987) (lf 6051252713483388846100) (lf 679987) (lf 679987))) (node (node (lf 100615985488019) (lf 864776894657298456) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 1116987273641410604) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 48933972287513) (lf 1103512762401538096) (lf 48933972287513) (lf 48933972287513)) (node (lf 3187075) (lf 7305703369191469744150) (lf 3187075) (lf 3187075))) (node (node (lf 10805829783) (lf 1080969471201902616) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 136347495497780) (lf 13356277955) (lf 13356277955)) (node (lf 1827037) (lf 6493947543058389352456) (lf 1827037) (lf 1827037)) (node (lf 3391789) (lf 7969741127546529169444) (lf 3391789) (lf 3391789)))) (node (node (node (lf 79790579942186610048679940) (lf 3482023) (lf 8191327254005001420868) (lf 79790579942186610048679940)) (node (lf 32438747504683) (lf 1144000075715264540) (lf 32438747504683) (lf 32438747504683)) (node (lf 130305886871749) (lf 1144030862041055290) (lf 130305886871749) (lf 130305886871749)) (node (lf 16175177957) (lf 7969669056758351577100) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805715085) (lf 94567328546860) (lf 10805715085) (lf 10805715085)) (node (lf 132503030849709) (lf 136347495383080) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510599237829) (lf 1103472077786349576) (lf 121510599237829) (lf 121510599237829)) (node (lf 2023543) (lf 828753600833699860) (lf 2023543) (lf 2023543))) (node (node (lf 48930482233365) (lf 116553870016536) (lf 48930482233365) (lf 48930482233365)) (node (lf 532525) (lf 8412679162496524402732) (lf 532525) (lf 532525)) (node (lf 122610379350219) (lf 1103500669518282826) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326217) (lf 6125039693076896153626) (lf 3326217) (lf 3326217))) (node (node (lf 106113677910173) (lf 1035944469373550616) (lf 106113677910173) (lf 106113677910173)) (node (lf 55531042086981) (lf 981902372551442484) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789603) (lf 6272631650169745866760) (lf 15369789603) (lf 15369789603)) (node (lf 3162431) (lf 7305766427282834440228) (lf 3162431) (lf 3162431)))))) (node (node (node (node (node (lf 548869) (lf 3350935) (lf 828755801064947750) (lf 548869)) (node (lf 12953329821) (lf 1035945568885194776) (lf 12953329821) (lf 12953329821)) (node (lf 125908377182403) (lf 1026940568519524404) (lf 125908377182403) (lf 125908377182403)) (node (lf 1859747) (lf 7305649318299359805448) (lf 1859747) (lf 1859747))) (node (node (lf 79174032212100) (lf 3375481) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745468587) (lf 9150449837458353291292) (lf 11745468587) (lf 11745468587)) (node (lf 15906480325) (lf 1026940568519524410) (lf 15906480325) (lf 15906480325)) (node (lf 15906480301) (lf 7305604284502109274124) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187977) (lf 100059182432267) (lf 1187977) (lf 1187977)) (node (lf 132504104607889) (lf 1144019866924613672) (lf 132504104607889) (lf 132504104607889)) (node (lf 9003002018649834406036) (lf 1103492968507588616) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800679) (lf 8191102047635353419796) (lf 8523800679) (lf 8523800679))) (node (node (lf 1269787) (lf 94561892663320) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 8855464070661142249516) (lf 1564735) (lf 1564735)) (node (lf 122610245001371) (lf 1103512765488545886) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293453) (lf 6125057707475405668378) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597575) (lf 3293515) (lf 7969885243834116915238) (lf 1597575)) (node (lf 15235080355) (lf 981870486713860124) (lf 15235080355) (lf 15235080355)) (node (lf 98530627489893313900199942) (lf 981884780365168694) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400242012121219110) (lf 7231916385199915925512) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 81000833945388945089052676) (lf 112159246352395) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 9371900838335818137628) (lf 97318390243469) (lf 97318390243469)) (node (lf 1827023) (lf 9371864829330008408128) (lf 1827023) (lf 1827023)) (node (lf 140203907735727) (lf 7231916387398939181068) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 12013756563) (lf 131948911951883) (lf 12013756563) (lf 12013756563)) (node (lf 1387137825643986964) (lf 1080989262411497512) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 119311441748119) (lf 1103503964563554326) (lf 119311441748119) (lf 119311441748119)) (node (lf 2039929) (lf 8191246162823429537812) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236557) (lf 119852807651352) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551833775) (lf 4832313396) (lf 140200551833775) (lf 140200551833775)) (node (lf 14832738461) (lf 6051198663690790535176) (lf 14832738461) (lf 14832738461)) (node (lf 3326231) (lf 828753601639006240) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 8191237171017337569328) (lf 2483200005)) (node (lf 125355399856260) (lf 864776894657495068) (lf 125355399856260) (lf 125355399856260)) (node (lf 1477229061188665412) (lf 105557948629050) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 135805189808295) (lf 8191237149027105013768) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 253963) (lf 116557561364504) (lf 253963) (lf 253963)) (node (lf 7449468971) (lf 1035922479140667432) (lf 7449468971) (lf 7449468971)) (node (lf 1728595) (lf 1117009263874179144) (lf 1728595) (lf 1728595)) (node (lf 16175194289) (lf 7231799298206673846292) (lf 16175194289) (lf 16175194289))) (node (node (lf 954848892909928580) (lf 136348502523962) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135802102669479) (lf 7084369473998944649260) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 1103490771497566246) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1720444884563640382) (lf 7231862349700968775702) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214846491) (lf 119852807700504) (lf 2214846491) (lf 2214846491)) (node (lf 869299194036617376) (lf 1035933474257109044) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 17114587351) (lf 6272568599774962565128) (lf 17114587351) (lf 17114587351)) (node (lf 3260711) (lf 7969876233336327274528) (lf 3260711) (lf 3260711)))) (node (node (node (lf 319495) (lf 3408231) (lf 1071965575314260038) (lf 319495)) (node (lf 1035923583015338118) (lf 9371765730346996776988) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 131948912115770) (lf 1679437) (lf 1679437)) (node (lf 16040681643) (lf 7231790286609372577804) (lf 16040681643) (lf 16040681643))) (node (node (lf 1695903) (lf 981870486713761803) (lf 1695903) (lf 1695903)) (node (lf 35737416622121) (lf 918834384642424872) (lf 35737416622121) (lf 35737416622121)) (node (lf 48933972369429) (lf 9371909876321398472788) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007219) (lf 7969714097152671875092) (lf 2007219) (lf 2007219))) (node (node (lf 963857191810515078) (lf 981870486713761816) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 136352328261814) (lf 7896071249239915102252) (lf 136352328261814) (lf 136352328261814)) (node (lf 12691900403601495359512) (lf 134706147819630) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3318163) (lf 972878684648833046) (lf 3318163) (lf 3318163))) (node (node (lf 14966579355) (lf 117653516124184) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 1026932871938015284) (lf 14161600707) (lf 14161600707)) (node (lf 1810649) (lf 6051252706886319079432) (lf 1810649) (lf 1810649)) (node (lf 3260721) (lf 828759099465662500) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548875) (lf 3162439) (lf 7969786164642314584102) (lf 548875)) (node (lf 2617548835) (lf 1144039658134208536) (lf 2617548835) (lf 2617548835)) (node (lf 125908377182341) (lf 1035953265466703924) (lf 125908377182341) (lf 125908377182341)) (node (lf 195719848542244) (lf 6494001586253917896712) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 9664798854) (lf 3473785) (lf 9664798854) (lf 9664798854)) (node (lf 26941055131685) (lf 963856087936204828) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 1144039658134208570) (lf 121509793800333) (lf 121509793800333)) (node (lf 69826572574799) (lf 828750301761896460) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1204243) (lf 105557411659787) (lf 1204243) (lf 1204243)) (node (lf 8855301943827497320592) (lf 126450682888232) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1761367) (lf 1103463281961631756) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 7231916391796985692180) (lf 7986798647) (lf 7986798647))) (node (node (lf 85232590831888008332066826) (lf 963864884028997656) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956079) (lf 100059450884148) (lf 69823350956079) (lf 69823350956079)) (node (lf 999920078253801626) (lf 6051162634893771505672) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244303) (lf 7305703371390492999706) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335443) (lf 3490125) (lf 891813892698193962) (lf 1335443)) (node (lf 29139809902627) (lf 6715389547731715719196) (lf 29139809902627) (lf 29139809902627)) (node (lf 98531217821735768159698950) (lf 864791188845625398) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007335) (lf 882806691161735176) (lf 15504007335) (lf 15504007335))) (node (node (lf 95118293082253) (lf 85771235328024) (lf 95118293082253) (lf 95118293082253)) (node (lf 792728653582860428) (lf 9371972895929856196636) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714443) (lf 9371900858127027437632) (lf 16040714443) (lf 16040714443)) (node (lf 17114718415) (lf 891813890684928012) (lf 17114718415) (lf 17114718415))) (node (node (lf 29139004497941) (lf 100059450884107) (lf 29139004497941) (lf 29139004497941)) (node (lf 65425170161703) (lf 94561892728876) (lf 65425170161703) (lf 65425170161703)) (node (lf 119311441649815) (lf 1103478676466827296) (lf 119311441649815) (lf 119311441649815)) (node (lf 25233924184) (lf 6051252714582900473878) (lf 25233924184) (lf 25233924184))) (node (node (lf 2214830093) (lf 136347495333912) (lf 2214830093) (lf 2214830093)) (node (lf 1144019871287656606) (lf 119852807700532) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 69825364451407) (lf 828743704423596040) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244315) (lf 7305676353091263610912) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074084997) (lf 3211615) (lf 891817192172601406) (lf 11074084997)) (node (lf 30239724216359) (lf 963856087936040988) (lf 30239724216359) (lf 30239724216359)) (node (lf 1663051) (lf 981890277923356730) (lf 1663051) (lf 1663051)) (node (lf 16712081639) (lf 7969903241739952013320) (lf 16712081639) (lf 16712081639))) (node (node (lf 1187979) (lf 119856096296984) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 105557411659816) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 1144031961552699464) (lf 6107619411) (lf 6107619411)) (node (lf 16175177905) (lf 6051225691885624573972) (lf 16175177905) (lf 16175177905))) (node (node (lf 47830836387863) (lf 139647037456456) (lf 47830836387863) (lf 47830836387863)) (node (lf 100617327796375) (lf 94562832302124) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603593) (lf 1103478677137915946) (lf 48934106603593) (lf 48934106603593)) (node (lf 140203773386943) (lf 828753600967917590) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2080595991) (lf 136347495383064) (lf 2080595991) (lf 2080595991)) (node (lf 106115221553312) (lf 112155286896692) (lf 106115221553312) (lf 106115221553312)) (node (lf 140202699612375) (lf 7231799291609604079624) (lf 140202699612375) (lf 140202699612375)) (node (lf 3457321) (lf 8191246169420499304480) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1368199) (lf 3260783) (lf 7305793463174249873470) (lf 1368199)) (node (lf 26940786663461) (lf 954848888547131420) (lf 26940786663461) (lf 26940786663461)) (node (lf 1495237412451287052) (lf 981896874993221690) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 130857723052202) (lf 8191020978444014092300) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1140957193) (lf 3892641803) (lf 1140957193) (lf 1140957193)) (node (lf 62126769446957) (lf 105557411708968) (lf 62126769446957) (lf 62126769446957)) (node (lf 12544182333624451366932) (lf 9150566962934502342742) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1859795) (lf 6493992585651732906004) (lf 1859795) (lf 1859795))) (node (node (lf 18143619768341) (lf 1116978477548142616) (lf 18143619768341) (lf 18143619768341)) (node (lf 16644571321) (lf 9371810775139363586092) (lf 16644571321) (lf 16644571321)) (node (lf 16711885013) (lf 1103492972534120516) (lf 16711885013) (lf 16711885013)) (node (lf 3547567) (lf 7305793441184017317910) (lf 3547567) (lf 3547567))) (node (node (lf 1318945) (lf 954875276826345496) (lf 1318945) (lf 1318945)) (node (lf 8338874188302428700867) (lf 963886874261880884) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122060556402848) (lf 7010483398720960593928) (lf 122060556402848) (lf 122060556402848)) (node (lf 3506485) (lf 7453277329477995986980) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 909828290939273254) (lf 77978150488493595035746308)) (node (lf 3422871587) (lf 774704900767809564) (lf 3422871587) (lf 3422871587)) (node (lf 1026937276495052932) (lf 1117019159478976564) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15369789637) (lf 7305658325498614562824) (lf 15369789637) (lf 15369789637))) (node (node (lf 352267) (lf 3219847) (lf 352267) (lf 352267)) (node (lf 3288702989) (lf 7822338307344378200092) (lf 3288702989) (lf 3288702989)) (node (lf 5302214727) (lf 954868679756546112) (lf 5302214727) (lf 5302214727)) (node (lf 110621361578709332299202606) (lf 6493992581253686394892) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 3422773267) (lf 112155286732811) (lf 3422773267) (lf 3422773267)) (node (lf 3691421747) (lf 963886874261880872) (lf 3691421747) (lf 3691421747)) (node (lf 52232641470535) (lf 1103489670777962516) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130775) (lf 891813891221798932) (lf 16712130775) (lf 16712130775))) (node (node (lf 120407060603027) (lf 1116987273641295896) (lf 120407060603027) (lf 120407060603027)) (node (lf 96111964126363120197550110) (lf 963870381587218484) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 14832853205) (lf 828739306377019400) (lf 14832853205) (lf 14832853205)) (node (lf 3178773) (lf 972878684917268506) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1089541) (lf 3473749) (lf 882806693846089776) (lf 1089541)) (node (lf 55528894341157) (lf 7527046286976412385308) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177349128326) (lf 954863182198407222) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 999900281473581064) (lf 16577781959) (lf 16577781959))) (node (node (lf 6346382602072256233604) (lf 9328558104) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693858444) (lf 94561892663336) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1695949) (lf 8855464081656258527296) (lf 1695949) (lf 1695949)) (node (lf 9372026984762097385646) (lf 7969885229540465754124) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 83417800140907063963435012) (lf 9328721978) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11437512784544503480342) (lf 954857684640104492) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 118211661586583) (lf 1103500666699710496) (lf 118211661586583) (lf 118211661586583)) (node (lf 1121531563521802424) (lf 7231844335302459260950) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88521223348365) (lf 918834384642424856) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581121) (lf 136347495383092) (lf 1581121) (lf 1581121)) (node (lf 12913288357382577569822) (lf 7453151213295266594824) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3211553) (lf 855785095008075808) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221601413) (lf 3514795) (lf 891820490707484740) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 1080949679992504348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175256455500821782538) (lf 1116998268757737530) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 16108011748) (lf 5682263784414951669772) (lf 16108011748) (lf 16108011748))) (node (node (lf 1695889) (lf 136348502523928) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 117653515960360) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 9150539935839179931724) (lf 14295916691) (lf 14295916691)) (node (lf 974899) (lf 7305604288900155785236) (lf 974899) (lf 974899))) (node (node (lf 84023517546404981246148614) (lf 85765396856856) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 7010591510958326464662) (lf 981879282807029804) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 48934106505241) (lf 1103490772168654896) (lf 48934106505241) (lf 48934106505241)) (node (lf 140203706269886) (lf 6494019608349008805910) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 6375596055) (lf 954868679756480536) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 125351037042740) (lf 5033746499) (lf 5033746499)) (node (lf 140202699579551) (lf 5903651732698609958920) (lf 140202699579551) (lf 140202699579551)) (node (lf 3244331) (lf 7010510435711887654948) (lf 3244331) (lf 3244331)))) (node (node (node (lf 40133852274697) (lf 3408241) (lf 7969885260326791331908) (lf 40133852274697)) (node (lf 1333088032240467976) (lf 1035913683047759900) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 15906480331) (lf 981901273039798330) (lf 15906480331) (lf 15906480331)) (node (lf 1941733) (lf 6493929530858903093260) (lf 1941733) (lf 1941733))) (node (node (lf 3288473609) (lf 117656804573224) (lf 3288473609) (lf 3288473609)) (node (lf 91882494649641645491191824) (lf 117653516009512) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 119311307530389) (lf 1103464381204840456) (lf 119311307530389) (lf 119311307530389)) (node (lf 2040053) (lf 7969732111551181389844) (lf 2040053) (lf 2040053))) (node (node (lf 48930482233367) (lf 3892641816) (lf 48930482233367) (lf 48930482233367)) (node (lf 483373) (lf 8412670155297269645356) (lf 483373) (lf 483373)) (node (lf 1558297154224275530) (lf 1103500669249847366) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227913) (lf 7969885235038023893014) (lf 3227913) (lf 3227913))) (node (node (lf 10625473221738958618640) (lf 963886874261880856) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 46734412161093) (lf 1080980466318344244) (lf 46734412161093) (lf 46734412161093)) (node (lf 15504023779) (lf 8191075019440519381000) (lf 15504023779) (lf 15504023779)) (node (lf 3424567) (lf 891813892295540772) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3490121) (lf 7969849215037097885734) (lf 1335429)) (node (lf 12013838499) (lf 85766739132444) (lf 12013838499) (lf 12013838499)) (node (lf 56629748359235) (lf 1144050653250650164) (lf 56629748359235) (lf 56629748359235)) (node (lf 15369543845) (lf 828755799051681800) (lf 15369543845) (lf 15369543845))) (node (node (lf 1400971) (lf 3441023) (lf 1400971) (lf 1400971)) (node (lf 130304007577771) (lf 8412670146501176623132) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731143) (lf 1116998268757803072) (lf 7449731143) (lf 7449731143)) (node (lf 16175194319) (lf 7305658327697637818380) (lf 16175194319) (lf 16175194319))) (node (node (lf 14161191059) (lf 119852807651339) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 1144030862041055272) (lf 12282388643) (lf 12282388643)) (node (lf 65426780905495) (lf 134702523662358) (lf 65426780905495) (lf 65426780905495)) (node (lf 17114783927) (lf 7305793440084505690132) (lf 17114783927) (lf 17114783927))) (node (node (lf 981870491076804746) (lf 4832264216) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 106115691372703) (lf 1080963973643681844) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810637) (lf 8781280757807751200776) (lf 1810637) (lf 1810637)) (node (lf 3211543) (lf 7231862355198526914592) (lf 3211543) (lf 3211543)))) (node (node (node (lf 4630585349) (lf 3424599) (lf 7305766433879904206896) (lf 4630585349)) (node (lf 125905692565637) (lf 8412490002516081475612) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964805) (lf 9150539923744552026166) (lf 48933166964805) (lf 48933166964805)) (node (lf 127008828350631) (lf 7969849198544423469064) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7527046286980775231620) (lf 9060286488) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228259887) (lf 954857684640038952) (lf 4228259887) (lf 4228259887)) (node (lf 1679505) (lf 1117004865827602504) (lf 1679505) (lf 1679505)) (node (lf 24696987696) (lf 6124994653782087483412) (lf 24696987696) (lf 24696987696))) (node (node (lf 85771907383428) (lf 125351036928011) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015777091751) (lf 1035922479140732972) (lf 105015777091751) (lf 105015777091751)) (node (lf 135804116066455) (lf 1103490771363348516) (lf 135804116066455) (lf 135804116066455)) (node (lf 16376496348) (lf 6125057705276382412822) (lf 16376496348) (lf 16376496348))) (node (node (lf 990879889489084556) (lf 4832313368) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115691389105) (lf 954868679756480564) (lf 106115691389105) (lf 106115691389105)) (node (lf 14967070927) (lf 5682272789415183171592) (lf 14967070927) (lf 14967070927)) (node (lf 3227941) (lf 999900283084193824) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7231862348606289805445) (lf 3457381) (lf 1071964475802632260) (lf 7231862348606289805445)) (node (lf 127005338427555) (lf 7084369465202851627036) (lf 127005338427555) (lf 127005338427555)) (node (lf 14698520779) (lf 117653516124218) (lf 14698520779) (lf 14698520779)) (node (lf 16040960203) (lf 6272559594774731063308) (lf 16040960203) (lf 16040960203))) (node (node (lf 1302663) (lf 85765799510027) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 131948911951912) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 9150611993433217990732) (lf 14698569923) (lf 14698569923)) (node (lf 1666396739890462770) (lf 6125039689778361270292) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 118208171532435) (lf 85766739034136) (lf 118208171532435) (lf 118208171532435)) (node (lf 9076653869361651826838) (lf 1144008871808286764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426865689) (lf 134703329247300) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195139) (lf 7969786155846221561878) (lf 3195139) (lf 3195139))) (node (node (lf 12819112095) (lf 1116998268757737496) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 139646433034292) (lf 13624713411) (lf 13624713411)) (node (lf 14967087265) (lf 828747002958528520) (lf 14967087265) (lf 14967087265)) (node (lf 3440941) (lf 828755800930730020) (lf 3440941) (lf 3440941)))) (node (node (node (lf 79791760533807327459983364) (lf 3359091) (lf 8781623064364780814404) (lf 79791760533807327459983364)) (node (lf 90067113590792198824411146) (lf 864776895194464284) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112713566560397) (lf 981902372551442490) (lf 112713566560397) (lf 112713566560397)) (node (lf 16175177933) (lf 6051225687487578062860) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879456909) (lf 94561892663307) (lf 11879456909) (lf 11879456909)) (node (lf 132504104607919) (lf 139646432919592) (lf 132504104607919) (lf 132504104607919)) (node (lf 121510599237781) (lf 1103478674856214536) (lf 121510599237781) (lf 121510599237781)) (node (lf 8523817079) (lf 7010510426915794632724) (lf 8523817079) (lf 8523817079))) (node (node (lf 48929945329673) (lf 125351036780568) (lf 48929945329673) (lf 48929945329673)) (node (lf 532509) (lf 8486466138791496826924) (lf 532509) (lf 532509)) (node (lf 122610379350171) (lf 1103503968053215306) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178765) (lf 828750302701420570) (lf 3178765) (lf 3178765))) (node (node (lf 10805829789) (lf 1080980466318344216) (lf 10805829789) (lf 10805829789)) (node (lf 97926090784102505085681668) (lf 1026938369496236084) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892579) (lf 6493992579054663139336) (lf 1892579) (lf 1892579)) (node (lf 3211583) (lf 7969849213937586257956) (lf 3211583) (lf 3211583)))))))
set_option maxRecDepth 524288 in
private def p36935 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4802901c8111047225c4115201813e0b3c075478b80c603343c588950ee60204002824aa3ff0c140755157819a455c0aa4813819a1e2c3c78895110a1dcc409807f000e109a8fec351076947ee08691f6a3f315a420951f780de0b4407551ed83a202548f651f584720dec17951f3821a03aa8f8c4a70bb147be19687c8a3db04548f5c32d230947a606b8310a3cf0ca41da51e5807202a28f0d1e10199478e08082b6a3c31e3c3bb8080a3bf18ec21d47958f2a03328eec06302ea05528edc32904c91d8e0318762a35305d48d451d98f16033265ac743077615d465a424b8496095a401c80301990da639a83689103226444086dea3af0e2c57151d580b204fa8e9c06304e200f403e51d18eee1f928b4c17501ea09cc15e87c8a26f071406980e50e861a5c1cc86b9076e0c423e4c06322d2214c3e482550022001489b516980c61dec3d29168a2ab455412c48038f2221c440147d990a61f628e7c06d03d614ac0b351cd843a0aca8e5c119225120664038818a3930efc8e3c6c7062147160db90e0a3870dd453547c18f8203328e0c055054246fe10e82408f1b1e34066514186e203348a0818ca37b46240fa514b8436452a8ddc72706d546e608c806d03d205928dbc7770f0546d608a815284ff0dc413f51b397be0dd463551b185a60ec28d7c4cb09d546b604b827ea3570dec5d351a980c603d40e481f502a6469e8ac87b8a34b1b4418647878fb2214c3c351a38da20c428bdc09b01fe0a9c8bd47658fb2005c4298764a3430b4413247cf90fa1f3a8cfc4cb0abe443a3b6c76d1071437e37f872a90932264424488b911a222a3c9c793019920ce44c88328fa71f4c86f82f2a243081c1e6510b81fa448244dc89d1136442a3ccc799112e1dd28cec01b0111466e25480eaa3332adc1ba8ab2a32f0dd4518512980da07a4894519580ce1e443e380cd0d22096a89fc0cd227e1f528c9c8950fa546461ba8b44a31f013c044518d8bc2151a8c5c06b020e023a3e2c8850f8946263dc8777910a1dda8bec06704e645f2046c06b009a02328c3c17503e9461603280cd22ae056a8c1c0e7076946063ea916305e945fe02690c8a2fb00ec03e4781912e1e02892d12505e944b636f912d10b145ee02a80b6a2f31f0c8bbc8970fa945568aa87c4a2eb081c1e7516d80ce45b28a8c1c7034e033405387c18f1622543bf476981e60a5417a4767903203343b487948ebb1f043e4875d0ece1dcc40b9150a2e71e3c0664763819a1e2c3c7875d0ec61dcc4099151a2a202028b8c885102545be3e48853102d45b610a8256a2d70f5c28e842ea2d301f40018152a2cf013c85e42f785ee03328b2c0a505e61e048b1c8970fc545860268086a2bf02848aec4a301d5456e8ab80cca2a7454c0665159910a1e828abc7a122ab22143c751538f2243640a942f78f260bdc3f4c7670fd145460038428a243026c0db91208f3b22543ce514f80ca00f407a8175229b01f4891c0cd22461dca8a5c2dd00de0cfc13247b190e21ec28a4c04b217944ce89987c0a28f073c0a95145912a1f023d6c8970f59203e44a880ea28703348a0c7ad227f225c3c6513d8f6a07da0cec09d033944ee0698308a27304640b247a38f4621c43e3513782a601f489ac79d226722543b951318f6e44be44b8798a25b227443f512b8ece1f22894c34102c9092e3e480cd0ece1e4a121c243003e092a0d0c09d0341449e10a8254834304840d05125819a1f84891c8950f15448602980b6a23f034c06a83b4a23b01bc16e821b04c921ee28081448ed71dac43d47718dfe1dc43a3511b804200cc120511980a20222045c0fb0115445e04e81a0a12315142a384b121550ebe37f9090875b0ebc07283aca22b039c1d847fb8d461d4a3b7c76f0ff5444e37d856b0e6d444611282270de9443e276910d90721cb43b6c76d112143fe87f87718ee2226a885c6ff0e91442644487eb91321faa3b8c771110e1cb2883c70d084a1482882c7190dee0d8c39b51038dfe1cb2880c221006920d641a84ec970f0bc45c350ff8e161d223f9c89d0fe543f61bd8b3ca1f7054419a4835911a20d287cc7130ea543de03d85571ba5211e44e8846a1eb20c441ec89d107943ce1e690f1860e0bfc07550ef8dc64282876c2d9051543ae2a790e9899213aa873c01d0062104a872c53b0a6604aa871c11d027d15261f28548a1c3046409f50df912a1f823fec8950ff9437603884370e4210d286dc81521b321c43d150d780e212ac86ac4370c6f18b431b86f4a1a7037407180348443087c11086f4a1a301c42558434a19f12d407550cd8dd21bbc2a250cb8062051a864c1032179213644a884ca18f04640a050c58d0e1cfa861c6f70e261cda860c65d0cae1c5439b50bf80d6041404550bd80d6022a85dc109078a0c4285cc7130e36194a85bc2d50d6d152605084ab08c9150e2a486eb0a8542d62f5873ea167177439f50b18bbe1cfa857c5450a861c8485650a781420f7c85350ad894a42ae03883dd086d42a603584a5086d022603581070111429e23984a308c942962528434a1471a1c37290a18b4e1cfa84fc22305154276395860f2137222442dc89910b5426637290978d0e42562cf873ea1271bfc324868921231cac3a38887211f227444d508d8252066a845c7050e59422626a84d70069421e11182d704d9) (ReplayFast.packedGroup 6 0x25c16283710f214b8624581b901714b7e42885b8a5bb0f8420952db894a10da92dc2ab24b54b663528750a267083c8e9913304a9468e08691a2a5af12c421e52d587ba14bc85252d380da07a407552d18e3a171c3aa52cf80fe4b368db80a6a59707ac0b252c98d5e1d42963c3bf07554b1635c8694a587007485e513d8f3a44f2960c1e905a60efc1a083aaa57f19d495ec69d0cdd4aee16a8308a5730b54363830ca44301b491052b78d9e1cfa95ac2c722e54ace08484c50d9e42d2958c1ed07554abe33f873ea55b1a0415a52ab85a607b490e52a983da433a953c6b70bfe19c2952c3d3084d4a8e34f80eaa543143c0b3529f8cf60ad2921c1e900da490a94ec623086d4a6e0b3803108694a660fb80a7252f1e043db529587c2105a942c4b525094a4e1aa834d0de9433e17090cea52312c429d843aa51f17e4338528d8f361e0a945c7a304b14a2633a8670a50f12c421a52858e9e49ba941c7ab031d4a0630c86f4a46f1ddc3cd9159246e01fa3c3c0f9035a01043c3527f8b46141a3c3c2910f0d458693e80fd22c149f6365873ea4f70ca41b352798066105293bc6f70e7d49d60aa879d0f2d49ce28e815aa4e3208489e526f85c21ada936c4e90271497e92f83aaa4d714ac0b55269804a0902933c215228a095419483aaa4cb0ab439f5263896642aa930c74f0761497e1708750a4bb0f041b2525b891a02ea8c0c2bb23020a0292cc6790e7d495e3a782e10765495630f8416a4a70edc1b3525189161cfa927c3b70755493630f8242a4970f7420a52498202122405d524787ba105a3c3c0a50f0e0a023e9c097051e08443e952378272153c0aa522783721cfa1f0c3e307c21bd290fc07d226a451a90cc71d0b8e1d42903c04d217947b615e826f23b947960a285a5037d47760798043052a45528ecc4cb07ee13aa8cac52f087545ae0ba9146a2d31cd432d516586ea04da8b0d23709890d7e392835886af0d5c376835e8f1f01bc3c75137894244da3e9c2bb0fa545560499164a2a3024c90c424b80ce092a8a7c06722a9435e1659194a1ab03c48a8489d80e243523aec0690eb922660e4914e912f0f9486b427f812e09fa44ac099240d223616491ec910b12648b548838392489a43fc071243d21f60e491dc90eb07248b4487381264792438c05904810206031808080fb018c03e408380c6020a03fc06300fd02160318084831b02540c6425580ce0952054c09301510a0604b8280831f02540c74193812a064a215c069085510a60348428814b024c052445581321152213c069084d10be034842e885b01a42164191812a064212dc06704b5095e033825684b3019c12c415b80ca056a0aac06502a9055e032815682b301940ac415380ca054a229c09908a5115e04c8456814f024c0534285812e0a1222cc09908b10a0e04b828290d301b48b0485d911a21a241fc88d107d1fde44687f690af223442e482b913220aa3eec8990fb9005e44280169087221442147bf910a1efa3cdc8850f35208644a91d88eb722543ad4809912a20823f8c8090fe11f4640487d08f5320243d4483990ae20e2417c857105d207e42b881e90d721f4435482d90fa20b240ec87d1039217e43e885e8ec322743b04865913a2192403c80710e921564038854901b201c406485390a621ca428c87110a1211643888448f7721c43dd475f912e1d7a405c89710151ef644b87bc8dbf220c36f476190fe1b7a00bc761002d1d7e3af80168eb71d6c00b51bd81ea018c8de524586e207441628396a24f019c8935147822a01948a3523d838e48f28efc4a523bd468603791a0a2271c5c88950ed813e43b2871c05921c5429603890a488cb028423240bf813602fa05dc09b01750996037826484db01bc136426980de09a2133c06f04cd09ae037826a8517027c145509f813e427a283c6fb0a0d10de038843682cb01b40b2416b80da05aa0b6c06d02d902e604d80b8816f026c05b40bd813602f20b4c06d02d1059e03681668c431be4310450d8df61432284c6fb0a11141637d85048a171bec28547378dee1cda846c09d2119066e04e819a833302740cc419f813a067a21cc071087110ee038843a886b01c421a50d187ca4342864c0512191421e0379086a4870b848cd47d38fa60a02920c18103ed46f68de807ca47f077489cc06d227148f604a8113034a063291dc605006948e624484c4a2fb03dc8be5237891a42d291ac06d03ba0592919c6870561458e15f80f907760bca3ead1630fa946d60e88067065a46d2918c61f0829200e0118031086d16ae2d685ab10060e6a21ec071087948be33d82b2a45b1a743ab522b82161312402c853100920a640388288f5722543d55229812603cc14a80430149489e088816f02a5489604e81e7243928c60d58a30a44701bc0ee834502c948860ee80eaa27f086c1234791a27e0a12066c7910199022e025806b0115013e02790c8a17f013c85f408f81a6037c047521f821a1294075521d821a486e25380ea810f009400f8086a4331f040545217820a4856035808ea3b729741c68a688f43012c864409180a202423c7c063019a018c3c788850f42476c0a95213877607d2908cab9156e0e2c564520f812e4612906c80f0ee5477e03791dea417119c26252099102219a903c3d708b145568aa80cca24f0b0c8935205821a)) (q (ReplayFast.packedGroup 6 0x509622f8492a84720bc430541f8e4a150205fc057017d504e70890130882405243cc85710f15026a0480a10036027c015928f048d502647e809b013e4a7a486c12d064d23f647e890d1201501e41e85228ff71c6c3fd4ea1852a3a82a01c2330c294e46050809d0b36163a95ec56d280923f61bb88fca3cb13442e3871d0a893f4e050809f251e026c016801b0cf23f4a7f4c67525793f8604d8029003602740a281c09faf19f439f4ed39dc23b4c0d38e6291cb165447248dd91ba0daa7e9c417092523f61ba88fc9f13026c04f82b3055e1a14a07493190be1fb2491c09b013e0c0ca09491b8e7a0aca470c09b013a2382486c381121924262ce856926c923ae76e81a71cb52396050809d0b82163a470c5a1040e06fa46ed40701b6033c050801b013e00ac37b90bd04ca23848f283c507822374472890d11d6246c12088fd121208cc94789229213027c484491b878a027c48d939091cb47941e286f711ca169439f838112360dd4480491b803600aca0f8685048d24267c4890906e23f5c70182731fd124267f08f41065a3f4a472c09b0052006c04f809d028a070439e82b306ea0e0448048dd921224c2463c56b0dee134438b889d0a8d22be45788dd116e04d446348dd826204bc48d48af915e237409988e491c3500ca0488e0a8070de4a0150fb8e2243eaa10c4c90aa613b287ac71102a2154c098852321ea13b28f2c09b0052006c04e91e503753e2604d809f013a39fc7c482911f15507e04d809f013a0abc15a83c5283b1cf40df541b803600ac1205419807201f2a0bc62b0de9505604d801b013e00ac39f93290569504e34082b2a823036c0678310a81f006c0158246a81b0cd4449872aa57b028404f92bc91271dbc449540b8b8e17baa04c37511b924261ba8908a80f00a406c8164a80b1c5c39b540387062432a00c1ab1d291d9e3b384269d633c647cb81ab1d614ffe16b822304cd4ff689a8152a7f70b449f953f980ae02ea585cb1b16220fe458553f7845208ac37a53f5812e0aec3c953f38436099a9f8c49707ae10bc90184588eb7019c107875aa7df126c1eb8625085d4fb6312842ca7d704548ab53e98132126441053e781e603e46c653e380a64f8a9f2c17902b14f8e07f829d01754f860f28198a7bf04249eec1df01d54f6e36883c506154f6608493d783c203aa9eac4b308754f4e36893d1894a13129e7c2cf279b0a6c9e5c21d05154f261e183aa9137226c443509b8c2a426c39553bb80da4eea9e3c05d25294ef69de836ca78b1dac44753bd8e2e4ef298fd31f084d4f0e73681791ca94f06339867908c94efe0b8817f1ebd4ef62b683650e6d4eee0388542866f12cc3a8433186621b5c19b53b98aea114a9dbc05902894ed6322826c831b073c08a818ca7670b4c18453b1a36e0292936c04924d94ebe04f82d901d54eb62a486790cd94eae16e82648f331114274879900fd4ea608881151cad1e663cc8138a74f0f7402b849101761a1420c515780ca455a9d2c05d0c3e091a9d1c7ad03194e8602e8034a73f18049cec7230de91f5615d82f30faa46b29cdc2bb04220a3c140539983c604840b653978a524e56258843aa6f312ac9bc515b8392456c0ac539383ca0b641d5431381fe02ea185c31301aa0c2a9c8c2b105664e3e0dc9264a1ff0e4c87f538d8b4e02d40e1538ba5560f3a9c4cbb907022d7a9c3ca6f06fe312a9c2c5f30c1d4e0e2ce873ea7031674282537f89b216320a4c11b0331050e0a4801d02854df62698504a6f715bc9b8537987ca10da9bbc6810cad4dd633d873e88371a1c208c4110042106a9b9c10101754dc62cb84d30a0d4dbe419885b0c1a1b64275446f87fa11ba9b6c6f90e7d4dae269850aa6d31c941ad536789a214229b2c4d10a0d4d8e2048620a6c317e4335535f840e0f2a9aec59908be162a425c09501324d142658835906a212a9adc2d907614d66444872ca6af17f42fd8034a6ab134c2c551ff8dd6162a17ec2fd23fd4d1e35386a5268d4d4e35380eaa6a308140ff80eaa69f19dc39f534d8cbe1cfa4a0c30307992496492837512814d2e04c809308d94d262539347898603aa9a2c4cb0af5205e033881722e244ac9a1d173001a095a9a0c0990936208299fc09b01fa03aa99ec01d04814cee2cc8590a6730f7421a5209a412189a99bc05701710e6e1b8839aa66b016412353338f022042998c429241a0202997c1e10216486a86dc0650a3a221486d815aa65b010403280f12656220c3ce877ea65706b405253298df2091a993c5ff0cd50e5e15f83bb0f2620141cb532581e611a40229150a64716840e15321807e1104214931fa41a01fa98ed31b20921114821531b8882110c822531985a60efc8d15317809602e298ac12124694c4e04e85cb0b8203ac011819aa623078c0908198a61f1a1c249530d8b0a4232937c0d70bfe49ba94bc0a5252e07da985c10501214c260f18164a60f07541968152a60b13642ca85bd0b154c0e08d81db260306c40cc52ff87ba4bf629d9286a51f19dc94752fb83320674094858aa3030a3c1089180a5f30c3497bc0e909894bd634392f38bce1cfa91dc60724754bc616a91c68c8318f432086f4a53714bc94d52ef8b464bb637d873ea5d7026c0e052e98b4a1cfa973c71f0ea14b960ef820aa5c70fa41f386f4a283025c16291408f23) (q (ReplayFast.packedGroup 6 0x6437d86f9082d391e038806b1ca2393421f8e471df23c1e0138019090a140c2094ef980d601c47268e51087e391c6858ee981c603446d1d27d0e7e121c2624219843217842f3806b1a16251e07180d124fa24a692c84c48a43008c00c852090f7008c00c92ed0289148637d81448a3724a41ba89468433054c10c844129061bec2b4856f0b3a13dc2a6807100da17842f68f791f9e05d446b88c90e061ca4443883d0a42133c465858b0e7e038c06886cb08ee131210cc1530bc2086428d85ed1f91146e2809482843301c40118019043221ec83c421981ea368c2a6806f00da0184a4185690ade140446488a311ae3dcc82e9025084a1084381851b0e52221c10b821905920af476dd0732632411a766c4c51b771a0c32e4da38046006443d806d0bc217b47b981751f9122e62f0905c82a701ac03881531b6a3464793806d1d92038c06885e10bba17947928179088a3c7c6d188c90aaa153c46b88c526f63ba476d80711dae22e47724da380d601c46da806d1d92178479281790bca3b942ee8d19004e006448485bd08263ba42448ed7117306ec6dd8e6882a7368c220844321aa054c07180df00e201bc03685dd0bc217947908f051d963b9c0ba88bf1d9a4dc428385d90dd61bbc37986490e9e3c741b088b89dd3038c06f80d10046066c9918edba4fa48e2766c06f24aa529c4584153a1aa5314037806d00c23cac7838ecd1e4617b42f38ee9290203d48e48467090e11cc0a98f291db6125c1eb94b50ae6162c22984f5104a49543bb91d31df1472607180d1004e006426284150c9622fa0a9c115039203d4233847309123ca47378497034e054a86ad4c500de01b403080270032242486a8f2b1e0e3b3479185ed23f24954a558ee9290211cc77c80f523a6228c9828f29007a083c3ba94b507ae3b6c08a875ea1ab24242de94c500da009c00c85e10bca3c847658ee72956104c0ba8489296a39b40dd8ed91b77069c4554da3a9be01ac6dd806b1b5e537421f8db3239201ac67a8061004e00642de89090bca429c92a94ab082636946db8da708ce1224a5a8099092e362486a8da2a9bb01aca6e54df80d636ec035806d1b4217946d294db29bb17846dc51c980d601bc6d480e101a20b2c16482bd1b7a36c48e48dac8433072406687930f7644ac0e4825b065205441b683b703f5085e10c82170ec1536e0bb85151191536640a917121b245cc00581548f9f1fb43e78276a1ab010c86a54d78dde1ba42a354d5903e2242a69c65d0cb617dc31054d181c20344366865d0d0a0c32a67c587222d533604a90d4a9970b248f754c98c3e4cd2a49c7212925531e2d19364a98b009c00c86fb0df2105c68b54c39cb2072472a547980724532a39cf6702ea3ef292ac02700324952946d47728f1093e30f947282a7024c01c80a70f061dfc3bb9159104201f412781529f0706b49464e879d0e3e0c0d58e929d0f06b40d28e86a9831cbc3b690eaa97f01c40368f3902e23b92a5ec6ff0e8952ee22f866aa973009c00c867f0cfa1052a5bc3d708a54fae0e793eaa96b037c01190a10335375e2cb873e9b1b362c6d28d89034e368a6c5cd8b1b1a06ac6eb4d8b835a06946c5528d814e4a3409c54b3802a001499854b18be61832883c4c9220d52be18183cea95b109478b548980da01aca44493586ea24d2999d333014d52ae01380190c36105aa54c6850e7d529e78282711ded529609984f2a92b0c5ca4a4f3f8a2a3cfa990c3d32641528e038806f00d6385ca50cfdb04ea4032a4fc26f04e238aaa4ed1d105e9526e1c38360a93309cc0bf8eeea92f37240b98daca92b17cc9c2870f2259524e038806d09a2151a47cc62504de23e2a48c07100da01ac7288dd50a2a3932a47c1791191521ea43806d00d6523671a81771b95522677094891b5e01b4035948b82de372aa44c06d1dc2521e0358dec9dc33b840ba817b1d853b8677081711e65521612d87a302b5520e011801902893efe0ba8fbea90305c40ba8ee8923b2544099891ca8ff006401286830d0e0922a3ec4850e7d471e07080d1238d51ee2cd873e91730cb445c48bf91a622fc21288c8a8f301bc0358e11201609d47ea547784e609c47f3547580e201ac7188273207151ce00c8025048d51c63128e28a8df42f400f8264a8db0af4125475d8eba095aa35c59b038551a61e9843f084d519e1658256a8cb0084013802d0066422428450d3a1a610daa31c4b3086d51862ff8672a8bf18ec9f951fd85ba47f2a2ec47f28b70f7c23254598e3e1d4aa2bc2c101e645ca2c2c585222d51568888264a8a715d40c95451839e04540ad544f87da1bd2a26c0d1019e0f7c02d8034a897161c2a454498586096aa23c05b082951160da8148a88707540ad51e5837e4c8c08d91168c7b171c90c92d10ad22424a0591e5247e0d3426886fb0a821414856863d0de95106a20944312d204cc54f5443825e04d44fd54419352294c0988bf29d7b3bd477b85151d7950fe0378267005603aaa1ec88910b61832a1dc6a328731c6c3a8543789a250d639286f4a867141c28684d5082950c636d8326a85f1c7c1d08754a21313642c593790a951b5e1fc860c8da71b5c42f860f0da61b6c3959109064d1b5e3f6888f064e1b5c395542d89a617942f6858d26064dc2a15c1df275d50a61fd936ea84f06fc0de80530175) (ReplayFast.packedGroup 6 0x36ee39a852181c603443658ecc89df0a5405444cd903a235c447872e82a73dbc10c806d0882054c26692391ec513360a984411ede086403685ed099a3b1c0ba8ee2899b086429084bd0b3e1cd46dd887a82a7054c10c8f6f08821484787851d093a23240eb854d0ada15a446b88c50e5e222441984ef099a132c0aa85b510aa1e9a787c06f00da008c00c8d211d8e3d442cf85ed1e6e03d40e6813f034607dc3dc87770e7e474ca3f8f468a43054c10c8f6f08823c3c7ba91f90e6a15c427f852101c6034493e84c4a3f311047b7821900da3d8c8fc923982ea17b47dc4f0f80da3b1c28e8f0ea3f33dd42208f6f02a6038c068806f00da3d8c80984c511521b4481b4f7588823dbc10c81530a1e3dd4787c49d01c60344037806d00c253147638f01098a075c2f685e70da247247718f0f1cce05d404992b29eeb08642b494829edf086427ec019004e3dd420a861b082613f47b751c78c3e091286ac3bf238d41e6a6a84469eeb12148fc4f6f9df21cfa78fc6f30dda152a45ec8b51c62111482b48b5888610fc71742198432009c01180190b3e16842ce8413117a051c45a4f078e061cb23b6c76d09d522f60118019028e01c403588bd1b6a111478f48bd888610fc6d948b580e201ac6dc8f2508823c8210cc21902a6038c068806d00c2009478388b50882110c84088bd1ede3b2c7af8f7101ee09cc79394c924fa42d47a584c51e7600f42338489039a435473e4f6f82a622d410c8f070882110c45e851d0b524eec8fc9253263522f603791f9204522d6783807100de22d4813844523f2408245ac15304323c1c07180d100e201b40308025116a348c7bb8ec91eba111407b8273057a3dbc793927d299242d42628f491e7211cc01e8181039a3dd403e93e90ee522d610c8f0700e222d498e8d571dd122d678380e301a201c445a817902ea35dc7e69079216922d615e8f0704e603dc0a981d7247216a49dd91ef20e601c46bb90750bde1cfc1e088bd0d96038c06884c50d0e22d446a48a9893a01840eb851d11524ace07b8273057a20848ab8773000601f291ccf0700e208640a985a9277601bc036923920c63d9c80c903b0a3a494e13988f6a47301c40a985a9277601bc03684431eca4054a3a90738a2623da783cf0720e6148493e507381a2038c26291f920e649628fccef91dd13c1e038806b23f10866038806b04323c1c8fccdb519ea36e421f8ee91b653c1e10c8f070882110ca628ee91e413c1e0a985a9277601c40368ec91e0e3c92842c513119124a61e291a28433054c2d493bb00e201b40358219125238c46e58e351a0210fc7178f27216a536c6f649298b524eec038806d1252418c7b28f078a26523a494c5a9277601b4220844321023d9c82d851d1e4e42d4a3988c88433054c290821885ef35dc2228d6c843316a42f7873f01c6038406883c525664adc343830e82a7054c10c82f7125211042218f07210946de84080e301c203443688e4709893c1e78385dd20f9421617b8929043242128b6c215049542162208443128e420677c8d70a0f349f47edc6790989367e161916c92530bdc10c806d00e224a47bb81531b3e17947e6817501ea35dc03790270bba00947ed91d3200a21c4a5493349fb701b40388f770bca3f340e4817501ea01bc81380e301c2037c0688061004e1dcc3bc87bb03ee07ec0d183b72346412415e887507760ca483a83b324ae170498990851f324d040d390811d6e3ca623c84649e4f038c06884872972131270dc271226524a617b844502a608646cf85dd125201c470d8d6d24f9386e77c927c92530bdc22281530432367c2ee8e1b1251391e862830c925301c46b680d101c624a270dc0d101c613140a9821905ee3c9c6cf48b585de22d2439cda301ee01c40378fdb1d3e00f414a8873236e01f26d1c2e304e6528a6cfc0e301a201c48418d79088a41e47838da29137226c86f48f98b3e104a17bc1530432391c038806f00da01ac2f282f71c6238446e58e351bda521ca6d85c7257a236446b86ff21be156c44388c5211e524c3a2862511a50bde0a982191c8e3ca48fc80d101c613142ee807100d60bdc47c90732392366c21f8d9891f3034407184c500e201bc03580270032009477c84152392366c6c886d10d8a53243258d951b3e23e46c742f7a3f2034407184c50d721794038806f00da01ac03080270032009404992391c2e37146f4843f0da21b1428a8177039203c470a8e0f1c361054a6482c1093e19446fd915b052a0ca492982f6a47347e406880e3098a4f9c91c54818f7a1f8a9f3cef901a2038c26294b92165495614a9124a4731794038806b0da21b1492a92391c821894724523980e201ac21f92391c5149562f2807100d61b4436292551c4e10fc71452558146024c038806d00d6018415e93e7247239046e78df11c9214540bb81c9093e455ca6c8013085d48e603580a327ce01c40368025087e01146e88df302ee072491c9297051a0a544388e06a473037c038806b004600640d181a7028e378c9869380a3f3034407184c50bba01ac684927ca39300649b990478d021cfa794c1530432391c7949073208d435615e820f052a454405484230f061f1412b507380e201ac6848d05087e340a823c67921653cae137946c9e53054c10c8e471e4f121c77c90b29e471aa43a94ef9804e)))) (q (q (ReplayFast.packedGroup 6 0x178410c8e369a23009403588b50bda38d2458c06b04a6009447c88b51c6a17b4035825302a601b46e581111bda07240aa850f116124a6411845491f301ac1298d01099922c6035806d04a6372c0128ded29b6232471a851d0bc238da266cf2711f21cfa129c25300f222c2129c15304a60094220844301c2034403784cd20b6357c80991d322fa3fd481b91a511730aa497944cd82a600ec129807d05ee093c94642f79e4e3be407180d10da251f4262425385ee094c012844300da13342f68f66899b009422185ed004a17949dd906b07eb147446442538ee61e743ba815300760094221812d00de01b403088a309fa3ef47b390191b46220c0e4811120d2125c1eb82530ebd0fce0eb851d02a9094e129882085ef1dcc3ce80250882110c0a9806d20b63d8c08885ed11723ee428e887c804b0fcc2f684cd02a601b403880251eca05c41f990630bca4eec8429064804b0fcc2668153025a01c4036802700320fd417b8929004a4efc8248f5d1a22104c20a85e51212187c8258d3f20e534460388d231d5203bc037900d08ce34443ba91d3049e3fb2688c0ef00e201b47ae806f201a00ec0118781014e093c0d181ab1a7e3fb47c78d1122664f84196903e804b24a417b83f302a6133469180249b47009c00c88a788e6429c439d371082500966d183f5025a038c068802700323c9c01284c50826105436293710c2e429c3354025804a093c69f402588e6119c0b880f7007601f43b987750f3a1e041278873057a00942f28dba804b01c401280a909de0a3414888a721da3f8a6ddc07100c23ae475a81d727d1368e07b803b00e201bc0368019004a3d4c7bb827302fe01f43ba877b0f021fa46918e7b1b46119c054828d052a471c7a44da380da01c40378f53057a038c06880270032131420a86b90c3e0bd414a8f489a473be407180d100324b848b049298bda0fca455c2950149229e038806d1e923ff4088930685ef0fcc26680e301a23b1c2f580710e7e17b417b43f581c224a21f9c4cd02a601c44558fbb07ea3ecc1f988a70556348c0688019017201c469a8d9b8b421cfa691c8a7055601c469a9250914f01c469a80e101a2006405b80bb0b4e1d6e39f86cd06190fce038806d1e7204440378fab025a52fc01d8061004e0064749809301de1d6c4538783014a029c14684671b363e848e9820f0eea1d7c89783f302723f142728412914f01c40368f39022201bc7d5812d297e456498393191f811d6e03880df0046068c45343f582a601c445584cd01be008c1fa81a30eb6229e0cc8e868eb7054c26688ab00e20fd40d1812d297e01bc7d5917d0ef61fa415e827301ee034400c80b7051a0dfc17943f580e201b479c8111025a52fc0378fab22fa1dcc3ba912f0f0203dc01d8061027213946918fc507ee0fd40538e411d263ebc8e08fa10eb6026445384791f95348e03880270032104c2338489014e3a4a688c07100460af416493e1207d25468be82bd224522ae4a881c900da01c40e68f791a4613340a9817b025a42cc2ee8d111ea2070c4554d47891649f269fcda300e2528c694c2711fd9254626681531a521ee46dd89510eee05ec07a803b00e201bc0368d3f1ea6351c08892371be6409a69fc95102f603d409680e301a245f48e98d3f1be622ac75985a11e8d3ace07080d100e24e3425e8489061a4c726f9c5e71edd34fe0388019004a4ca469f4dbb899a054c0bd812d264634444554d9b803249a2694c4cd02a605ec07a81f71a23037c0d1802300e2054c26689511d0e066c2ca81ad1d5e34447938eb3088a36ec75b4d1180e2344439f4951834a068c03880df01a2008c00c80b90b3e12244a8819b1a5235b47b74d2981a2006405c84790b3e01c42228d290dca35dc2f0858a9a53034400c80b90b3e3dba4a8c0711a523dba266c07100d6054c0368d051ba2044426689511c96366c6f9816f039205548ac87b90bce47e40788f74a3f3179c035807100da37440e4816f1a0a07dc0d68f749bc706b46f14e41812e08543af4de381e2029a6cdc07100d625442f68e4a92a301ac03880270032254427284e91c82104c2cf94ab00e201ac682873e92a301ac038806d1ba205cc09689511bc6366c68280d1003247e405c80b70d0e49428fcc06b00e201b46e881730a9a04b446288c90b4a4d926f1c06b00e201b46e881112472378c0e7927523f148e606f8023222d25462a6807100da4dc44a885bd0a8547e602081ab027147263cd87ae91f3009c00c859d11f13b362cf92ae928f06b494c44cd82a601ac038806d1ba2251c6f9816f022204b407180d11d9a1314233859f099a392c2a788c50a1a12246cd8f83808203c47c144cd82a601ac038806d1ba205bc718854d0e6a13342254ecd82a601ac038806d1ba2251c6f9816f1a0a04b476685e724f93b3625e806b00e201b46e880191c96144c2aa854f1c9a235c46285dd0ca250ca4a3c06b00e201b46e885e50bda39342898e4a843301ac0388e3100da372c28e849d01c6038440c8855085e16e431186250e82346471c415382a6086476685e7128d3dd66cd8f6f8e7e3d4607180d1091a3d1e8e484c49d9b01ac01180190df6051467a4d198d8a1ada43dc06d00d633dc2f387350a43148439f415382a6086476685e700e221ec68c873e9e1f0cb443a4ecd81c60344763c6cb1fb5) (q (ReplayFast.packedGroup 6 0x4849844eb98202496a75bc0fd25c13ad633b93608b0b079c2c2424f8c5e093a759c1e726193aa616b909e9d4f18943ae4e93896a3a2616d80ea9cf712c429493389cf30dec1ba8932924f1f7c33d8375070223fa489c21b04c923a6099942090af15bc39b47df8cea249c3ef867b11f60bb447447df91d219ec33b86791cf223ec49089170fbe08cc42b861507f2244a73cc093012e19ec33b88fb124208cc14c4e4f87425162724c2d104d5390e1198277270a216c3e64e41805e0074123481390260004007931e9be7046400e8031082e531c20a4de1867609a26ddc21b04d1368e232928e9b334f043364d3f8d7e4f143974d2981ee1d72691c6f306b934661e093bc87eb0f141fa4d11820202f2646c28f22c51d76a59875c96130854a244a838b9e4dfa514c37506e626724a3c059028d23de9c3837306f22a0a46cc383070a2d0a469c8d328023e1246bc59d0a0d23561fe83fb16111d1e01c87468b0b04a42c248d180d603ec86748c9841e0b2412a48c581f64c5a461c04d218d22fe269858c9163079c0a448ab8dea0f84451c603006921ee1ba8c8c90bb0f7485247f78c66518a151c61f00ba091415192f28e8f03bc9d8807c8c4f52841398d288a43040c90a451f87624b9c1d544fd824244a2210c42109fa28b411a8a3e89fb08c41198a528843285c514823714310c26184868106210fd6084820b06120c4418ec5a1208d0bde08c833d02c9094e3458747113e1fdc42e83330db6189a127c6e90dc61bbc888821985a2099a10bc29d00ae02da013c7010be650f439540258c4a519a00cc027003200940368217088611044588f70842f01b4035806f1ba6371421f8dcf1e4e0bdc6e4821727763754288824f1b8609bc47b421780da01ac67b90b282a7169c0e14061835a22aa013c019004a054c013844100c200ec2f385e10bda01b407180d10e7e37cc7938f371ee639e407a817b039a1b2c905894680c301b477c8d20804f006443d82188033009c2f681530a3e05c44518025088213f401381110432038403780610bc2179c21081c901ea085c812831d00320fd210bc1530a3e05c40128441004e1534088812d093a14741f988c904a61e9c2b688c510aa235c10b85b4884301bc0308fc91f52075c24e851d08424acc7d8451f804e054c10c806b0a3e05bc39a85ed0bce33ec290481d8dca1b842a5451f804e086428f873511ad147e27e80270a9a00940a9812d00e201bc393881d119222fc2b8851d0a3e167428587290dd61bbc44788870c921dac84786890e8a236435188d4903b009c2a6872f111e20740a9812d1212231422683f707f6230c46886f90d064bca4a8c6830df2425248ec3b706dd13f627e802691ab1aec46a48f98082251a465c20f1e5522a62c3819a8edb072407c91568beb090431044cd86524e4a210c7350da2534432e85e726d90fd60e4811107ea45643dc81f703f606b41db91a31d4d00660e480f501c2034400c88b107ea456486c87b90ef207dc0fd91d303460edc05c80b7097a0c446aa92651fd50fd61f993071db50c760e480f5022245f413982bd0ee61ddc3ce914510fa10942109342842f1cbc265876c804f054c0138171004a110401d8443022204b403780611152228c1fa84cd11f2232448485c70b7a231446c88cb099613ac41888470aee15e424b83d7039e05543cf87a70f5a1d7c40c842f0e0e17d410b87611f5a0c7491e48f982a6009c0b8802511520fd426685dd11461104221806f00c2108447c9023236e3f1c98d80f50392254247cc02502a6009c0b883f5099a110c22090811e4e42ca469c1ad034a3a22266c0250886110484084cd20f922a646985e5277617ac0a9802702e20094220844300de408c83e91b711524c6a469c5eb004a009c221844121023ba21fac5a90a3a4eec464402782a60fd40b980250a2a009c038806d1192220e2f28542804f05cc28a843f022201ac46488b11be207240aa879f0f4e45643c088190f72009c44148b19df21332441c06d00e223242a1843f025a038c070806f00d64d9c70a88c50ab6235c2e3888311a6189468c8e489107038c068806b0c46193c21784c5000e0f5c2338de31c8611e46cc402780da01c42a1843f01be01ac0138019018a108c46994930e4223142a3855b03ee235c0d181a50c9a4c3420b8de087eb054c0888025025a01ac45883f51bea072444184230842125c46988c902aa393ca49879f1b4623143c08e4507ee01244618de308f23672441c8b100d6054c1fa88a31bea01bc70c8219004a220c194832d1c7e0724037806b1c32044403093191c560af407c80cd22ae1eec28e949101c2037c068806b03f607dc1db81a3034a0ecc9898de49107228c0e4806b1a1201bc70c811101c2034403088830f3e23e48a980f101f2367471584cd1c8a0f4c0248e411c421b4414e830c91f301bc0358e19057a0b241658e2b1c7e435472943f59162009403585e527760fd472848b180d600940a9812d02de37d445885eb0bca14349dd8e510a3a2472458c06b02a605bc4588df4916b1bac3798360916301ac6848f27216908660a9806b043222c445a817102e638d245ac8b1004a01b40358dcb08863d9a458c153025a08642f6948884a72424464421980d601b41298dcb00de384401288f9116a38bc71a83d311621e9c6888ded0392) (ReplayFast.packedGroup 6 0x26c2666c67b1b3528266668a090aba153c5054ccd99ce280c2ab8cc89413333c2a989ec93d728244f5855d0aa633325b8c9a30ac22f424c5cb710ab6157c4c54b7196e215844c64ccb8ab615844fb4b7399962dcc2b0898e999715542ac898a9987330c2ad85511995330e67085551985339623b873e941333945008557198d27ae4f5854f1411552e2a392cb0a81552606a80d307651c261ee84388a471c242914cbf87fa32fa451c12d1145551e03d8e08a92708dca494835906a15e2aa2c0d70bb132fe1fd8cbea8070fe4a0155438e6a3d8aaa0c5cb0ead4d1e9a38750aa7f132c2678ce4aa7b12fc25b80eaa937169428348a38146070a41ec7210dea180630088a28a4720f484784cf0b5a148c3a4814b293554ee1bd8b66a80f501c443553980f63802a9bc8090efd54d62ea8750a9f353e40754cbd87fa0fec65e5533819a21442da54a98ad64d92570d4a907022b82a54d4a9168954c62d394ea970b2e1460548818be62202a7ac5a529e954be0b88f5eaa5b08cc4ba552b90f21afaa94c1030385549e01984e2a9132f5c1bd8c9aa1fb43f4a448bc4aa4b0fec5e750fd86fa43f2a91c37b294554865b183811779547e971843caa3b4c1c30a551b837a06fca8cc0530289545e0928168aa2b1c6c3a946bd85da1af2a89c3f129a5544626d86f4aa1f0bb469f550da25e2042a85c01f005e0512a83d50700ae0702a84c3f721d54436382910d235d541e0de81c101fa02eaa3ac01f0066104a9cec6f90bee4e725dfd475177d537ea6f8bf884a71c2c12950afa47e42ba5dfcb3706fa2efaa82c16706ad540e25684af290d54061be8b2ca947528c59a54ff96720df45e054fd859e03fc18652eb813a4baaa7dc7050e0630ca898c0e901ae0c321f7c3ef006904e609c913103ed3f5e37c8fd6a9f3080c1e64b8587022e12a7bc5ad297953d6268856b0a0953ce34586baa9e30884120457b830e15ea93ac4cf24e953be34190a0a613134498454ed80a602daa75c67f24ed4c262b593088c071c8c30186f4a9cf1bbc37594e6a9d30e045b554e784c21922570c23315c1539639086f4a9c7165c26994e180ba016428545f58cfa17d2a6fc38116f5519e11a8d3a99df13246774a339466519aa41c237046a2ae2a33d467290528ce1bd8383146528fe1c18a3ea9bb2f1c1be8b3ea9b7099432454d1826613b2a64c05d082d53161fe936ea97f008485e54b981fa02daa5ac7170de952ce09889b0a95739a428e8e6e963708c458d4a4d966e0e145264faf820a3ebaa1ed43d10c152a611a8ac8a94f0e1452154a386fa2ef2529c38514a552863758754a13b17cc380909ca92708d455f54918e460d72a47c0e50415257e099895ea9130e045b454878e261d42519c3811465520e516837d148d51fe380872aa89f0faca2745f5806600842fa546786fe519aa3ec381147151d61bd838116c928fe1c08a3ea8e71bac2c65467870a2cc22fac3ed07be17d2a2bc4130c41514e02a80b8a8931b74278543d907213ca87fd36f21fd50de5fc8383154950ce11a9384953f0e0c54f542d87fa43a2a10d421123150963628750a8430dd449d5401a8020e0c1ba88dea803236c1bc890a91c70e0c47153ed826a212a9f3c71d0de94f7e38a8648a7a71c8432451c39ffa0e0c8e153c186f2292293ac5ad0aed2a1e543927497774f045dd5303a60617ba9e0c37b06ea311a9dfc2071fc54ef616c81e507614eee1b98bb298f70dd463d4c5786ea315a62cc37518b14ed61bd8c4f86ea313a9d8cbaf06e62f0a9c3c37b13c14d860c381bea68704cc995c317064d4ca626d803499570dec655531f8266467a657c37b195d4c76018802102894c6e2cf9276a62f0de452853138e421502986c56d26131c5c2a0530790722182973c71b0c91222e445889ea5c31bbc3748540a55f1a2c3b8529783c604840cd528d8dba13b2543c38306f62a1a93aca5906fe2f2a934c8890e55496e444872ea4af1cd46f647458e0e1a2c3a25253821a0c4287bc15121ed490609a813312e148e626e86f4a4634dbc444495d826a04cc4ae520b8042091a8fec1db079947e60f281fd037d479618082b6a38f471c625c37506f6312a8e3cbab06e62efa8e0c373177146de1fd90eaa2fb10d4324515b881a455611f86209117222c86f514183b603aa899c06522b543fe444910292230064488500da0e6403287ac36b0795320e1ba8c82a1b72ed41bc8a56a1ab1c4c3aa50cf8236051a863c37512b5427e840908586ea0e0c5375081949a0de45d5507386f60e0c1ba8a68a0972ec41bc8a52a01b403481fc37f06e62912812c37315994036523837917492eee5dd8373174d3ff65248379174d3f8e2d091e49fa71c2c87f4fcb80ba48c27e4c0f1252d3f1e0e891408f2307443c84fc581e64552030c0f900c123e607888f89f83024ca2b4fb381ea49027d8c1d721b50e6e162839a8f0f0aec3c348d181362342277c04309dd3ebe168946e9f5b074ca294fa98b3250927c7c59d28593e1637d94369eeb127c9f64f73821a4f4a7b7c2d327bd3d7626490f49ea704348d24f5180824caa13fc2c504fd3d2624d84589e8f125c44a488580d222126f0c2251bc13ce60f388a8842f03fc10b4de38082378a795c59f1fa53c9e0ee81668c7b1c7431e4ef983d247f2774c2df27693b6e0f692569d8f))) (q (ReplayFast.packedGroup 6 0x5a4608a8154a66b088499a52ed8b3a4bb2b47c115031d4fde9fb828aad1b079497d568b895a516ab44c9090b3a17840f5850709ae059ab43c61f2c895a169fb90ecad07474417956818c5e1bd2b3fc27500f959f639f8487256e59ee08684c4acf314542b15677807201fab3ac0d301ce1312b39c01d2cd959c60f5816a8fab084414787d4acdf398472d87d31cbd59b60188414aadb00cc018956cacd705bc731480d901a1e22b34c67b2ad1599e11182d704c9599638a87172cc709ac072816aacc307740de55bb824256ea026c04d02894b0e0b5816901a64b0ab2fc4ab07ca10f2b2ec8170852596e00780150495596616a91e9216d595e12793fb0c41585633b9614acab128434c56538d020ac2b28c5950b821632b27c11902d1593616f826aac9707a40b556498b7e128c2c5564785c61afaa4ec0f7293a0202b22c05d0491590e2568464ac8316d40c787ad109d58fe33c9276ac7b1aec43c860cac77422428256398b62033234fc4a30d3e19aa83cd0790e5158de26e8546ac6b017475556338b9e55fab18c5751f1934a615e8d28864b216c4198615064a13c2b17d32f094a15028aec1db013a042c8ae562d8a7214cc9fb51e180c64782b15d11104d158a631d90aaac4f00ec08981a501ea063caee807eaa3f378421e951f00660d1c1345469893a51a2b12c10700d607b490d5623813e0b5c0755621892e0f5c213561f8226071c0c752cf888a11a4967561d851608ac335561b839a3ecab0cc1211e711e6601d8798a4e7075c93956178202128c23c80b900421192b0ac5f90cd9584e34e866c917f165c45f56119066206ab07c1751e953efe07b80809ed33da47df8e36ac1b113c335493586360cca488c911003224d29e2d3c50e55582e37886e906b958260f683b4ac0f1914ac14061808201821cdc1d10735580e0b79602a05319d4814555d816a55728adc68722b54d8e341936291a307b4468503f86f640fa277c0f309dd3ea633c8fa89ea303c47a8548b8b2a522a0cbc59b032d4df62cb937cac0b0464793463d8b3a18f291bc173246d44de1669136a2a701948a9439783960e5a933c2c324cd536603294d8a93309c4a4c516f8c4a4fbc8b78258ac070724ade56018f8e1de403e800504ad4fae04a93eaabff0c0417d80eaabfb016c8738140abf71c4c3a882e121a957e637d85711ac557de8738c56abeb216c30a55f38e361ad43a955f18d121aeaaf7c05b082557b6085919aa6a71a949a955ebabd21d4c3aa83cb07924f6616a93d8abd30e941d180eaabcf0e8c3a982d52241579610483cca3cb02bc8f255e38cda3aa432455e18136028424955df8dd61bb409540fb81f602eaaeec7ad0ee9576e2af855b13cd5766103932293670e2c4d955d786ea2b8aaeac4d309ae445aae9c1db222d57460e181bf02364edaae7c321222d57361ba8bd4ab8717f464555118e4a5442aa8c373165d522e2de937e9dc33b846f6948b1b5d48e656a8ad107ee2b4a815c40709aa142a814c69b0cd93f963909238991719f46454fdfaaa241c2750d0291d423f7a755c0a12b853a8e74d902b1d560a4c7f84e9b9d360a3c14a8ea29d373a6c1488fe4ab970dd46265551a0fa1d0c83f4197832e5542a1ac4d92869572616782d50cd9571e167828aaa030deca8055bb83c6059a89dc0e522754eceac993b2ab3b5674add869f09463ad2ae2c1e5222d4cf6017933cab870f7c01a55c187be56fe2518464a3230ddc8c84c8b803e00cca2b4c0d981a0dd464555b7ab6e3b9c6dc81751d9556f60888154ab7717d423255b986060adaadbd5b51ba605ec79d55b582de05c46fa55b386d652baad8c5a11fad56be2fc8620ab5b1b441e643eb87d611928e0c05526e540be1ae8359205b07a40b34c5998b20dec8e04e1fa05a387c220902eab570fdc23855a99c6a40ec1399018aa8b034caa255a7897a4dcaad2c2dd04cd568e2588436ab431be4a3d559f8a3a4faaacec5f90cfa3ad4338821d2b2154fe2318eb4a0db0dc44bb4cefa0a241ac3a1906c99d354fc6778ce8aae306542c64f1daae23c72acdc7232b0e1bd2accc38b1841561601d807eaadf04440e49156aa7308c4a9c51d795da2bfc1c48b0695cb56148eb8ae4a8ef55bc70094771fa9565e1ae9595824a1bd2ac9c0d501a60ec2ac8c6710d420a2aac3c31f2b0d492602b9248ab1f0cf437a558d81ce10daac5c5312b13149c37a557f89b25562ab7d57f2add561e1908034ab0b0e341c98aee91e70064479558385be099a959c067256556062d2927caaff09d41378e10aafb1c9426e83210de955ee2d29089006a04ec283556baad62c1aabccc6906ea2f72445c5a91115507ea0f87252aef1bcc1ac4c2587160e3461255758ab6317aab8d5711ed955ce1c489d0aae305c471f556fa01651dc711556d86460f82409c069102555ae1b98afe98af016c0a24bcb97960dec1b98bb69797315c5e54c5998b22f32ab0c7192ac155a62d09276aacf047408f86f4aacb19ec93b556389521adaab0c32106b1557e0ef83b0aabb169c987555b86de0d62aacc59b0b15555e09185468f2308543c855558df2366aaa9d35101d602bc7f1555189c21632aa7c5c902c6152aa82c36f2a0955362d6888aa04b40945674afd86ea2bf2a5ec6f91999222e44594bc99532fbc1bd8ca8a70f464c3da4ccfa70e) (q (ReplayFast.packedGroup 6 0x5cf60378d0f2cfe01f472d8037043600fc01a83e11ccd5cee0ea97399cc60d1472a573783d6059ab9ac28f1cbd5cce0b68e54ac4b1274b128e6eae630f14731572f868a398ab96c9131cb55caeb339729867e398a8b6c09722d95c9e0e697258bc239bab91c26f04e6396c8c78d88ae43189424f91710f8a10a400a8024ac4b125c73580a12c495c7e2398e66ae3b459c6c4571b8a7643428f7ce55278647bab8ccd0f0e7d5c5e13a8e5aae2b07a40b581650a56007473684432e2702246c457118e9e0ed2b87c1c52e1e396491a812102d6395c0e88d191cc95c3e0e38ec71cad5c360108088ad3f18941e9849f085d458e8b183bb03965a7aab9c2a72491505e3189416a30f02bc0e14ed3a5b203aa5d2cb4d06ee0df45d24e839d063b4a7dec5330a724442799c9b32ae627824d9c9b313753aee7de8ded02f23cca73bc17902fe060475d4dc781ea461a6d5cdab02e6371a739ce7305260a3c73b4e739ce60a447a1570ba482280ab84c53f0de95c1e00f80b9055d5c160b187250a8928e6b829707147204cc5165707825e04c459b5705931a255409a8984aae3166cab84b4d86f60e041ba8b4cae0728a44de837b1335322e0198227191610628d6c4b3235944fe37c913ea35b581c3228033087908e68d6837504715bc604b96f0a5b3172c96c570180ba1062b7fc6f706de357ab7ec053028d5bee02d8146adf31bdc1b78d14adef4ffc9fd82b4ad1712f420854b3a2ae5364550c013084d26d64b58aa1026629522bfc1e70afe06724d9c9b31369490692094b314b55666b0e866e99670e34acc4c85990a310c1c48cb28afb2b3ca418b0288f711ec2be968aac8b105c0199644adeb19d493b56f389a25392944c0a1013e4a2276cc4c90aa213b2469c8d31db14ab604d809f25595bc61629152addf3e2412056e585260a4477750a18d0e4282a30c0a1013e5182953d2a70cdd3dee7db81751ec13b460b88f129d9f00e47e248eb91d63b3a745ce8b1ef606ac76e4e8d83563a32743ce871da1364e6c996e51b1e0a3c6ca56e585220a4c6ff56d78b2a1642b69c4d10ad2151a70ec1a703ed37f628084169b27364c6fe82951c391f3e3e78326ad9700cc0188322abb717dcb6545bf8d0249da22dc45b0b7e162a9b6c68526d953e604f80a1251d4556342840f22a9519e07f80b8849f4ffc127866ca8472664696c9b9026a256222ec45d0cd5346e37c86f70cb92abe08881d702a928ae5578235145528361398d2c93e711c4a11861493bf203c42040918da21972036c6f700da05cc0be817f012234c468d8cfb06de0dac1a09217079902462908090930708cc59b409180da05fc0be812d0dee34041b7898300da02442af85610df6277c0978bd093bf1bec546409182fe05f44ef812d0df21bdc37d898301220dbc2748d311a022c745fc8ced009e519a4efd6e52dad024637b898306de357c6988d01040a02424c1c2072bb2022c67d406d80da1bdc4d786fb140204d44b784e9025a1bdc4d786f9141a260c11a86f70df228344d7861506f60e0443089df132e20bc10395d9271a028c23889f2a81701741238033082d01b637d806d1346139e2ad899e80db1bec03684e6a4d357fca7c44e786ea270a036d5db0ab6139c274940b2da649a4036540b8df21bec4fd855b13d101b62a6806d281627b2934c6ff064a49a2b76d20d2c415bae23c810109461312a05c73b25a24864a0582e12db257b2b74c2070bdd44b6896860cadcf4b4490c940b07460e94af656e58dee157c099813114b15b8e16582bd1ab95b8615e8256adbf1e046f156dd89124cdab6dc5c90bdd5b6637086e503c207742a256d78dee1bec5fc8a01025e2a92b6acaa502662962b69c12d0e761becb69406d8dc21b9403680710a8d5b4e97588ae93ef26944b2813513ed5b4633d85ff0cd95b3e08d8f38ad9b02bc15b52e98df64ba2b65d6670c915b2629490d0ad8f0ea40b356c58dea1924b61d1112d8549e600f9278ad870b741a58264ad831aa472756bf8d0a0adab5ec5a3081214129ecc4b527b15aee3549486aa5754ac30a45d78e3a175c3aa489387261c1449a889321bd43fe1fb90fead7312d42569326ad6f13641f5493584a224d2b5ac06300ca01a46e8548181ee0aec108803d051e09d4179948104715ace03180f705760332b58c52728a95a0eb3f82752d05375e37d8dd6827304440e48138ac771694b1d40fb809603eab54cb59165e08d455b50e189a24d94282805b21c147d6484859d0ad240a602d85049eff17fc8144e83ad523dfc74147e58f861f143de87e523e95abe08d811f0b195ab634d9326ad57027c16d95ecad5306b47414e81835a069474055778dd655da753c49f1d4d5a9e28a9602ad4b0f1497856a3894a10ea7c0d5e90ea93b9e2d1850c9d23042c2f74e859d0a06ac0d28e909d0b3a140d68f809da33b447344e8f9d1e397276cce6d1db2069c7734ed79daa069c7714ed19dca069c76b4e8f9da2069c76f4e839d1e06947414f7f83563dfa9e2d3c50d7d2d2eb518b9b04622d2ab51c23504662cb2b3fc03d2cfd5a8601e807ead3f07e43dd87e6a91b52340c081751ecd5a76b4e818102ea3d7ab4ed69f1b91583eb4e81812c1d5a7e0bb8e2aad3b38240bb8dc2ad3709ccb00569984d6099c1a39110ad2f00bc09f5695805a1052b49c0390149) (ReplayFast.packedGroup 6 0x399c8568e68811f07740ed8e55228e395a043c08f01be3624b97808681bf023c0728d0f01be4654bbf8e711cc60d1413597630c865ac206fc0df011e077472c80f500c607ac73781e31cae07a47328225038a034c072807d0ee61dec3bb91930fd204541329667041a086c72f8e5b191a5d0c13f8e6109420a3418686c91ce10456b97808e81bf023c07280df01b2343c01e803f1cb6399c10d826704ca1c8c1a7815d2741023e1128e55226a39c40478d891f7a465444c8114a26f5ca47324fbda26a39c472a8225038a03946c49195022a03d48d68e6d1f7a4f9486c8779010a01f4221803d1cd2517c72d5135af12034c00f90bd226e362472a8175235a44d473651378436088c72f822501a639640ed81df1cae399473183712d4a41b672f8e5b1cc20abc1478ab6822b39640ef8e6503c239bc0ed8e5701ca41b413382652f12188c1948e71228e128416687a5022a201442980f7226d41b672c81df1cca076c72b8225044641b472f51ad9b12089407a8175235a39c4bc4821b0446396c72f803d00fa1dcc3bd879d0fd2487c94f8e64a43f07140f29771275205528d6cd8902ea03d411281c529b222648d68001000600f48a98e5b05820b1c73093cf1cbd46b60ba8225113203d40e291ad00fa002c9fe51ada32a018c11281c501ea226490f914d1cae0b340f28e649f7b3624287822501ca39b4bbf85130a2a39bc73481e703c246b472b8e591ce203d4a2f8899243e00f472d408781ca09940698086844b034c0729607044a51bc7de9738ac0f3ef472a80d301ca581c6c490bd003e5cbc13256079f7a395407291951ce2398cbc2834512253ef60728fbd0652023c6c48225232a05d403d8e711cb25e140ed81e104364fcc9d48e6f2c0e188c73492730a3a12743d3881908593ef606980e504ca007c10d8fbd217a36248ca97851ce13ef60728265003e034c85e82248d2f079c3aa4367893e39c2112c0e51b1208949f9826b1cb609d4b9f8e611caa5cac8d142259b12018c0e280d301ca188c31a863b0c7239c4734849f044a39540f481e303d607747328e571cde39641668743012a03d4990878d0f26399c8bb88530d2e1ae41b382652cce083472f827f051a0bb41868e6086cf037c06c8d0f04c25cfc1a7815d2742396a112c6351ce218ec734849f1b120d9c7de8e6f03da078411243679b12034c07282650436396c13a8e611cc65cac188864f06cd5cae6c48e6304ea39841e283bf044b089472c4fbd9cd214747388623038a0ca40ac87a710323ef42178079001e004c8a982cd058e5cac732578981ca5e1e31a8266a26b36240e2821b1cb600f4bc297871cca077c0f481e503da396472a93a91cde03d4289807d226a0552bc3cd8904365e141118e5f2f0e39640ed906d1cad5e1e1118e5f1b12086cbc28e5b007a03d403e877b0fd24a7e646929eaf0b396c13a929fa53e3982bc1c08f1b115e0628894690b72214440a5195a32a5dfe73693c30302077472c5195a32a547e2f68e58a32b039468781751caa398c8ca8e5d068a09acbb182650c72149c888519581ce547c0ba8e5501ea071403181e91cca0b340f18e57012a1e4c42981eb1cde1d0c8ca9654aefb14bc99c84350ae20f9cbbdc59d0a1546563118625232a39a2bbbce690c4610eaa8fc4a129b239bc0f593c2a9b3127c250849b1cd239bcb648e6aa26f44dc7304fbd8a3a10b244cc3292cce397c163809701ca099410d8e5b003e09ac06990bd1b12226424f863b1cd108966c480f51cca071406980e500c6343c7de832912260994b33826b1cb6007c0198227044a397c311863b0c7218d413a86f51cd239c4730849f2e864c843bb8e672d42110c73684f50da2104c84c830c9f7b362407a8e6501ce039468797771cb609d47308e63253e39c416694d91cd218ec13393ff2a3e397c2878fbd012e39bc2509132a53f034c31a92b927fe4a7aa6cc1c5059a127ca6c851d1cde079c72b93a9012a454aa6cd4d92266025cbbcc00f1cbe10bc31193feaeef362407a80e50436517c9f98e690c4618d4738849f26424e947335775acfe396a3c7d667012e397a08ac115012a0714072878eaee70ca413257718c6a143c019976b1cd25dbe28e976d8a2a5d2c737576b896610f2bb4c10d1cc15d9e0f4816cae575cac72f5765857e0b347308e71021a12a48fb576384ca00bc0b4576187aa1152945d28b02b15d7e21b83dd1ccd4fd631182d71cbe025c1688e6105be39c403282b927ea208442987b52ebe1a62b8fd71f09895d7e3a18e6f0bca178472c8e6d077605dc0fd571d83aa0194196948522e646143e2801104b55216005800d290951b604b8215119651b472d82732e395d7615c82d105a639747328215065a514612d87a328a15d6e73880e9093e12847348e6f086217fc2de8d98aeb342f46c44abb855e0a3c13a8abaaeaf0eec41087b50f2620141948345248a395472b817522a6371c0879748aeab07240e583519caa0d44732559582465652ba9c1752ea3059472a524f85760a3c9279682ae67143c28e9732a62b075c0e981cd1caa395c98a8e58ae1b4b1c73150a9ae1a42a2ba7c01104ad5d36221974b8bc239b2ba4c1a303315d1e0e582bf10415d160cc8e56ae87025c1629172a40b0af41618e61240a397aba0d2e321495cfe1388e63068a39729d0c3e12741))))) (q (q (q (ReplayFast.packedGroup 6 0x399432387911cb90d563a6835507691e46b918e63258239822c9c7910c8e39740908e57024a0cac73884a5094e128c7348e6f0b2639ac31285750fce362407b80f51cc239642f68e6d088644d466847e78a42396407c92171cc11f1e98c8e628f23092c73287911cc60d04b8747918946048472b8095226e12543238e5d00ce1e54414832f1cd6125404a913700ce1e544148eb50f2215d42538e6e8f231254018801d08b2115c1ea8467082a399a197c495096612d42578e691cde1e44735424b8c8e397403381211cae025489b81d104960cac1978495096612d425787951cd239bc73588290f2315d444a432f849604940918d0f282e00a4011808701d6092c19581211cae191c72e8125024600c41ed832f0f8e39aa197c03104960cbc1ec8e690656048472b8095226e07443238e5d00ce048c09280290046021c07583db0f2a20a41eb8067010e343c22c85730fce1bd433287908fcf1d2c29e85d8865f092c19581211cae025489b81d10c8e39740338031024604940148023010e03ac1ed879510520cbc3d8810f1a1e39bc3f38e6b0aea3eb41b88e5f0cca1bd422c83d71cd214fcbb547e79cae1f1e03386670f231e4472f43db9a1e0f6c737849d093239a473585b7aed6198cb8443db9a1e0f6473483db092e39aa1edc4c307b50f6629d976a865f00c409181250496048472b81d1012a44dc3238e5d00ce0cac06680290046021c24a80eb07b239bc3f387c71a1e042c90e81071cb239846c483bb04e60be435c832f1cd2125c73583db0c46367c3338e5e87b71adc331874b0de90cbe687832e87b3343c24e8e69065f1904a31432b804600a404380ed2335092e0908e5703a2191c72e9137004600a40438e71049603b407584a5094e39a473786250e860cac43796548657129c73784a31cd615d406288510b6d092e73881211cae07443238e5d00ce025489b94e721ca1e4c8b9912b22e24f3c287959f1cd21894b4f8f75085e399c00a83db07b2092c12d832f0656446473187611b12221c221807b0e5239b439a8a10ab3f00c496d53cf8242395c04a913703a2191c72e806721ca1e4c4298031279e39bcacf8625087239a2acfc743226e59529e7d0e500624b5c73496710c8e397431280670242395c04a913703a21e4c89583291612096c8a78e5f041e5c8c72d93cf1cc1439609181210942127c24d8e6f1cd239ac872965ea9cf021ca7387210e4605aaa73c1250246343c2ff86f4a8a3048c09080310942127c7378e6921ca4292323d72f28a118fe31f86470de9532e687808702d61c84b40546f805e099aa28c02f04c944dea2882b9005e0994a28946f1ce20b3489b546fa8a20ae40179786a8a3008c72e9205859639c404384a924094f963a083b4a79b521c1b6529f810e059a90fc1671ca9474e18f94e70c0546d6165851d0c4a51428cec49f093639a473580a110fd20063a08e5903920ca407680cf1cc20b7c04381751cc60cfc732976507760e6440086350eee4fccbba4fbf82ea0724087800327525d248de46a584e63efa035c2e100d6021c08283bf233a0c441d986a501d546b616a919aa32b463c72d43f587a6127c21f8623085220643be803f228e39641fa8e5d226a5c8c73043f5807e0f4c24f843f0c4610a440c877d22e201a42a683f51cc203dc13a807f1cb64f0c8a583451cca599cb8797431cbd0fd621f803f228e39640438d0f05a20fd28a3c0f5030201fa89ac6890da2398c85d93db059e5b4286bc2c705013ef69ff8e5c919344ac58448998a1e10d21a7c03f1ccd07e606980e50da20c340d4d0972ce9023e24e834f1cd1021ebc180871cba019c0e2808f1cca077c0f481e503da226472c8e551cae4ea473780f5012a06a4734834f03f2436443e8e630a1e4c6442e8e611cce0af4139803f229907e60478e6503da39bc44c81e503be396407a81a91cd20d3c72b8095010e397403381c50ef2474c72d81f901990d3e25084991ce2232473541f9810e397407282c3057a3ef20d4c08f1cca079472b809503be396407a81ed1cde07a472a93a91132021c72e81c501ca127428e83f32566567c86c8e6105861de472f91d3279a396a047c0871cba071407282c9011e39540f181eb03ba395c7378e59012a03d40d481f91cc20d3c86b87b503f5435e0438e5d00ce07149f488211cd6128424e8e711cd223261f287f6869f0edc8d141f98352023c72a81dd1cb203d40438e5d038a09cc1dd81fb0352023c72a81dd1cb203d40f18e57012a07ac73780871cba0b2403381c50f6a1eec4109601093a188c1a78e688353023c72a81dd1cb203d40f18e57012a07ac73780871cba0b2403381c501ce343c8ca977f1ce2398c39a977d1cd2127406687bb119239841dd81a903f12326362967501a64bd495c408f811e5dfc45cc1752a3d023e0438e5d065a0b240e280e51a1e23248da808f02b2395c72c81e701ea3c3c7378e1b1cc2144c72d8f53117239b2464c0871cba0cb416481c501ce03943d290d9100a44ac464827104e6396c7308e631ea61b448d190bb05360edc72c8e5f073203d404b821516121d0486b8623216e39c2464c0871cba0cb40e280e52996232489380f71cb63ef672f93cd1cc122660ef81e91cb205d472a46438cce39aa1a7c499044b4de4735415d81f203dc72c85211b11045607b967e81bf) (ReplayFast.packedGroup 6 0x8c014802f010e125424f849d1ce239bc16f95ed243a09b40758321020e04ac6c484e109ba2004aa245b7805e16dc16e972904c916de03a81872bbe00bc2db815d1cc24684168921723460c841ad8d89078a03d472c46658e6a15c22dbc0751caa399431a8e710c5e16dc0ab8e69093e073c89b80950c8f043cbb791848c8b39b428e9724872f055c73480751caa02540e7810f226e461428a8e6d0a3a39bc0328371072e178c72c45b782ae39a4738849f00ea39540e7809500ca44dc0878031005e0ca41ec8e6102ba0994b33878d01d2397c3d68371032615cc6cc415780ea39540188d0f02ae075c0e78e6f1cae12c409381291139055e03a8e5502ae199472e8e63065a39943238d890b6e567c3118329226e021c3c58645258e3982322c0751caa055c731832d1cca191c6c4959f0c4644dc087803102ba09cc3c884b30f460f0472c81752c02436432247a3ab3e44dc2db86230c8e362403a8e5502ae0cb4732878b0652021c1d54791a26e16dcacf86230c8e362403a8e5502ae0cb4732878b02ae0ca40188087214a48641da478b85a60b647308e5f02ba09cc8b646658c76567a323c01d011116de00e971302ae0ca403a8e55005e021c32385b7278605d4a6c8e631cb239c47748e5d065a399417083c10755191eacf815700ea395431d8e5d065a09cc73287c71cc116de06280c9092a567c31180751caa44dc0878031086a143c0aa90d92c0216da322c89902a918fe73293af1cbd0f6e03a8e55004600a404392ab021a39948fb832d1cb9055e252801d2e260f6c7308031086a1374287843700ea395408781570a5239bc0eb815b21b222e40ae862300ea395489b8d0f2d36397431f8645024e39c472b84a127d5055e1ed8e6102ba00c421b8623086a137486e8075226e15149e1815721b25a6c2dbc63b1cb9164e13986a5000a09520abc0751caa043c28785292786055a1edc0751caa043c01883db05a20b4c1678e5d1cca397c21a84370a1e188ca2184238f462c221edc029010e21fa1ecc2d1005e5dca1aad185069f0ca4134424b8f6620143ec87af0f8a0854196827f04aa0bac9224075a26e043c0188d0f0242048c0928e57012a092c1ed80751ce20b5417082db05be39847328e5f1cba05741b8806729ce0d3c73483d91cde16dc7358fad0932450a1a7c24b00ea39c416f8e5d06aa0b6c72f801d01aa0b547308593224e0ca4043816b049601d473882df1cba0b6c72f8215226e007406a82d51cc2164c03381211cae0b84732837102ba048c1ed8095024a043c0178d0f20da0d3c0c987b30f621f64066827f093a0a3473782450a7a4a021a7c01d0496035403a8e7105be397416a8e610b260b6c72f8355042a44dc12b90bd1b12019c0ae83db0242395c04a85730c8e1dd43c68497084639ac35290a7069d191e12580751ce20b8409082db1cae399472f837105be191a2c9c2732eb10d5612580751ce20b7c72e81211cae0b8473282db1cbe0dc410a91370b261f0a03ac3db0496048472b8095024a048c89b8d0f06aa3984168866500ea485c6c4878b0c6e39a23c5ce5d00ce127c3c680f5226a396203ac6650f86092c1aa8e6105a2397403381211cae0b4c73282cf1cbe0dc410a83db012a44dc872878d0f1639a43128025242e362403a89ca8f17092c07488028ccb048472b824b06aa39841698e65059e397c1b882d10c8f397410a91370b2745dc142435586aa39747318123024a00bc1a294cb04d10d56b91815d06aa39bc25085928c83057431288cb2329164e1ed80670242395c04a913722e645c43c9912b010e164c7348625004a453c00a8329085e143c0b54593849603a409281230062343c44e443d8f164784311803f2ebd0d560188355093e4bf4734435582ba0074b8983db00ce048472b8095226e45cc12580e90062021c1aa8e690c4a5c848a78443065249ac73643db849603a406a81211cae049409191370062008c01480c103a6071c0e88e6f1cb2399495485211ede0b747388d891cc2397413983db1cd25d3475343db9a1e14ec31b843c86ab14ec21a424b8052008c043859301d633441aa8e7128a2048472b81c707b60d5473880290046021c2c980eb01da191c72e8067012a44dc3c9885304961a621edc3db1cd2164c018929c8497048472b81c70b260f6c73480310e824a743238e5d0242395c04a91370052008c043859301d603b43c8824b10de39921edc3551ce21e440148023010e164c07580ed049639943238e5d00ce048472b8095226e189424f810b1cb2071c3c9914f10a60ca49f2869886ab1e440148023010e164c07580ed049639943238e5d00ce048472b8095024a048c89b80311a1e21445088e6b0c820d541ed86f50cca0ed472f832902c2085489387c30f8a45dc4119173050a062c3f34355810e092c1aa8e648c83343c0438123024a092c7328a111cd621443118641112a39a2508c66306aa1bd244ac7910052008c043859301d603b41258e650c8e39740908e57226e125c44a8e6f1422071c668c10b1cb1284604a914f2cba0ca4b8a4895812a074c437d1e7229d21460148023010e164c07580ed049639943238e5d00ce048472b8095024a048c89b80311a1e1d043a6874f0dea39bc0e986631cd612642ba80cd0f2a214441485bb0a1e1f9e2ff84592ed60f5c73447918496)) (q (ReplayFast.packedGroup 6 0x3964a9e82df05aa0b8472e8e611cca462c7878d8880d7009472b80751caa44dc08780230052021c0358e6f065e056c0948e71049612d4075810b244a041c72c8e611b1205d43b6412980d639bc0ad80251cae008c10c81571cd2064c72e862500d639bc0ad8129065e01d472a9137004600a4b91812b03924cbc72c415b865e064c72e81571cd201d472a91370656056c1a78e710c4a5c7473282d305b2398472f97231b3e1f2c40c93ef2d3e39ac8538e6682b703a419781931cba01ac73781571cd201d472a810f0182057473083db05aa0b3c0ad8e711cbe1e9431288c8869f0cbc0c98e5d00ea395489b810f05c20b6c7328e5f03aa0cb4907432b865e064c72e806b1cde009472b80751caa44dc08785871cd60264195834f1ce20b8473281d523d50d3e0128e5700d639bc2c38e6b0ae60cbc0c98e5d02ae39a431293f0865703a4197806b1cde01d472a810f0182057473083db02b61e7c411832a865f055c73480751caa1454736806b2e4908669128e608327086403a8e5503260b44730815d05ba39940ea93f4843301ac737819305ae397c04b913705a239840ae80751caa019416e8e6503aa1e54414832b10421ed43c9880501d2043c0178087043239641dd835503aa143c2ec874103f605441cc432b804a395c0ab8e690ae6161c7a38e6a843301d472a806b1cde055c73482190a2a178c736421983260b44730815d00ea395416e8e6503aa0b5c72f8097226e043c0178354832701ac737812902ae39a403a8e55004600a4043932f094e396407581c9020e36240ba81930a2a5d2a0c9c06b1cde009472b81571cd201d472a9137021e455c4098099088239ac7338587214d04a60118029010e03b490d406b805e01ac72e819305ba5dcc0358e5d03260b7403a8e5503ae055c734851d004a395c0948127226e043c0178d0f24e61e9c40c8219230a025c04c800f1cbe39ac217862304da19a41a986f4843300bc10c419380d639740178e6503260cac0ae8e6105a2086610c862304cd0cae732832b02ae39a408780751caa064c93987a7103245640358e5d03ae14740128e57024e019489b802f230a5d0c0078e5f085e0b5c311824b04da39c41ad93690e3e1d0c4a9432b82ae39a408780751caa064c93987a7103245640358e5d03ae1474032913706564614ba197788657009472b81291a1e057473082d12d32188c10c419380d639741ec8e6102ba0ca403a8e5503ae00bc13493f504c901ae03a8e5500d60cb41978e6480d7064c73081571cd201ac7388625065601d472a81d70a3a44dc0878219290a4612197c1931cc2055c734806b1ce2189419585a9010e0ca473183bf279a0eca195c1571cd201d472a810f059e0b4c72f8e65065a108c939406b8326398403a8e5503ae055c734851d226e043c04382d50656092c8c2806b06520cb472c93c91cc901ae0c98e6105aa0cac03a8e5503ae055c734851d226e043c8ab918502ea59ac194832d1b1201ac7324193803a064cb89425b8c4a5c8c095419382ba01d472a81d702ae39a428e913704e604ac3128e710326092e04b80990c86397a0c9c0751caa44dc0eb8e6302ae39a428e810f22ae46140ba93c306520cb472c8e6507820da2095c8172cb610ba012c12b004a39c40118029010e0b548f98025095239c2095c0251ce212a4730815d00ea39540e79137012a019412d879510aa04ac72e824b065a39941948193004a39c404397111cde0ed40ab8e6900ea395428e80251ce2073c0188d0f0e8216ec2b985751cd6119432f84750e7d096e03a8e5502563974125832d1cca0ca47308193004a39c40ab8e69010e1274b888e6e849739840c9812b1cba055c73480751caa008c01480870496399412d84952c4a03ac0858d8910ea396212dce6102ba01d472a81cf012a055c73491370c8d092e0c9815d004a39c40958e5d00ea39540e7809502ae39a40329137004600a4043824b0f1a1e4c446839710462014287851d0a2a397c7378e6d065e03ac3338e6b07ae11642b995450e82178c1cc83bb1cb1092e03a8e55004600a4043849501d6041c0858d891e1e39620c9c15d004a39c40958e5d00ea061caef8e55039e055c7349137021e021c07482e105b6399472f832d06e2092c1cb8193093a15cc73786b10bb213748c640258256397403a8e55039e02540ab8e69226e189424f8025069e39840ae864104b63624196878b1cc90d3e01281571cd204ac72e862500ea395416782d31cbe399410a975d065a46d4bb6402582ae39a40958e5d0c4a01d472a8087069e00940ae82191cc20cb4b868e64804b055c734849f0256397431280751caa073c04a8065226e1e4c3ca912b1032096c2db8e612e4619040128d89002a00142178151229916de03a8e550256397412d8e63065a39941a78087258d096e0ab8e69093e01d472a81cf226e0254032879510321e4c895812b1cba18940879153229e096cb918015041e39842148e5b00f642fc6c4434f82ae39a424f812b1cba189403a8e55039e025489b810f004600a40438329043246148a7851d2e4639bc90e8e608433055c73480751caa043c0118029010e03b407584a7094639bc7d88e6a825700bc2db812b02ba0864730412b830e16dc095802f0f220b5c16e82d11cbe3994730834f072d1e462db946e8257055c73480751caa) (q (ReplayFast.packedGroup 6 0xb431d92da868f01bc04383471cde129c075918b1b125d3447a434781c6462c6c48023010e0d4422180cb1cda39c41a382c107ae125c04c815d231636240318023010e45cc8b88399110a164c2174399858205748c58d8900c64d043b98023010e188c9f98e5b2cfe17b472c83992ea50d4624b809901c605748c58d89019639c416083510ec64784311803d27e6396a1a3c34703ae5d42168c32d2ea1038e730808701c6129416884771cb90b46168863b287d11de36880e3094a343c31580cb1ce2021c03892011cbe0b1c0c98f7308ce16ec10a830d05a65c647328477090e39ac733849b07aa115441288270f8a1f644298b09050a0e4c34c40e38b7639a407180cb0da239c426281930c82119c24f918b1b125c6423b84871cd6399c2208455240610a2320c3d707a65c7c735462b898a064c862432f88e61312184d18b1b12110c2f68e6c81c739a40748309234616ec1978e5d23163624b988e5901ea125407480e301ba018c01180870196487425192051ce239bc73581cd013245cc8b893ef110a143c90f432f8c560c0c39e96f70c6a0cba315c0e923490c260748d0f0eb61254074918b1b12018c0118087051a5c643668309053e0aa472f8e5b012e084473190bb077e39640e18e6501ea072c16287930fb209fcba245bb8b763974311862b25e239c43128e6926f21b447b990ad094a0c2c0c9930e8c635d4c72c462b8da216ec72e86230c564ae41868e7101d2189473490ab0cae4de47b981930d06124a315c5bb1cba0bec3118087019639c43128e69094a21fc01684368b77188c16893fb27fe1b4418682b50d0a195a2dbd11104cd164eb9c973288470b048b943db80464a7a1ecc1cd1cb10d4698a834783ae07641a8427b9cc609ec73082d1058a025c1cc975501ea0ca40378087068a39541a391332de24ea404e922510fe52aa1a3c10d05a2021c24a919d23ee04a4738427b858a09ec04b83992eaa03d4194806f00c6008c04382e3068e09d47318e5b068a5d5c10d8e55092a0f642c9807f07b6399c02e84228b2712540378023006e00fc73384239d5658a473584971cd10f661dd83d887b71104222808f1cd239b4737863b272d0f6601180870ee61de43fe87bb248a0ece6e397491cad0d1e1cc9755065239840ae8023010e5ca473283bb0766398c1a2834706763954b9e8fbf27f90ece7328e5f013a395c1b888f0873305d4b9c4397807a03b48a380811cb209d40848e6086d309cc15e815d0046021c3bb87c5010a164c9e1832902c90d5672a81d523dd0b3e24f8e6d0582057422182cf1cbe025c1aa8e5d2e463a9a1aace6d0886452c6dd8e65068a39549e1851503aa52ca167c2c102ba0b3c9ff8354869f4de496d8eb507d2195c365866a81bf110c22280de865f04342ff80e909460c34993829f0ce50cae01e82c102ba3a9c0408e5d0ee601bc8c9808705824e6c7538e5f2c463972167c4431d4e3ef210cc16702ca149c298958e8197032c0838d890432398425486c51cc60b3c1958e5d04e60af472c815d0046021c687832f0c4618cc31586311cd20d3c73687350cba0da43ae84411cce187c72d820f04ae45143b9967f02ea5d4c72a833d2b12059a1b4c023011e39bc03591cf1ca90d3e3198e690c46032c0838d890432398425486c51cc60b3c1958e5d04e60af472c815d03020d3c04296011a521dcc3bd87bb0192023c8a287e906d239bc12c83b707760ca476d8e64865f032c0838d890432398425486c51cc60b3c1958e5d04e6396419791691cda06044bd432f869e196c39a8e6c8657035431a826b0d6e0d144008e54819712a4043832f0432398415e832b1cc60b3c72c815d0d8a008c04380cb1cda1cd432d85e10c4618cc7378e69011e0734095850f0a3a487a065ce630432398419592151b120b3c72c815d095206041a780850ef21eec065436985e60e140fa40cb82ba12a404388f511e603ac1708e650396032a195c4a9010e0cac1aad7231cb90b3e25480870a42042c6c482cf04e60cbe72e832b85be18d4a1f42cf8bda39b4085815d09520cac1aa8e5f0ee6464c1978e5d05be0b3a1aac5211b1212a401180871a1e15341a7808501024f0c01b803f007a48d40b38e671cb60d2419e861f12124a521a7c4450886399c734863321550cbe0118087228a449c19492351caa0cb473282e10782499a195c5211b12042c2548087013e0b6cb55922100e2006472a8e690bda39b49e18515010a4834b108642859f021c03786352c464fcc72f939b1cb5092e1ee87f684331b142548d0f021a0b542628193021a391a0c9c59f0989056e33d82b682af445c72b40e1839a4fa2065c3bb03f501d608691ac80d739646c4817500ea01ac73086c901961f1c73240cb818a032c0378e5d01c20344687832d1c36396c18682a9216501d6094808700ea0b5490e4129804600ac00d802d014239ac24b8e690c66434a035c025010e01bc0358e5c80eb39646c48e61004a125404380eb00ea3974094815710024d2431a86b682af39941dd8d89004a05d406280cb1226396c31a9683210e5cd2094ce591b1201d472e80870e9e0094b9483b480eb0094043806b90ea3c3c19497111cc9009616f82e11cba3c3c7324023810e00a4011803100ea39540ab8e69004a395c0358495093e127424b8e711cde39ac2c384650bca) (ReplayFast.packedGroup 6 0x8c04380cb2299023e8c58d89007e037a006c00b1cca003c72a800701aa025c000800d1cbe023c72d821d01c2037c3b9914501c6244c72e40e3865a0952070c00701aa462c6c4827304ca397206fc00701da462c6c48023010e01f4065c10b0c61023e005800f1caa39948c58d8904ea023c72e832d11d9023e3c7800b9cca001cbb4808f012a395c0058329001e3954003918b1b12008c043810b1cb20eecba491a8811f0ca40078e5503aa001c076918b1b12018c41091730f6a4564038c00f1caa0754003918b1b12008c043810b021a3964730916b07760eca012c2732ed100560ba8cd0801f001c08683db2316362473080251cba09cc0078e690a5e14dc29f8e6d002a1dcc00380ed01a2033c8c58d890046343c0858e5903020214b3f807d01be396c01b8431220100561ed800f1cd214bc7368e61004a397415e918b1b1209cc00380ed00e2042c00a8e5901be1eec0c086232c0101c61ed800f1cd214bc8c58d891cc2009472e83690f72005642683db001e39a429d8e6f0a5e39b473080251cba0af48c58d890a1e001c0768063021639640c081cd01c207ec7358e63076e0eec73283412a921d042dc84a11ce21aa49bc400f9cc2009472e82bd2316362413983db0a1e01c43b9880f228a003c1678257002a10aa007c0710ee639840128e5d057a0f6c287918b1b12110c73682cf0a56003c73740718046021c0b2918b1b1239840128e5d04e60f6c287800701da034406780231a1e1c940388e6f0a6a14ac7368443072e020472d803f025208849d08e6680e30af48c58d8904e6001c24e8071039a3342038c00701da0b3c09540258046021cb978164801f1274407800701da462c6c48063085e003c08583d91041001e06580071cd21294038918b1b12038c10c8e5d04e60574043825f044a4ebc72f81570c4642b4733803f004a20943bb87c500fa05348934025800e39a425281570c4610dc1e896a3011e39ac12f80251a1e115423384c50d96062c73781cd216a39620c5c53b0bca530a0abc08f1cd639c40038e69094a021c038825f044a4ebc72f82191cba085401280e3057a462c6c482730046367c3e187cb22ee208c40382850d2a1ae4262846708ae15cc0c5815684bf023c7358099000e39a4252802500e2038c10c8e5d057a462c6c4827302ba021c168916d04be18fa168c0e30432397415e815d011e39ac04c918b1b12018c01280071cd21294139843d0c4642b4b5180df1cce39b401f852f229a22e472a425f804a038c10c8e5d057a462c6c4827302ba008c043914f06520b42112ce6503b2072c73785e51cb1023e0038e6926f2188c0478e65000e39a4868802501c6057410c8e5d057a143cb8e8e550a6e0f942528d0f113a04a6011808702ca0cf4731408f800e39a41f284a5004a01c48c58d8901c6086472e827302ba021c9d78e5f214a4de431183f51b3e51b47339145007e1dcc35284451cda14bcb648e5503ae39ba012c0071cd204a40128e7109360892012c087000e39a403881291ce2126c735915f092a038c10c8e5d057a05748c58d8904e6023c01283551cca4ebcbad90d08253097c73780e30432397415e815d23163624139808f004a0d5473280071cd201c409492a884bf038c10c8e5d057a05748c58d8904e6023c01283551cca001c7348071010e128424c8e711cd60b848af4025811e39540038e6900e2038c8c58d89010e5364738825f1cde1264735915f004a547a12fd4d91ce2001c734825b8a52096631993d4811f001c7348023010e059c29d808f1cdd001e0118087000e032412d40078046021c00383292ea2097c8c58d8901c6086472e8273057a0b3c0ae875d03ae0e620a6c3290046021c0a69750800f097c8c58d8901c6057410c8e5d057a09cc16780cb1ce21d742208e6704b21f2c403800705ae45bc73584a3258a0cba16bc023010e143c0a7921e800f086472e82cf231636240718273057a09648a287730f96206412f815d0eba110c7368023010e01f40039727085e396428781671caa075c2f28e6e84bf008c043825b84be4a8412d42cf8c4a09ea12dc25b093a0b3c737425b81c6086472e82bd02ba096c13d42cfa3163624ba680e30432397415e918b1b1209cc0ae8ea704f5097e12f827b819639c212fd18b1b12038c10c8e5d1caa0af4139815d1d4e127c12d84430c8908661a382d705be0864734863b25b64de41f4867284330d1c16b82df1ce2086416e8e6501d2038c0ae82e32316362413d825f1cb659bc19583bb0612396213dd18b1b1209d472d825f84364e9210cd18b1b12399c2208219068e0b5c72f80e305c6097c6dd8abb1cb5097e8c58d891cce110401f8219068e0b7c738849f05ae397c04b82dd1cca0ae4071827b1cb2097c13a8e5b1cc617b4167425f82ba462c6c4973b23c108661a382df1ce2127c16b8e5f012e0b7473282b901d2038c0ae918b1b12188c317825f06a239ac1fa8e67007e0f4c220821926610fd67bf832e86a3113c33942198c46127c0ae918b1b12018c01180871a1e09d472d8e63274a399c22083f5085239b48b8821922e6075472a434780de038c0ae918b1b12018c043915f1cd602641a88e69068e125c1eb82750196396c7318e7127e6452c48983450582188c7328e5503aa45cc8b88429110a0e66ba68e6e86a301bc04384a501d6)))) (q (q (ReplayFast.packedGroup 6 0x501c39448ed8d0e4ba246ac1510aa63b2a465c1a108292326098910e91731684b7448998ab6476244ac1e5033922362548022900b20149c04885a60e183243fc55b21fd21d62e0948690df3a4426248539ef638b23f2c09300c603bca3c404384de083c14a80f300861f92428c7210a8d174e97d858e8ba3174407585d31f0117462e892c8909b1aa499386730cf63aa21aec71f06b25b1c1ae484382460c8a413cce70abe282a16dc6710cd60b6c35b40c78d16031a40bc8170aaa332a40bc8170ab2157c660481793ca15444f348138b461412406c5010c89201e02d8dfc8c87190c7398e74900b42bc2f748018bee53923fed6cb25c51f9e2a381192a951f2e5998375169d1f261ad835d05ba16da3e3cfa71e9e05d470847c5a00e0dc480847c38c36195a323c59d24ed0f8e323875485ef13449b2850500b6105401883e307ba15042a381eb02ca0bdc7c247b386f626123d2c6772b5d1e8e1ba8b5c8f3301141ff880d014d1e460998b768f1f16940e1478b8486091c34091cc8a3714acadd40198d8a006417081ed0b4206fc04e953d0a361be437b86fb0e7216840e181bf0822046c9db94d28a370b840f6874f0a360ed23adccbd198a0fe466a451b80321d6c3a785a1037e146c2c2878f0e7e1c8c3c586f5067204341e746c186ea2bea1f7cc6706ea2f6a068c13d0a020fba00cc74f01a20e1c344801881a303442d084b50dee49dc3608fda8a370b840f692608033006428d83af129d1b063608d9a8f1f49f4942478b8d8649ba3b1c17502ee36723aec1c903ed1d6e3a781ed05c24aa447083b08dab05f493646b382f6589a352c52b2ce11a6631a964c8d2b1c6c2e586b30ea1191e1e583c927b21d4a2ddc49b2ec116d62da85bb1625191602d931d082d190e0518e731e820a547ab464181460a44750463f81aa523a318cbd7179e183e1fe8bd08b772c2c2da83f7161916d646a8b0a8b2726d42c98131026a26aa2c9c9fd025e2fd229fc0fd017914a634e8e4e818b158c4208843101e1ee421380c9018a07da276c49d0a22109c4ef8562899b497c3aa447790221dd421380c500fd115e1c48393194110f61b887d4885712642da4423888a586c8c4914687eb044c3cc43db89324ee21ecc1bf00a606f21d9c06304e60af48a64399823e4ca21cbc5c5094a150a1b4c6811bad0d9e08d819a86ab014c05c4351a5c610e21a3cc2518650cae33882b5095e5172184c5c32ae10b5e33c94ba85a31b8486242cf859e0b446f582711f490b4613a826f1bd10b3e7ce8de704e63e6a142c85b0fd650c4307427b8b4653aa12fc69d0ea5095e35092a284ab0ff430642258daa13b2111c687056d08661d092d0834300c4010813e8317062c098813314ad062e551812f17ed05760ae8a9d025e2fc20aec131026629420acc63b26f1055e05084ad27ad05361ba89c082571bac379835a8253560c33640e383c60682070c3030791037e7288e530e8638fa065c6810d0e1312063c5f32c79023ea468eba810f1344b5e40858aa250b2038c67b25d101ae370873e804b1bc4374835880470b849ee401582863b82007c0f9084500364d98f33071a0e4c4de400b80ae3aaa003c6b7095e19c2002c4790179000e33c9326800300040128e61058209ea000c0070006042c0004003804a39848c58d8904e6001472e40018002462c0058e6b1cb20034734800f1caa36240118e5d00061dcc3ce914521a24de428786232e9e21f2005c00f1caa462c24d84990015000e72c80231cba003c72a918b1b1205d401280071cc20054000800d1cd203b403e808f0006399c856885d0c46143cb4d90d910f9008e00a800701aa5cb40078e55231636240ba80251cc2005400380ed01aa021cb3f877b0fd2008c72f8c8d249e3992011c01500020034734863b210d00160128e610002462c6c480052e2d00560008329002a39740078e55000e462c6c4810b021a396443a8e60802b0ca40068e690192003c72a800701da462c6c480051cb6042c0868e591cc205d4b3f87730f3a056428791de801b003c72a80072316127c24e810b001739c40358e6e800b086c00380d504ce517c31a83671cd1000600580011cba0014b9480072316362488e8e5b04ea5da2002c0011cba002c0078e552316362400281751cc6396419f925c800b031c00580011cba00140078e55000e03b48c58d8900c64534001803d22a6396c19480de800b008c0438d0f012e026404a8e5f1cd6395c11190ed222e19ec2c0873e8003003c72a80072316362400a800d0016003c72a800701da462c6c480251cc201c41db80010ef21dec04287bb0fd2396417981c9070a371a000c00d000e03b48c58d8900fa031c0008004810b0f047314071801a002c0078e55000e01c40428004818f001c0078e55010b07246684005804a3984006800f1caa001c07680d723163624031882122e6453495987730f8a0014287808504ae1094bbb4071801e395400380ed2316362404b8095018e397c72b84cd0f9100960868006801b001c8c580251b11002e00397690016462c6c4800d04ea09cc0708e5b04363972006c00701da462c6c48063001e395473281d5001a45cc8ac88210f6a032c72e832d00e1032e005918b1b12032c01e8e5b01bf086c00380d504c9032e005800f1caa39940ea918b1b12018c00380ed001a) (q (ReplayFast.packedGroup 6 0xfb434e9245193e32744429219193149161b9910c9937326c886c3ed18c631746308c6907fa2eec62e869d0a5249748868c2093cf24441f183a52bd657fc4f34f47abe250e21f6c3ed0dca1bac37786f30cba334c32b96bb0d523d1c4268f23248a46d433d90ed25c658b42588ca0a4bf00bca93525ba98a496a92ecc5d0aa2486462f4cd38dd60fac2c192c887db0fb439e8cd30cae17fc7a3854924b9334e1f6873b0e7a194c38d85ff0d523d1c3a985492d890fb666985490cba540c23283ed0cae497637b87130dea1aa49ef96c321f149561ba8bd099a7334c922865696c30ddc1b98b60a49f1abca4352458bfe1aa43394c95992a316a91dd23718b9334e669923b0dee43e4330873ea477334c3298f238e363c8a64ac373192948de1b98c9699370dcc64d523198b648961ba8bcea443318c90fc37517ad334e16c8cd30e7219ec85c93f699a749dc39f86e30cd61aa43294cc78b32117cb46858e997f331c65f8cd28cc716542e086ef0dd2162c33191f4a437185c37a520fa40a1bd2906c7130b2e15bc9015205922248ea901c9110b82239444691f4a3ef16542f751f58b821d428f9c59924b147be3029642a21315c438e937f1d8e44227c7c5c10bdd2a0e2ca85c10a9a17bc5418f8f18be154462e51eb8d5250e28f3d5d3038547862028812a3b704640b351cdab2a059a8dac5ff0cf619cc75493dea35b0f4c1ff51a98b3a15c277dc5a91171094e12882529ddf3bec6d682711ddd469617193c4a33b374c1968e3ea337165493e4fb58b2e4daa788d52f1e213cc66e2826f1b853b060bf81791d8137ae6f58f3102f23ed27a6c2711e99465e6c98ea302f2190a8cac3610de6151a8c6c573031d462605d81baa30b1be434290b4a2fb02d4111516f8a02315a8b6c7150e6d45ae35492e694a709d470c4a3f947e294c59e516989a642328a7cfe70e6a3fc28a0c6a52c96435273fc5a50a1923ae73f88ea9d1702748a04e7f9d1606b40d28e7ea29716542ce84e2a28b19ec993410382060f3a8a1c37516a53a661478e9899771d441da4b8d86ea2f4a2c1c583095a0faa3ffcb8d05d632ea1cdc59d0a1907460e8839b06e21ffc3d68190a26f138489b513b8b4206f289bc4df006944d63a985d8911b1d5444685eea257251cb7d8620844b20cc1125111891e4cda52cc055048d147e1bc837514b10b0e28f8756842b08541618280a2033624aee8fbea1ff19ec30382890cd93f460bc8fd09da33b447164e93813e3a4a866c513161139a6368810d257212a43154a5f9cd2297c53e46118be608d43084e739ce64332875c3830702465a872c0510831436e26c8544a1a705445274a41831625b409a89ac91b3236453d8377148142eeb728000a15f07a40ee83cb227541b63a993d90ea93ef67de81ba9fb706ec0e1859b2b893efe01d80f502f601f27ded46b01c522c604b82bb22e516161fe943d04a915fe2c288b10afe141a7d8c6c72c293eb62a790eb2c22111a7d2c5f30dad3e7622f80029f370e9caf94f7bad7a1bbc9b14f75ab92494a19bc71d07ba0cdc21b4f57996631aa7a3c6a9264d3d0600d9694895f12bc2324db5888a10fc6da4f3384e616d2787c5c92e093b166d881791d893ba60bb8da09db7026c1574a95954e156c54a4ebba4825c2c553812f17f53a9e0a18e8999aa04fa73ac0310042051a739d5a329ad39c62f781dd1cc939be356932694cf299c3dc4e6d8a920fac2a34a9d82560b7454e4e6b80ba187c9234e6994be476a21ec0f708792a2604a8575093254ca533d1591611297e5338a890726297a4fcc0ef283105760ae89f9026a269a63cce6918f2266a734c12f02622eaa733c4d127013996748820b0bdd280650096d5026204bc5fc4a01940225bc09a89ae9cc703c40544e6186220aba533c38b0712299a72fc33d0a8d31e663c8a6f0266256a63cc135025e270a53ccc7914f204d45da4a8389b2173c541871d2622151272ed6730a150b2616482c5200d175686d8375070629e219bc5d5066d396e091976694e329c472ccbad06f2293a538c38306ea29c2586c1c7161921362ff884c911b042c44646b3838e1aca211c03f0845395e37d96f29cab1c64b324e47812e5aca70ec5952c911a7e33a869e9c37125ca5b48f58b3a23d21a8c6e306a10b462cf82d09bfb0a74a7e4ba5851a2e926e3c10d2575116e2ca845a9b3f03bcb3b4d9d8606594a6ccc51128d136260d2961e9a5319d4b09406f80de588a691c6812b71343e2cb935499cf19d4b564cd589a247d2668c1012db90a8e10e82a29997044491b4cc58642565a660c6752b2132f633e945699431c548be4c8d859645ba633c1732b6927ae392954e902f205c4f54603863e180a619c3dd07ce142a259c66b0ce212cc744491b8486091c10e891a96bb03f499b4b1380b24402586c0f11c392c2e09f814300b64df2584c1cf2d212bee14896928493016401a813f276e0924203963a865f128c1974abb81e64952551c1e5275d2a763758d2286a31ba437883508c0304f409d860094af0b7413548858be615444424a11a4621cba17bc56b05ee444a4fec68125d1279e10183ce937b0e4c95749b58df2195249ac70f126926ce3518e4e8f171a04181878b2b71221644290e892f73acc2a34953811a4464286494f8202576247ac56f0a0d23ce9c5935e91e3) (ReplayFast.packedGroup 6 0x19aa385d1c30e161694955910c8e1755e41f68bbb221a1c2c48a837517be2f445eb8bdb17261bfc1c98c39247626f43b88c21179e2f643448f9d17a930e62a6889a9843132c37f923b221e2f3c09680b52bb11c2e8868bbb07da318c62e8c21174e31ac3858383062e437c5358889110e30e46308c470a9a154462f85bd1171311e91d936f18b60fc405a8fa8987321242658761064a182c1f883fd050a30e462d48f3840e238447988b8987304b42bd4c2f8a9a31ac44dcefb113515ee2d3857a88af1aac35680ea87130e24617838908ae311a1c4cf57071232cc61c4e5d9eda38fc0ba8fc2906320c49934c9b8df6167493e45e38d3a19d42f1825e8af342340cd83671cb90fb69788c9b0af24bc41f689fd12294bc6442857907da27f464a47fb8ff6196264ccb93108f0dd461045e3908e32622bcc5e306f215e22f1c5e325cf2454535488d911a1d42964c59d09a64dc4b2885c126054b1e06a92f6a58b07740b552bf81ae039c1054f2fac1e4afc7d181791e5d4b06118823317ad4afeb078de6a0db0f0c8364f5b9eb63d1413a8dcaa173007c14549bf937e0dd44cf48fd91fa49ba2f1c3ed2172178a957d5c5222e479e2e68754a173169437d92588383479c0e045e397760fb495790b90b4a1bec39f82070bc604ec09e92c1257e173488b9373037d4b062e091f50cbe343a95fc2070eaa4dccae281be8bc72384af392bf0b9617042f152bf8ea259d435792a28bc717342f152bb8b9617341d19224a5730dac8ba52af80e20fb2955c6fb26e92bc6389888d290d2b465688af08bc7169437d873f25d6178c8d595d503794aa60459322a54746ac07581012645499e0f281df2cea1234a0e45e38b4a141c28585e3264606f424880572cda445a4afcc9f12bd0c1e1838e1d24ce5502950c8b90b9a422294fc0ff01793a4e0a88f70922324447494e8b92223a2a89bc911226d2236488888c96272444589506d922241b2259c9110965180648886009547244455148f3922223ca2e8c9110ba10f8e48883e28493244412440d1922203420abc91102ad0e664888398907b244441e50f3922243ca12bc91104ad457e488915e80172444005529d92224e8294ac9112c6901d64888074804724440114ed392223b4a934c91124d14a16488959aa50324449ab4f8192223e02939c9112bfd49be48895e8a2bb24448ae526b922258ba933c91126a53aae4888eaaa4c32444abd525d922254f2922c9112b0d4896488955291572444455521f922250aa900c9112401487648893ae9edf24447b742fd92220bf28ffc911267d46ae4889350a1f7244495450f192224aaa844c9112439387648890f081d724440754035922200d2694c9112111327e09a8131133d278e1fe89e2951717049ae487597b20e0c54945cf87fa2a2a22dc5cf10e90fb61f6891508b520c6868864887db0fb44188bbb16c324442cd88e516c21cfc36784c3097657a48904c9d8d3a48b43a886eb0dd21c7c2c693931a512e368ff91f496c3244447285c10dca1b841849346951f1a742e091f50cc648b4375871f1a524e4cb28483190622a3c1f6859918ca326c22d4b4f88be163a53fc3412c9521d6a43859b2c66197c93b483194fe2a3c389845b07da17044728875169e1d541d2883116c20de45464b618e6a2d82418cb4f0a9a487c91288e50b2a327c5c687130b821d541c3942f285a20c43f98c9d06360dd487d899e96c3244403a917494ff2a3c22d83ed0dee0dcc5b0837914fe166c9ba4a8f92220fb454785c111ca2eec25f84b71f021bac9ae4a8f951e495422d4b4f8b2a170470e4a8f87da2eec5a7845b06ea0de45ee89110b2a23942e091ab0a9a1544b7388b9151d46ae92d8bce9c3b480c43786eb1c392d3e90f845a926f1b6412a445b88b6317463183ed177624dc62d8599174e31941c08b4e98cb1a1c93b493787fa1c4c49b85c10b2a327c9018c5f0a9a43a441b885f29625aec6324a83870629aa22dc3ed23562a0c2cc8937174e0e045a786870e7e244437086e50b82116c25f8f80950746ac62e83ed18b62a0c634c5c1285d2a0e6348c6318421704382923b0a9a22e4541523ba98a4d6291bc55f24b548c611a94948af702d4aae81c1089e15ea8f7c5ff2bc546ae8d58c46a3c7169cb1f510d99363252568c37515a1327e488856d2dcd32761ba8b9299370ddc1ba8b32992b2d3c1c08ba6922b0dd49e0488594d615e61c18ba687db0fb45dd888506f20dd41bb83ed122a2ccc52480b521421b844888578910b244449b8ba707020e0c5a78a6b016a42843708579840e3f8c06980e70b9a3e021f6c88507da15e4389869d1fd2097ca4383a507462c3a2bcc57919292c3e4889348908f0b64b0e8cd32d0915e691d888507da52241fe87130d3a19d4351825f290e326416c8c9b108e15e4ae6484787fa52c430a8b0f046a2f622bcc4cb290e16a442c88470aee15e41ba844f03125874b348a489937318463284cb2962218441c84f1174e04cc4df4c99a57e47bc6944885910a48c2351c91128761fec0f686a30e3619d42ff8ce71efe5ae42a48cd308ca4ebc97395e32d8a0084182913f23c522161f688850d3a14a432c871b0bfe50ec67387fb2c8615241d1803329b52216886923707da1a7464d841107fa221438d85ff19ce1fec2a48cd32dfe5b12442cc9b07fa))) (q (ReplayFast.packedGroup 6 0xd1e6428347072630946264cd799ae33b41fb83fb19bd335e1fc83fb19ad50c62208fbaa85b10dca31937901d25662660c675198219aa187c0e501a60c3aa15ce3f088241d2a0cc6350cd9505e38e86af2a693b467688f6098c715a440283dd18c5501ead1843727ab4f542a253fd81a60ed29fdc5ef021a4adc25384c4a7cb1404afe4d8d872625c2475c8eb1b193b962ff89149dab11146c64e8784a225aa72bce871b1a110474280011cae069c76a49159fca245401a42dba8b60b6a72bcee308823b925bdc5ff1cad265e6d3826f1b51262e4c58b7b0aba265a9eac0e722713f6e01884169d2b3f6c1e647639cfa1d8c74a40258bee0092740c5a50b4e104234dc69b23dd23ae47582711d014f3e86893d51d691a66b3386992c293856169830c9a7f40640bc8f4e917b22f49e7496f9c2e10fc70a496d92da34fc4b74007800e19b29d5c66d0cde028490251a1a3424eac1e64a5394a6527c70482731fe1294e8078a531fb93c469f282731e214f9678281711ea9474630f964485f34f9470c407d85f2474403e53f5a07240dc2208e22a7df08cc70253e5a046110481353dd81ea07ea9ecc4a70bdd4ce62589338a5f3043497c53cfa79e416a9ebc07b0b69460e0749182a79f38d42209062a79b0feca8e91b6a197016c8658806a4af0fdc7d64df5a4ae37d261cc71f18714f2638f91f49f1f09d48a649378b2a3e3a306c85b1066183436cc6d909e10c9649b8324a787154491d53c18ab648ea2bdc12d0af54eee04f809b05694ee60458e1097b7156c5ed4c4f86ea31225e1cc4f17854ebe34295a0a55b4ab417e96cd01d54ea6045930b056d2e464b1855112c9275ea8089d717211ece1be87b2a59f26241c0899c97030bac5c04b6785da2d9a520c7270cb9257690a808b011a54a247bc95d11ed27fea41857d04662cc20c5ca41031627fa4afcc9f12be29228ffc63f23fd49ae0b593992c9e59828c4c16b2732593c06981dd23113c3e074926a9cb703bc96744c18bee1302446c71d11190cde19b870895f703bc57d4c8b8436322a385cf0f0e1513de1a68e5a81a313dc0684043857a010a195c32b0cd94536031914c85ef1c5c17b43b381ee0eca935c0dd24d54b3e02292cea743074cb204ccb8076332a320c2e30c8110ae0e6842a87eb05fc1fa516381f25d1a645c01f1915325e24e978098eb03e48b14b4786e6266a4ebc381168d274e4eb855f0ab6274a4ebc9d70ac2325a4ecc56113b115662ac85512ae915664e1855918e94e5e34092ec8833016c20c49ef87f60fe44f7538b8dea0f8427d95ee9407156c2b08a02a7130fec1fc8c6c93b315544ec4abb81262aea9a8c03108624d429bfc37707022ed29bed143166e0ddc5d551438702450a9b7c3931759495692a94e929b932ae6558bf28af70fc42bd536ba55631441ba8bc4a6d3046c0a24313854e0c4a9acc1692c9e135c46b5319aaae1bd2516d319145a0ddc5225357870651f2973c1351db128be1c192e7145d4d5608d8b0a9efb129c2548cba9d1f4eec5e34c5386ea0dec6294e8d86ea0dec6284e819d1e3a047468f7c942f0e0c1c08a169f3b3e7450b8381143146468c89388a6a700c49a8c4db2a954d260fe83cd21e707b40f48542967b2d645d8837716792e9606a80d301ae080c1da90f2969b2d345d2955116614c661c28379165d4b9e1c094a685634b9c1584b3fa6322cfa9a3c68725dd30ae1ba8c2a8e17172438553418202514a968d2d1097e49ba99fd2492bb118c6393863096b30dd41c08b58a66f2b141c08adaa6630464b9b52d7aed64b5c3a8528fac2a4a3c3578464a65f559c0a05329a4e657921adc12506b51a9e1d386a728b14bf620392fc976755649884b3f967e0ddc5d9531987020dd45ad528d8e5a222441987eb251a0c9a98ac37515e94c3e1e687c981ca034c18640258dd21bc437786f90f9204640b380e503d20092360c6c115bd4c0e086830ca5fb17dc2078e669e1f13442b48f0ea5ef130c25d92d298431be42fc957c82534ffc09445fdab763082012c5fd04ce00925e0cbc106e62eb2978d5cb17814b9ea2982b2898317ec73944b9898212e407551e78e3e0ea48f352ab86e60dec5d8525586f65372901c5950e7d09160198021048946ce00e80baa21f04ac2db502980660a2a7e9c1fd07952ade7e9837507022ada7e9cacd06ee2aca7e1c1c12a0e4fe406991169f3b0de41c28ab69eaf1bec37a4efb8df6134c37a4e678df634a49424cb3874e03aa300c5a50dde18042834c99898603aa64ac2b114b20aca631ccd518c5323e814850689cf157c2734c6b99aa15a4631c4151ccd318663089a30ab22fba630c5510abe2692413c8270aa215645014c5b83da03aa623d42f096a393a446c5c7111930e62ca9202985f0dd46474c218232234a5ddccc5205d26f61cf80ea922b136c41e489b8dfe226c1c391a52241232605984149147157c464413982de04e2442c6312af11c2e268859d0e1520162b48e668e1724242b488048c6318c49738379110a18c638585a10c621bec93e463197761c2c64c891511460e4c61c8fd30b5222e425e857124aa440c444883310560dd43188bcf235e2f54235844f2609228e10383ed18c6228c1c389411929228e62e8c2f040e16848818889105620cc25e8c5b07fa11c445184f2922b0fb48d9477188c6) (q (ReplayFast.packedGroup 6 0x3ac61fe861495bf49f456f4cef86d60f2263bc7270cb12ef613582dd07912cee51c838508412a9eb65944e94d708dc56349058ab6530210bc217297a29aa481c057056d240648289010716240a10bc21716992a561b98bbc95271aec23586892c1905760ae896694d7085c8064a4d99a619aa51ac0e9222925b631394631c0d245613083608fab169400e813d03811aae8d993be8d330dd42f4c381130d152e10385a1284d13aeab3912a88af15c445c4343922a00d437984310a950cae0c58a3905da3e7212ed48106ea1f52003c25d000d085ea4282170a9a19dc37c8d9b0bf21e94a7c86990e4e0d0c22b86ab14d62a4c90183010656286ca418817216a1c8c1e58e69073e48743248ef9072d115e34c8727042e0d0c33b86f91b3617e43d2865b0e464d5c39f8a4d2406520c734866b0c9211ec1a2942a868719dc37c8d9b068628d210bd4850d321aac39384eb0cee1e9437c8d9b15260c042fc92030656085c17194f914d60d0c39f95fd0cb6439c9d487232906067c2f4839f0786115c3248ef9002a25b22f4c3cb040217a42ef84571e323ac46779241154d2a4e15b8b5d079d29ae1d08e4f188e479c99486b089d71a6433b86f91b361aac1a187a524061c9c32d8723149a1e94393865b29060fc42fc86990df21cbc444883314d60cec9ce84c709d6427a535c7231cd21922526cd9b056e2d7402b83cd06724b721a1c5f90f4a1be46918b5d00ae52bc4a08cbd06720d0c1f04a3d87421c7c1f14a37acea0662355ca350cee1be43d28727240617e433b865b28ea45e435586ad28b60a2c3384a35ab861e9433b86f90bf2480cae08cc0944f19dc9744a218bf2520c8b54a1f98ee04cc4e3469991261a6250dc7270cb5224e33b95548d331a64a4288932b8640345108d23118a286c325900d143e288a50dc3831435287e1818a1e944352144498a4c94371a64a4288932b86403456a8a211499224e513948511261a6432595c304d240343938a350606348c4628383291a286a51aca27112628ba513c8930d322b2ca4295c3201a523c510cd23118a0c0c3258a1f84d21c9ca464893a90a224c3828699201a1be43d283f1143e4d5c3948889106646bc8cd8b3a943f33446914893a01a1a64a4287a521d6192c510855b07062a4c50f8a95112629aa510d00d290a1a64382872911120e0c419864b2b8609a433e86f90e4e480c51a83031a46022ca468a21143e0fdc5134a35870228d451e83f7146d527ea4a8b9494ef0dd453b54958706298298fd31f12b531b61ba8c6c947b29341c18381240628f25fbc99b17b70de44ab469997b61a6452ec38306ea29725edc69914f3290c1bc8b8e8d331e94a4283f10cee1be434c920314f242141c183750ab629aa53cc7050e5622244198383210a0dd48d78a72947b46bc51e46998e0a1cac447876b0e4e196c34c86770bf2521437c94952406520c53c8bdb18c257c49e94a798f4a5214382872b111220cc1f8949f294229e45fb54a18e0a1cac444882b0cee4692a4fcbe1235e2f92a4ad4850f4a0fc4395888926ae20cc33b86f9240629348d78b3b96760e14528548fa94e2cb2082c105056d46968d28727056e028ca898470a91b0daca3b548986ea28727fccff91c6a09d481d50eb8bf21a7ca7c84c328f249bc2e0922c945b43ac516410382064852a42c6f90cee4e0a9abc9550abe29369ab8a4c97b72f6c5fb4955a90a0e0c1c08954a90b26141c2895692db3a0c4b653e789ba1c74aab93e6944f289c8d78a2294f313cc8d78a7906ea302aa3ec44f28f9520e31985491d6951f63448eb49407280c664855f13d951e636290a71d6951be2ad91ae8d3719d434d4fb18b2a163277fd5c71f613bce77f8db104e23bca8bcd6151d6a0a2c074945a91e31c0c47851278c5a535a730c09f0136033c06d8e60996753e435843a9875232ca1d3c5e124ba0e9c3aa4215a24e45e410a546da11a4a5c2a2546b89525502a34c6b10ead518e3138e1704de38a2418c5ff10610a6617682988d631ac435780eaa8bf599c7aa54599c920f32189c05506254ab634092aca8af0e8caf9540d8e0a0c6ca065451ac9605ac0ee89409103133c4405443874a0662a1fc6a92da247aca8a8287287d335e1fb89f0997f335c65f419d81ce0672958c69d2562097a76bc6710cd61ac49e54e859d0a3b5c000543f8b9a0eaaa1cd2cb28711d6614590ed01ca03a435891350eb150f6ae2911703ce1d5aa1dc66d0cde18142325439a2521d5234bc19d03ca1a5a1ccc035073204642a2446188c250c6357866aa5634ac43a853ab82de373a776d0bb1dd91d2e3a596430cd5481612b866c95330fdc1fd8a98998f00b420b95e08ee34eac04f92050ee200d22f1c69d0bc61d42545c5c11516331ca5050958cf24252a15c54d0a86205a79ac59d2702323c9254def9bde06040bb8dcc9bdf37bc0bc8f34a4c70c2407550cba6f2498c335426d81d209b225ac4b50bb1309632181711b25168e2d1925895234de4a1680331849173e54685cf1521278e4f289e313d10b6e07382da9cdf15bc8654c499cde3124a155391884a44de2ab90629cdf41bc71d844320e13126222843f1c7930c62ff8e6f279619c2611cc2307260e346244c2398460e2c6184cdfa72244dc2c64c859bda50c47dc44db89b652d2626c0d501ae1ada612c6051981) (ReplayFast.packedGroup 6 0x582a6cec7190dee443c1ab4cef800242ec14a8f0896e32dc46774d778a4e4a4a677c973046a2612619c1a11865331e2b7910497770e7c7e94bb78dde1bcc5dd4b4387f62f8253dcc1124c2102c09e850c8a1349fc20a85088a3f147c5db838314f51e8e3d18b4306ee2eda3d1c3810f45314e868885d09252e963028e7296e308dca9649ffa9220464817469b99ce434434d47d58c1227fa1d3d1e70e3e0e9a059c0b30fa90ad604e809f0136507415a4a7d8dce366a52dc01b198d04ae1d8812a91db027c76d44b98c62296c53e87270c1202d42d386c50da21964a30917d11da12e472093b703812af66298e8e94b7095c5a648a38dd659222d1c4871b350f8e2d3925884af095c2d18a5a84af18c452d87270c12095c1f1868721de169ca0a874f03fa080c5b888a324dd1d3e2d38687282a43bc85180b5271a06fc08d874f174a0f323a7d5c505ae1d3c9ae43e384ae18c452d85a70e4e182455e81fd04063f841b58cef00d60f8c1d18ed314812af63938abd04ae2f5c3188a5b19de04342d3806b074a0e8c7be88fc99df296c39386090cfe19725d2c06b0eaa1d4c0f382d521112dc61b580e10cb9117666f8b1284af1c9c5c7863114b619e48779289174a117412b8b71076a07f48dd83cf0cf21b2423c866a88bb18c452d867921de4a245d285a704ae2dc48fc83b484af296c318867921de4a245d2872719de2f5c0fe825708ba38725ebc72721e92d4e5a98d7694f329e417d8bd699bf00cc9054b8f8c12197252dca5b14fb18245204a79840e238445c9121126e4aea355d2652ba113f68e584fd0379152e2a586ab222d296e31887270c12294418192b894a3090c0a648a38cf21ac422e46318c624032440ca7d14b518c65288a2d110218c43828a788c6318c45c786090e56222441988a307060dd47f483ec9147222442d88a307e2185411a846c8c6318c453e44b98b32117c8f986e50dc6162c99d82d703ce1a8425c48a38d0e166422f91f31f52505437086e3016219c414385d091032e3c795863114b6337c5458a7921021c1439588891cb213245fb88a302a22914440940d070e3c8a66fd41725a129462d18b8e910329145218a5114aa293c18d88808c632e3c33c92ef19be18246ce86309fd329cc63e8a6e9b3b437c4448d9d06ea420427394289b3b1bfc6ce838316c242045fb919f175d367637f8a4514e64c7c5374a7994ba29e266fd1f30dca3266371888b85ae4d74344888a971f18245c74c7d87f651ba5c7cc7d171e29b263ec4f3171f32641c18c9906f231b41168b8f0e56222442d861507fa31f25c7c705171d31f663e9080993331b41168cdf14ba1c1464c4cdf94861c14636822d19331cac444885b0c2a0fe43184c7d90fe090a526c6ef149931e634e921898e71c0c9e14c6f87fa13c2353c71f23ce1a747f486a6961f17fc94246a78d4e2c3c3a84c6d829a4032617c6230cb12dc633a80e505b248124fdc5a923d527c659b8bf692d326a41c1896889cf139c5b849e993e227ec1fb89e893c727bc4f148cb8a0e323c465850489b71bdc26d459b8b36337a230c60508c1168e37d85a2982313548f04c0f813a3262068c13b01a12a260e98a8897af23849504bb9a36a4c9a5b0c1a318f12d4e2208d7095ff0b5498149e786d6279a35fc6bf037d28469df82ab1b351afe0e1811b2b8905360a686be8d471c9c32a4551a8e61d420a6c217029a15443938b610d4619622a8c5510d7d1fee2e391ea8da72844825460f86f228622a8ca2d0e4e085c0a68923098612ec93787fa88db0e0ca444319862e0c64571414d96a60534236860f10fe2ee4666837518e62bfc63e823524b6154403686d2977305342368a7d87060dd453e4b53829a11b410b8c2e829b053435f4ab391c21684b249262829b183c559814c96a30dd4637432590b60c92536c375070629b253ac2352be90536236860f14ea2d4443f86ff029a31b42af813306ea4a3411a8af296a329d4307846d10fe421491b8b378706431a53ac46d042e28461ba838314e911b659b846d042e30545f6860f0cf64ba45fd83fd1362157c5084b3788da296e52d837917712b7e06a93fd079911b623686bf842e2902236c60f08da2acc35f4abd86d60f3a559cd9d06062af489082d9073e12ec95646bf8d7e21fe37d8b368d7f13cc840887f1ff913ce5258379175111b6307821721be2224447882b0ed62b7c5f384f30df62acc2d2867b24fa304435f86bb05c653cc34482b7181e4c9c051844f08d913ce559821717ce2fcc86f888f0ed62224419882b09e6304433d8ccd0dc62f5c1fb8a9289e7081c10b8be717e62b6c1818d23128252bc045841117ae139c1a0833f13520fdc03d82cf275613ca56fc21715be2f9a59bc67b27052b7e307821721be222441586ff15662af433d91a518212af610387272b652ace10b904a91370e041ba8b5e8c1f46443078217145a169437d927d1481183e86f8889157a085c307838115660e0486f888910b60dd411a861516a60ff45a8460f95be437c444860f11352b7e37f8b35166e48ec2af8984957b085c59e460f8466183a44dd0df111220cc7ce85a1266e2acc1c08ad515a6531404283fd0a9a183444d806d15bd2ace42d8abd15662afc192c3fd0649183e42d83810c1e185277cce0108823fda307c60f2a4a2f82307d4030c1d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbcc80b8f8d03e2046c7e08f390942406a122c10d20160b040838e1100c6040474e80390126042c7d380ed1a8614cc80a849f048a406422191470ee61dd43bd916310421e043f49011039a071c0e4901b1f1a3d3c29c8fd524520a540f8947705e514e609080cf259656ec392834d0a724a72122c533202a127c086900b0582041c708806302023a74049810b1f4e03b46f1878d0f02083c054c05d0072187c4038245051a02a47a884671dfa1404546420f8126384403188210fc21e343c08039201651dc7ea820f2299378e0858fa70a3707340e381c920363e3428d8f4e900f105440384671bc63bf2299c10d20160b040838e1102023a7401c809302163e9c07680d7019e350c1ee885d21ba143c2998e7b0a5e149480d8f4f0f8e12840e6914d0eda51dc08782211e1114ce42e80d707ba4374086900b0582041c70881011d3a00e4049810b1f4e350c80c818122f24bfc7a785330936405c2de90a68a67072428783dd01da033c8a6876d28ee043c2998f08a2f3041c708810b1f4e40640c0850f021a402c160806302023a7404980ed01a6406c25081cd24e254cc0d181a70ae651b47c6516b9f4e38443e3817b22723bf28aed1f52879412639a9048a26b00c4b398fb508c9441e38a87210ae125f65118ad5025e25f2874c54f220d32ce90e891122690d7e922835e8d6f32cc35b4c918b4e4db2161c0e70b960b0a60bcc1719211b6630988390db1305e1ba8c169e0f11cc853832f24f21044b39944d26f5327e07a927095bf4fec56f84c48d571aac1214a8d8c3e1042524c5410a86137491a42df8c6a0b7c9f949d389ce0dec4e9495f92be292464f8bd092bf257c546812f13c93b666588a528af7132c78388891066212476c857b21d144ae2c39642a22b1e141c08f5087b70f5423483db2a6e029a887c31d2ce9316e2538c5aa1eb0ca40a887352d463bb496192c52c9e392c7e6817b1e493bb639a8f7699df4dcc9b481c2984b30946778eeca1df007cb4b50c7812e4ad2216d2a5085a417c31290129f5345741e64f9b827a34a26cac7c923f9363e37c94ee996f1cdc38a86568a7b15b429e4c5f8b4a0bda5e9c4d10ad61c5ca7a949b080e501c3f34935872624d2581c67b2da2599c418498197a60dd462f491593022c0a0e0cd8f0dd6193c0e0863f257e16742b78737073648ac2f2925d081639c40ef8d2906ca1bcc3758914960732dc58182ed16d136462ab95468383169426b84d30381363e06c80cf0b3a4bac1054a838d2a479c7cd80ea94bf363c6ca826f1b210e26ad8838915060dd41c4d5b11ff9067e0cf95b121de40320cfd5b114590676050867d033e18640ce911b08ca03a406b80e71f510676328836b051a067c30f90c7033a56c432593790d720384261916728a643e487a838914be2b94a0993f5117a365c13985ed1bda069c6ef50f98d8e0a6cb0a50f5a09a40448278e2d206a00fc15e844104e65272877d1851281067e32895b1042e147a0ced5b1033a00c40cf419d833a11924bbc23f047a00d2421c97706ea25d210fc21f1085374672585131ba143ae37a8221024e4a52863d0c7245a1be42ee85c1208e446cb2150c78bf248b433e86f90c4211ec93e4feda31e44643104fc381fa514a7a6c0690132125c8b94f3f8dea18647204f0b8e4a4652107c0f9052a48a40f982f28087083c021826f2dc101360e181bf023601322bec7d50afa2f141188b689dd3485404480d3003a0592712c26f1c492dde297816896372ddc58d8bf29cef16949b8949b1cfe135c7e14e5d83d2476a719ce331c6e15d46ef4c2dab62090a43cc3f90d7621e430a4ba1985a0dd45d04e218be618a229ec5bd23ed14e629a853d044114ce29c8533044137be8e082ad2165370693c93a4916303cc4584007a7fe001c0944ce5aace4eda550c79d101e147424e8aa107e52de692f822088eb11d467249dd93ba2de44c44cb1996237046f7826f28c614546e24def9c0e14546e14dc18c4e09d41398f3e9b4b077c0f090d4995b05fca4c81791d7d0c46072831098cf56dc73b8cad18ce05f46e04cad9cee3ba46d24b7985e20bac4ca4b6596f20bc41768b6496f32de41758cac93bb0bb417589dc9b934b8c96b4cb19fda14547a18f4d1b912e066f78e5c8623034c1884b67a1aa43e42e686b095cb2b948eb4b239e1638840b88f5896032d9c5608b0105de2c8a5b3cb8116ce32c278ec30b24a604348634ec581d247a2743ce8712b10c16340808b242a0c1415b4dcd9e3a3b140bf81731b99431e07480caa177599c72482ae9fb700747ed50a3a89e1192842c1090621041604581052429412e16990f89fdb518c7f64b8185e22e02817ca572c9a43e2757c7190e6d365e7578d9708823ab2509cf171b5e110478a4a0b93da284c2128a0a9df33be47fa4bb78dd62eda5c3d015093a406a593c18b1d761a2c2c94ac5a6b646c4159498193020bac5c34981958a0bbc5934979ab765814a0e4973930225cc17789789fd31bbc8aa8d28953b1664632412b953a04aa1adc35b0de9322e33e96571916099a7e9d3952cbe10e41f3858a90af1c6442b4fa9a7964812795c4d30df6538ca784f0980ba00d216bc5f905ad12ce25584b29db7086c0944ed38bfe3aa4a0c49ff8e4627fa747c6ab02b539ce35491ee930708d44c14e5985e20bac5a04e1d8c5e) (ReplayFast.packedGroup 6 0x3d40318073043a0d3421481170eea0204a3b829d215d045e10e8fd5041a00cc1e99011012a07bc405875f235a100c08b84670c1611949f19209202e402c1e38cb4869b20448b8880b22e646b415f846727c6402a0e8c0732826404c5c390150232350c28785270a62074474e8053241d06be114807303de060480c81f101a205ec77e87c70232350c0b385272b1606bc74e809b00a620f49409519261219620d7cf8d170e405480d81cd01ea069c01c811902ce143c04a806300c245bc1749013254a0f6c8b881af202d08a603981ef030240640f88b87203607340bd8efd0f8e046407a81e3288a3a74ba495bb0a1e405408c80390452405c8b782e92026588423493328453024cadd850f03c60464031806122de0ba480992a522e206be8b982b922bd034603981ef030240640f8901b039a05ec77e87c7023203d403180611a861bb437880d11d3a024c01c822906520d3418f916f20260ba428d9015170e14940d78f8d01c64c440f195bb22be55fa0d7c0392036073407a81a707b606bc80b452581ca0ae48e691730a1e45c495241af830e404401c901b00c606bc2928191a00e0b240c8452581260a2c333828d203a029416687c08a3714bcadd8f8d034e0f6c08342e9823245bc809803900e6504c29790d1214a56ec80b81a11f1a068c1ed422981a23a7403981ef030240640f8901b039a05ec77e87c7023203d48dc8ec72c9e2ddc7c6850f202a2e1c0d382e9035f06bc0e8cf8d202200e4049901b00c60f6c952851b202d034637886ed00e607bc0c0901903e2406c0e6817b1dfa1f1c08c80f500c601846a1805301a207a40f18f8d03a2593c5bb82290172438c99793630a024c24a09888484532e1c80a850f012a404407280530136068c2928229006a0f44295842722e245cc15f900b053a0a2a295cd4328264924244910e8a4b405404a900705923f1cba18793002600448b887d904fe109c1469249282507460f18f8d012a07a480880e500a6026c80d81cd02320ca418f924502c604fc0a283d10346166c280835f200e0b241b8819118fe15d480b83e5202a2e1ca09876683230dc404a85ab06e202540c881d10f6258e21afd01105160a3414e82a1201651dc63a40d180a6026c37886ed03e21f1c08c8d4322d647341a6831f06be143c2979011288a04fc0a283d1202a2e1c7c6850101a20254a0984270a3745c4ba19173200e0b34333901c845706b411544558d663e32216d1191c210bce9888f4e8547350c39f422b84563bf212dc1a70ae60d9c7c641f19f4e07c4708424b9f1a15cc0718f4e835f45bc8094107a1a2405a067c1ad227a580a054d119202501860768d43021a0404085810720163a747d38e11012600e40318061203a033c0d7811500fe27e47ea82f3077a56a4362824b202a504c054861f05461e0432e90071e0e0aec80b84970f19092e030901d021a402c0838e1102023a7406781af13f21b1401c80ed00fe0ef4ad4810b1f4e0bcc08a8fd51a86096c12582590c661fdc80d90130a1e14bc29693790cb60f441f48f4f202e15ac234849919ca115477e882522b256f212dc3bd04b640621dec4450886404c125901485e707340e4851b20363d3c80c844508860bcc80941af80c24074080810b1f4e06bc0e681cb038e072480d90111f1a3d3c00c931085e74bfc80a422b8346069c7c6811b115106be0808e9d020e384411590190ef21eec0858fa7035e3eca14bcf391f1909161488667200d08ae0858fa70a3603b4086900b02023a74067822b1dfa1de43dd80d3048a07d40d181a702923e32122c10d2016042c1de8fa684571dd43c082971ea1033e030901d020e384403181011d3a00e4049810b1f4e043480580d3019e350c0c087c702f645ac80c8efd23b60464287852f0a56149c2989015170e406c0e682f3048a1dcc3bb880f22c622c495284272022401c80983d11aee08ac02d803485e7041c708810b1f4e060480c87c701a605ec77e91db0a5e0464174d16f282509160318107021a03b4067808128ee1b1458983ef07a20ba43b341f18f8e05ec29593311df90186030901903e2083e2f0901a83e3018480c8245021a402c1608689020e384403181011d3a00e4049810b1f4e03b406984a1039a3f043c6882122e21ddc3c087b503e2504c179914d041e3bf40d68f5105d607d2107c10b1f4e07340808e9d0126041c70884a101da043480582c100c24064122901300c63f043bb80d30d1245c40f8941305e6083c0678d4300b210b47a785390a1e1494296876d0442043c01a83e50a6514e685290d10a67405c992828d223510b606b80d325350bce083810b01ae034c94d87c683e338447d38d9f0f8e05ec77e91db0a1e14bc216901480c30914809810d20160b040838e1100c6040474e80390126042c7d380ed088a451c3b98061203612840e6882080c303b4086810702023a740858fa7048a404c7088039088a451c03087750f02402c06a81f11f1a069c57d80a5200e0a349e541f18eea1e043b982452026043480582c1020e384403181011d3a00e4049810b1f4e03b40f89163104240440e48f4f02420bcc234901709df161c07142f3814e068c9f041f181a60354067849f0936405480b925d289501863bd87e90eea1e043bb900b0582384403194771faa01842779229052a3bf423481a3034e)) (q (ReplayFast.packedGroup 6 0x404c21f810701a2230c7088d9f0ee6203c6cc901b0bca07acb0c8fa70456109a0a3c1070282406408e9013087e034428a92a5102a43644228b090ace3e34636811b128d04760a38595023a40540d88244823b051c2818107023a5bea0d8c0610852041c030814722223a740a0901901a20d7c28885dd2035051e0a09019020e03440d8901519a23a740a390172232384422e835e828f06c480a814120324464708844302824464708810719a23a740d8901500b640640688d9f0ee61de43ce87bb108a08a427281470232046c7a78f8d0a2a2c22114c1412032041c06896790ac63d3c28785110232581480d8f391f1a2c347d341b1823a0504083885d257a5bec27d81b1097a5af432e41b1894a016c0308516823b0f7408f811d1a86069e252889c8283041c6a181410362069c809805b0a020f74b7d92472bde04742cf868318a64b6c2fb8fe4834f08a403092071c2206c474e803901de024c031814101a2350c2f685e70bc212947d3901b039a0a8480b849907aa11a40d38f8d013a0ba49ee830f104a20a43bb878905ca1e52187c3b7202e041c6a184530ae60d9c0f290110776402c95b830e85d303bc01c81a71f1a027423481cd00c603440308d430f721edc3da87770f024fa4172c9f91cc60ae417280eb03f2402a0d3c1a707b50a860a0810721a215a40a1422980c205046a184a501964bca0d8c061020e350ca7692f506a905060d89013020e334474e850100b6178480d85ed1f4e179c06893e5219e05042398f8d2d5e405c0d3857512cd06c62f68fa70bc2406c0e68061240e384407a8b87202a01a40688441007e01fc3b987790eee203c55087bb254a3d3c9ee850f0232593c0b38e5d1182479c8089173071e27b2083c1b12026041c74e81b71f4e06d47c681c70b42068c06880611a860234708803f01ea07dc3dc877700fe1114a09927d20321294262848d25e506c60838e9d036e3e9c0da8f8d038e014c0d18061091214cc216901501a2350c07a81f70f721eec3bb81b11faa5a8408a84432016406475c92f2836349242448d432ae60a846f7900b200e2e1c723410785d23e340d88fa704523844083901300b6350c1a690190a024bcc243861b08210d3604e80ef03460344030834d0a6640542218d9f0eea1de43c087bb03ee586c0e5901b2022129c55190f1200e2bec80545338b42129428bd24b1fae13121a6c03901de350c2338487014e42cc3c2901b0f76586a174c1b1014616849b041b1845238440839013034606c47c682e91e9e5814287948b01de018c06885e50bda429c80d9019202e0d7c5448575202a0ae446784a523550ba606881cf0bca17b480d9019219a1e7c3d6968f0ae615d4122d0a7202d08a6083901300c2145a0c6d01d0582402a083c10701de03c41148e10820f01840839019031a3d3c903804507e2068c06880611c2217b47d381c90eba3f243dc87b70eee1e046cf80a72826119c25284c51ee60d34805418d820e40640d180d100c204648e7901b10d238442f68fa7039a07dc3dc877705d2367a083c1a300c2041c7a7818d048a109e7c6854d008a0344222852d1cb6367c23390170ef2128c3dd8b0d1f4e179491f96050e4a5adca4585490a8106360838f4f0232068c03081e303623e9c0c69015087e109c234901710d2384421194cf2035109e02280d100c214b4122c8691c2106360d88fa7020e3d3c02281a301a2063423380a70f0a1eec0fb81cd0396406c808853b1cb906360d88fa7008a068c0688533014e1dfc3c288090f7607dc06481cd2036512cbb09016820f153402281a301a2091428785150a26405480d810703623e9c3ae87b70f02029c23384692896405a083cf8d11e601140d180d1020e029c3bf87ab14520632083c469020d09162a688f3008a068c21388150f0a0914053901508ce14ce23490170a9212940308d430a63466c26244278346034486c87bb16121d747c681b11f4d09161e9843f008a03446cc84272c42406c064849f202e179480e8fa71f920a346e38245201514b66cf80ef25991176287845c8a570464b7e4155857203aa009c80f0f3a109c00981548a4b185cab3451b8a1e144c21a84b12035145e02d90bc88bb144428a901b26623d3a214d2071c21100eb9b901a878f277c2b2435f888607a21aec4430a2a07a6b768d9e81a303447d3835d022e384469f901902fe3bf4b02923f0e4a077408c8ea71a8642d41af81a32602522c2f2901b1f1a07a474e803901de4c7462b901307b6405c23a95be86bf17ac2f2880509a2121c787854110de3f5c79a435d81a20d662f68fa6869b0a3414a8c2d1fa908a68bf8fa683e3050c09f811f0a0907a60688fa7011638442f690191a7e05fc77e805323890746a07845c81a303440d7c1171c2106460458e9c822f018490a40d183de01cc0bd81810f8e3bf480c811901a2045c2978b7702ce27fc073843a822f034403981ef030240640f8901b02f63bf43e3811901ea40541148f8d035e045c0a184e50a0222fc8099413007e0f4c09f81a100a63a740d383db0f32405c23395be822f07a40d180d92036073408c80f500e645bc809941303a205a41ae83292aee0d64ab886fd0e3215c47c68b87203607bc27f81bf09ca068c0f4901101ca40540e680f500c601cc4c0851703220d7c1e9803f03d240440738095039a) (q (ReplayFast.packedGroup 6 0x12b40628f8d022602540288e9d2032018414681390042012c02a84651c223f542b98063088a1acc7d3815705720a1c803821105021f5c00b83d30852405209cc0ef2026014474e80610172068c0f58fa7037204e20f5c1071dfa40640628f8d02260344936879b052e07ac12241399a864dd2077c0511d3a01846a193f908f64dd2062c0511d3a350c23c81390b0203140d193751a21031609c858900a23a74077901b08f24064062957103b623146688fa71c22108c80940c582721604083937100c2014474e847920323bf48af80c51a223344a29901318da13a4ab28aa4818b04e40288e9d01de406c23c90190142113c0d981971f4e0734062827d1c2203d4115427d8572012c07d8035051a0a1c10690ff200e0a049c38290818b041c77e80d107a20f7c1f29013202a13a421f8511018904e60288e9d01de406c23c84a32032041c77e80d128ba15242329013202a0f44274843f09d903be23c858703ce44ac018911680a340640838efd008203bc7d380f1035a014480d827d1f1a161c853901309d213bc09c8f4e84fb03bc7d380512036041c77e81ad2032044c0e3824503d60a5c3cd86d504fa404c3db90a70f5a463214bc7b9052d03be227811701de07de2f2901a80a3113c07781071dfa010480c80d100c2350c07881cd035a4a640fb846700a21ee480991711b32115480a40ef9c2203bc1154455895614c42a444299a8611e4213c54923365baa115c22b202d100e0838efd03ba078c22a8fa684573844030822b014e0cba115d019020e3bf401d80d120261114274807f0ee61de440788451b3208ac2b143db820e3bf401d80d10946129480b9015088614441c7d6ed00fd029e70880a71faa034403086b90da212f4362900b28ee407407b82c1022a1dec3f4876905ea3a7414693f8814f350c30f80a70d960d5439f40a78c3e017408380a708223d0493c8d2911ea1972053c061065e187c0838efd08ce12142448e9d014e068c0d681ab1f4e3e342f281db25f5029e07781071dfa00ec05387850f760ba465b865c86ab12142ce8410869b0f7c4398548861f041c77e80d10a1e14bc5578f4e85d317b41748fa685e70bcc239802306b10bce9bc90d1020e0184239832f0c96242420842e58bda40620a3c1071dfa04440d6804101a2580c3cf90d9225e445409b4023a02a128c0308d43028e0b9470885e1098a406c0118e9d009602ec18e88c485cb051c80a81071dfa034403980f505ca1dcc3bc87bb05d2068c0d68e9d2c2e33442c3941320362a8417942e981a217840fb81cd20350b9607a81071dfa00ec03984a301a201847df807f282613141ef8fcb0da251da0a3d01503de041c77e80d11f1a044c0d281c7028e384401d80f505ca1ee43db87770f5a01fc0c7825b28250b960f79015028e384407a81071dfa3e340e381a501a207da0a3cf8d020e01842f0901b0bce051c74e804b037a02e213ec1071dfa069408980d1203209f49368e1105430144809429780c2457c25181071dfa1ebc91e82972016480416987c4852f041c77e8113038e1ebc0c7857300c2457c148901d01a208a480882d9052e40541f293ad0bfe4b6a14bc1c7012a01a424f800e8523034416a82e1201608a4808405187be0144453427d820e3bf412280f52c360fd480d901325fe429c80a857308861aca122c1c7020e3bf40898f4f048a384407a8ccb07ea1ebc809818f04b715cc8534245820e3d3c77e811301a24464809926d0f2e1e74b538b090457405428790d0845303e49094023894602840838efd00c201041148fa70bda076c74582b9045603040ec81d720223d3c16c80231ede0484803900b05220914ba480a4848b401c80c81070f061dfc8b891931b32404c1ef90a708e64dc4b0a939b2e023f52115d0190126128c050810700c208ac07780f31c22402c03a92011ede40748088743192e404c1ef90a708e64dc4b0a90e48457144424e806922e654cc8b885731b32429c80942298126127403481071dfa034403081cd01e206b493881f705721ee48af915903c63d3c28e95bc828f041c77e80410126127403480d10226074c0d58141203217b47d380f1161a3f2493887b7051a0ae43d6818f247a15cc13e95bf2052401a0a0c1071dfa044c24e80d10a224e842b990a7202604766cc950d24d9041e0a39015094a050408e8107028e405421a8805028505060a39015023a050408383e7270239d20d8c03f228d051e08e90130282406408380d1087e051c272859d0a0a047c0d88f4f0a2a59e4420880f0f3a2a84b108b0920360a5c80b41b1828e167408e81410a0a047c40284e520260f4c80c843f01a213b42014147820e06c474e81470a563d3a0a3c14120320474809843f0a2a26040a0814b028e018408381b11d3a53b4343841d1a8642cc2a141b18282406408e9013087e107408380d103623d3c28a89810a8616f42e485e506ce3e9c1148f8c8363051c08e80a30b3e06c433c8492828f050480c811d202610fc08380d100c20d5474e8147202e11a41158f4f1186384472d8d9f06be1dcc28785111012581480d8e1b1f4e07ac12d422b828e405c030810706aa3a7408e90130282406421f80d10a2a07a4214414780c2041c1aa8e9d083a050480c80d103623d3c28a8147170e17947d382292d9e3e32114ca67161906c60a09019023a) (ReplayFast.packedGroup 6 0x41c77e80112026012400b901701a203247a780c51c22038c016901528260e3a016c2b900c2129429790a5087600b496990110c660b3480e40e39c22404c0838efd01a24064274844507362792062c0c91e9e0314067c061057e0aec1609011200e407404f92428193041c77e9603019238440a38190819343643bc91590f72030c15c81071dfa00240e680d11f7e033c0fd40bd8da21b140c64011801207340838efd01a200440718f4f017a580c8ac90d90f721de407782b9018607d41db91191c2203247df40ef8012038c7a780bd020e3bf40888017202e12640e6809901a2455c3b680f520164c2c70840bd8a1e147405e40e38022446470880ef1f1a02740f1811d203203c42b980e2823b03d40318017202e002424c81cd0132034403083db02aa327a078d2d5202a44640778f8d03de03c400b901707ae446470880f500c6002424c81cd01321e34411845881e304840f1809d020e018415c80eb0952407416082cd058e402c80890070da24f846fe8fbc81df384407a81071dfa018c0088017202e002424c81cd013203442ba91011b121ec43d580cd0f6a0ae40fa80cf876e032617391a3201502f642e90148023041c77e81a3035a334474e4009802e405c0838efd2036083c80c8009092e126c80a901d002202f4708803b228e1dcc3ce80c920264bfc1ee8f4f0a36580a064d01b041e005c80b8009092e405424d901d002240640838efd017a384401d91470ef21eec3ba880b0ee6464c064849500c213a41ea83ff08ce11a42288e9d0d66026c7c681e7122203ac03a90070522402c0d1939b28a63f5205ed01b041e005c80b8009092e405424d901d2232404c054853b04b102a60838efd203213a400b901701a23d3c08880ee8023406403083bd1c2252fc3fb400980124074107901900220ef470880a900124074107901900220ef4708901b087e405404582591d3a143c29d81471e9d0046004901d002240440e5820f2032406c00b90170132041c77e8061017a384401d80f5228e033c3ba8779057e0b243c087bb2016244407881e71d3a3e3414e81a507ea492480940bd801240740089011203601846a180bd0282047415f82c9201607e44884141841e406c034901500ca3d3c29d9019020e3bf497f90a520265194274894c823b002480e80112022072c00b9017013201843c688210f021ed407891491d3903c60e581071dfa03440d68f51045207d4146900b076e371a004c0112022072c1079019002e405c04c81071dfa0b340049013023a3a7402080f1028210b4067c063019d05060838efd023a3a740d680f10012404c0089011059a072c10790192036005c80b809902823844031844322e6405466592ff1e9d050600480a8823b0024809820f203204749dc805700c2110c80a8cd1091214ca08ec01120220b340e5820f2032005c80b8099020e3bf40458e1100c600ec07a80cfa246451a004c01120220b340e5820f2032005c80b8099020e3bf406884e900a23844067800901df06442348f82819f005c80b8099041e4064008901103960b340288e11020e3bf40458e9d01e211a4b6f878c817b03c40c8405180c6111407a91230361004610790192036005c80b81071dfa01840f684a7243a401c0089013009213a41ea80511c22018c22280f503621dcc3ba87771012202c1ff84691d3a026c87d901d218e3d240e381c9049501460838efd041e4064008901309d2406c00b901701a20184028901d11a243ec74e809d08d23e0c0898f8c80a3041c77e80112026012480d81ed00c2129c90e900703de005c80b82c700a243c404e809b1f1a06ec7418e9d114a11a4a664051802e405c8039013020e3bf40308d432016463c7ea821127361e1c3ed8e9d105216ec23380fb09890046216901b03da0184253921d200e083c80c8017202e02640838efd01a203d40088443077a405480e885d25fe0b1c287956f1e9d004607a81071dfa00ec80d81ed00c2129c90e9007041e40648a387750f02004474e81ad014a2bec146900b05a63d4a008c775225e1dcc8c981071dfa00ec0f68061094e487480380d10136492466890fb18b60a340d1901d0572435c141801122c9008e07880f527723a7200bc0170046033cb64901a804702f474e80ef1f4e041c77e81ad00a2404c024801701a2008c233918b1c22504c29640cf81de3e9c0e680bd1d3a041c77e80f1002e0344868850f0a5e033c7a740bd817a047209cc095038e069464f40fb918a0c7407d411d81de3e9c00b8d43084e008a077c5ed002d031690b900a81830fcc28e87a710324a92028c2f3002f041c0288e9d0182012c0778017202611fc1a64017823a068c07783e5095603147c680172036074c0838efd0226014474e901901a249b43cb87ab031e15cc794411d80a23a74060804b00c20472077c0511d3a0304025806101de047623c80b881df005c80d9019202a03040838efd018a3e3408980d10346047415040c1802e406c0628f8d00a23a7480c844f1c2208ac07b900b08f210a41899015088603040d18140818314440838efd01a23344636901309d20f1c6cc4017802e014474e80bd890612041514017895a041c77e80c51f1a044c0288e9d2032034403080ef2026005c05e80bb01f6068c0108e1124da0fd42328797018215cc9414017820e3bf407790130092)))) (q (q (ReplayFast.packedGroup 6 0x267c2a6855509ce021c4d241b19922543c4c241afa58a592c1e6419f8056006cb77419da85e40320c8c27311664aca0c7c33d02d106364af8593084a27da0c4d1a70eb905560aa8157a2364b6a0aad2db215a0fa431041478bf618820a2d03d1ff609d471c400b8df242540a28147001656720a3c5f90cfa051c310400b82aa002c2fc867d047e240c310415581120e24328815502ae46a47eb415da23646fc6d1415782ae17ac7eb41579fae16540ab86c51d6a57042fc86510c96055434f843b06de22f20abc65100160f3c1e681570d8a17e434f9615098648720abc39f06d5002e00583030d8e055cb0a801f2b8d055e0ae83030bea17e433e86f902ae4e0c65e400b82ba17e433e800b02ae18841ef92ed0825055e363961521f246fa005c01f02ba17e433e95c90df20624363800b23360b0c0ab41898bf219f431090f91dfd002e3258651003a007c0ae85f90cfa57240aa86f90016103c6458eff2336055c0738ac52a0a06720aec6c71d69055e2fc867d08ca516c2fa90f90c4105562fc864b02aa1b14b0a8eb526f21a7c26196b713d648740cf41558bf219f40a386210c963b6c37c84bb09861b14b0a8eb5069e05140ce921d25e643ca0a3d479028b1be48cd41418df2200209bcb4b15962ad411b8ae882432b845948b8904623052024cb71009104761a985b68147028c4f9411784120804a2b869501d5044e9ac8e7c820f04c40978b94820b2e5c5d185ad173103ee0df83d9017b040405e40f19976152c077c6eb15650136045804c81c7290433b86f91b361752068c36b0189033e2ce86fb26fe4dd45a040c98b5a133ca7b947d0aed014e029811b036a04fa062c251000503064d1864d13520304061c7fb134903064cf87130a1e4f345b886a92d822c0a054c98506ee266a053c6cd24ed020e8c7810480ff19eca1840619d8e59c4a8b858c80a32b5c1198b388093264c4d4823112fd00ee2cf85a118d900b62e091f505c21d52011c1451d29005e6ec8f8704e63e2a009cef11e1a09d46d74011a50a5152004c3cf1c2a0f2a001c1171c22000c7d380112026004c0018fa70bda00240089013020e3bf4068901926ce13a44f2400980063e9c00b800903ed005e0089013022e38440018fa70027111417240098012004c21a8021022e38440018fa701a2350c00b8d9f1d3a3adc8b040179302005c80b84990046004480983d5020e3bf408b8e11007603443b987751012202c20084530c1216b41f689ec804700240098435004200448098017202e01846a1846708d2030c74e4013894a0022008c117001201842528011014e1312008cd4300063e9c24390b48013462c0018fa71c22002480a844305c900260838efd007600240d18011002e405c80a83d700d2000c7d3809901a2350c0f4962108ee3a7440c912f03661df47c680832b0a044c07b875f026e402c11792271faa015475c40098012000c7d385ed0bca17ac80d801300063e9c0ee8017202e041c77e80d102d63b1c9b293051f1a15d40ae401380063e9c2f680091a86008c0018fa70bca018400481dd041650bc08385ed1d5e17ac77e92e126ca507c39288af1d7628041c3839d25ee0ebc8498b268023004c008850f00063e9c00481dd1a8605ac011cbb7020e235c80c80031f4e077400b8efd01a20184105816b2b7644147c696d714022e4466181890ab100460018fa70bda406428780031f4e00240ee81071a8605ac5db8eaf2936205a004c1071dfa00247a78111002e405c80a83d7092e0344008901b07e624a43cf4011800617947d34009820e3bf47a78111002e405c80a849700063e9c0688009202611a474e8011282603040fb401180061e847d340099e9e40540088e9d00063e9c0048017202e0344009835d2031004e001835880233d3c00b9017202a125c0018fa7020e3bf40688d4319a206cc7c681cf0022402c88c8e11007603dc17284430a2a01fc00987728023334402b8eb9244d00268648e10800700448098009039a005c80b81071dfa034400180a91d39000e0088003202a008c0459412800700b40018017202e002424c81cd013201846a180c50a5e0c3c7a790d900ca014406640238006041c77e80112026012400481cd002e405c06880231e9a1ddc03f81ae818b429401084a5017a4944061c4a5017a366c05c40bd891a032c9b940a988d223e2028c0f5277100b680c80112026005c80b81071dfa00240168f8d013212640e6800300a2384405480bd0ae64a5c0f792a8817b40640618841020e3bf400b901700120044809802d1f1a026424c81cd0006014470884e907aa03440308d43015203142158563109e10fc41180bc818b078c2d480171a86143c2889399202a1294852843b07ce4e7c5d995ce8187005c80b80990022404c0048499039a000c0288e1107aa01846a1880f1012366405ec453202a119c23484a5098a03ec74e402d822606942ba86d523923622001c1af00e600b42878011002e01840619413094a10ec05e863300061312061c01100e6038c016850f0186041c77e901300920024068807f0ef21eec0629015214a0f9c174977b0346257a062c0d1020e3bf402480c300fe1dcc15c8017202e126403093211542188c7a780cf2016031406484a90d92558c35b83ec8193407434680bd07dd031600b901703c658c4201402d8186) (q (ReplayFast.packedGroup 6 0x273c04289d101820e044c390df111202d44e0832510fe270a05ad703139e02144e880c10702261c86f8889016a03044218235050a04b4aec4085939e02141cb89c9018222ec1c09703166e261c12b8e4f0742311c2eb926910861ad411a909d13950e5e1cb80c0810b030404289c9072f0e0459b94bd130d02164e780c1010a03041c0898700e227c2042c9c50e06270c2ac872d111220cc973808512b627041c089870af6008c4e3438f86ea27220f8c1f10a190d761ae83898dee425a1aec375130d0d661c1896286a7030411a8842869b25f4098813314310d0ea2083f907f6278c54b812f17c10c6e529896d0886384c7128e02862751dc421426584ca244cb83430f80b6068409f8525288d0c261428888860b090c7fb42f7959e2b741b1842521ea2b2a0a4c1db029108a60e5822885e71b3c78e42e99b7642ea173c5ff17490b962d28a7a8543039c15042c980464aba002c1010009063e091818e81c7038c60d42c38e420d0a15cc03d1f1d0a8e374874a854303a47be429d8cea2a4214bc05d23a1061e2658ad101f615740c388348523168437d8569100a1c2c47991390b460dac38b92772da6186c63142818ada0e5a13ec363222509ee8c7830484ab0f0452b8de91c3205f40bb8da923963712125ca57000509162fc86770042103c8aa928f0f4a4f2c76b80e908c908be3ff8b2a84570bb41778b06841f27744b941fb9d8a59ea0fcc2350c2a24c41934103a42e040a0fbc7351c4507d611a885b2709077e12881b58006065e7248bbc832b593c87b40f18046165c26985050df64ba41039649090e2b7a016d37b0ade4d52011c0230b8247aa011c197032a16542e0802d11ca03c486a81b5004657ec93b92a30cbe174a0dac1e5169e59d20cac0230d8a196a011c1950b82521c0118a8f0ca506562e093c9032903c62e08595094612a45c6402d8b821654b57802d004632745458143146e22fa016c595005a1c4c03580230b82165464e86770cb900b62ca85c1005a47d425480f10b1659441848c0f0cbe366c93b89b481e303c48fa84a9005a17043aa81a3126e02342ca96af11ca1b9437786f309a613646e481df03ca06d4a3d925d00ea03ac9c580ed0cee198491783ed0ae233bc9db80370e6a4fd46cb8ef90c8202943bf91932736387a0efc6e523ea17042ca858f0cbe366a0cbc023151d03c607885ed187103c60118a8f01e2065c2e090d50ca506fe50086312881065e0ef8023032e0b841d5419781e21704a43865c81e3008c2e0859501e2163c2c581db0dd61332078c5c101e20656011875723ea1bacb2893932c2905260d991fe81e31be42ca934c81df23dc5234023832a008c1038a2c804703c40ca85c10b2a24dc01180ef290e48648fa85510eae1bac1d288fd0b1606640a484bf005e43b4b0a91350ae103be2e091eb0b82008c2ca80ef01a6174c32f8937285e4bb493b910881df03bc078819511fa0f32077c1950d922bfa011c5c1004644843aa875705aa0434077402381e206542e0942f11fa04348ba8023290e0daa011c1f50b8250bc3a68023032e197c9744197926e17042ca85710ff64422011c595032a03c447e8101037e07d42c485c10cc604340cb942f0dee483401186f5003e0c8a0fac19501e223f449b85c1021a45d468793050cc903c60ca85c1285e165407480d701ce128c25b946b095203c42e941958b2a17040fb819503f2162c47293750dc200b48fa85d10cce0c04080922e832b170447281f7032a07d41d1942f03f64a8c9399175288a081c1b585950dee483474741fb8b2a228c7be41f98dd61384a21875483ef1654b2886e526e907d6890946b24e507be9b1821683d3074c4b241e3870203020e9c3830181071e1ba80c083631a6406040d1a59222e42e69373277d03060e389a90182021a061c99f07ee24144d2808701861c144cc82192e05030e04385c70e56223c3b58f46810f030c04392e917ed030e4cd867b03a5021e0e389a9015226bc06189ad12ea266c04382ed130a59a45ed40879346021c4d081c713520ff406189ad015226bca9580492cd22fda043c1cf135e02a44d480c3135a021c4ba81b117ed030e25e81e3134626c44d081e90ca226a406889ab018626944cf81eba36e4c1c7d241e983d22fda0f1c1eb03c626820f5cbf704f607a64d795b1015226a20f1c99f1362119c005859d1352034405489ab135e1c1c2f98fa505ee21644d2970310ca10946638629133209444ba41dd8b3a0bda068c9a90152193c4d740c3935202a44d7899f1f4a21643f9856d12ea2d1c4ce9105133224d44cd40c1815226bc0689702815302a412b97028153030c4d380a9136231a4b8140a9ae0602a433d80c3134e1654060873f21323262061c1e303ba2224a3f872b21be26ac38180c31361078eb8180c193421824060814d136208b412186ff213621fc1fe89a283bb20cc33c899b06f2255c97489a318fa267a068c60901a2073e2cf963e81a32684060c1cf1352034406089a281a302a40388bf68183139406880c11355074e1bb8984839f26a423389af04ae0534727822d0d1214a44d68879133d03462f9846707fa095442c899b116e034451e8363004e26ba068c5f313320344387831b0ec2132426589a5134e116c5fb40d19332188c4d782571352085c6dd80d112e9071e4498bf6810f) (ReplayFast.packedGroup 6 0x13141e6811b01aa0b24b044335832a0302168c685010502f652b94588157168493b95d9098a02ac05e4253a20a1c5c9a4816509ba17742a041df8bba150a0dac10525b506561ba80b4820b1c5c88286f70ffa4d4a053c105014d04d603083c1077e294c72093b72252319a082c6f70b4249f2053c623014d031688285a1040e06f48c58ec718cd029e449865680c34414a02916d032a029c03081df172d01860538195026a45b4a02910500c22b2c56880c7018101860308651014e065409a916d220a030447983f30206090c08280c517262d2c6c8410584d243bc19a4061836a029c0ca90c3280a44141298b9717461a2c5c98acb00c21d1444f88a1107e1dac87486bd172a21fc5964061814e50148828b97218606545c98425159645b408285951fa603048c5806100f63742129c0a701824414a0290c322da04d40ca80a704a606d20efc1df15ad094e16880c7180a2b5c9b78252818f054406342d197be2b441298393174d06d6053819522da44141688b9e818f10942ab96a31eee593c79240a7814e031c0ca91050d8206d41288c2a866b09a46dd826b1c92007c06a90bd0025029e19a83e7046a194405381350e6e1bac479938107e6050c1218ef0884f39049db43e7814e04d439b86eb22da50145688843084e15742ab9381162d0cd63289221032a45b4a0283f302065a8c19a432f87022ad2053c32f0ca2029c910940522da1c241f3819507e60cd61218335140a2c84a9c8b7c866b090c212913700923fda197c0a7018e065409a916d280a44141978c451882186c1f7870911e64bb40a194ac865f031c0ca916d220a0b460ef86c0814f031c053910518561bdc36883cf0d9642d2053c13507e20c5c0ca85f30c12031c39b86fd21860e0c1ba912d29622164431908f0fe61fc49958235014e0e1c19a82d119262b845158e810b7d0b461c387370dfa50143a4851915ed065e0478842814f031c36083c901c2029c7408a16818f0b448b6940508521c240638195220a065c001825115a24e4442142d1a80a031c8b68195220a0e0c0cb800304a223cc51240c7865e10a41f88195018e4414a028737026a0654214916d0e12211c4798383085a29944ac8a630d0a0b449768557084a57f4792432f826a114c197808d1e310cbe22988f3280a45b4214870908a21ae409a87370dd6430c8828f1900b6593c09f811b20c6282c0478f671f2e08240a885e5065e3ec483590690aea33c2229c4290d721bdc86090c3280a186c3238a0888a3430ca0291051886114442384530aae26ea229c195280a430c8828c43108e10948b693cf20c5114635c8cb6885b23cc5174429885244144798a5c885344148b681950d72077c21486568857428455b42f985f225bc2228443204109b621c843b006609b2214d16d280a10a421590bf0f4910aea02916d08521e9402783ce88532b44b5188bc884f3c64b51808d1179108e9b688ca87e71bdc82385eb295d0656479819522da0e0c53b419587e645b45fa87370dd623d48828b9d084650145ec8add231606540604423a2da501460043f3a2da50146009105280a45b439b86eb026a430c60c88f314aa2e7427280c1028605447ae85531d9616a42d693991f62302209ac3f3026a45b44798592880703041c1896a87ff0e0c55543e7a61643241e741358e6e04b437588f507fe04d41f3910522da065c001825108030e0c56a43ffa2da44140cb88f3026a0f9c39b812d0dd6000c12888f5144506d68b69105036904d61f38737026a0ffc20080c10aa605440628e551ecd10064798a190262210a1ffc3e722da441409981df108504d6479940507fe04d4099896487ff23cca028a4f07eb04c406043e7a20a23cc1f383f5026a04cc4ac43f591e60fcc1f3910529290fce39b86eb025a23d21f3c737025a1bac47a83e7220a23cc52143e7a20a041c0e943e59ba6394428e8e4a87b730cc21a43d984622df2068ca7901a10f5e46b839b09aa105402b878e87ab0f54a4b8e2a87ab3b0478843d1a316042c63343bd84de32b41de81731e610f1e7af81711c5509be777899704ea09cc7754017802e37741378dda877b32b4a4b43af85aa412a1d5c41d1c410e8626887e6873f37e47e88f3c872f3e8c6f3817f1db90e16a638dc126cd0b5e79b8df102e23b8a0a4d3f5000609cc71741418c7636ea093c3411a3229fa061c14903664afa05ac085018227c41c09669130d021604283a10cb902164df839f111e1dac44488490742273405a89c5010a274406186bb0d123ad422790d1024e49d44e34127939e085c1d089cd073e223c3b589c10d761a24b0a821d1d6a02d44e28889106654244e1859d010a2744a7989cb0cee17e441588bb2a7e538c733877100c2576c09385872bbe04ec43f895b070a261a093c9c10d761a243b896af1f6a0fc454940c3873e223c3b583a1139a030c4e395f105ad030e4e780b5138a0e7c443908f1112212404280c913a102d605a89c9072e1be404289d1073e223c3b583a1139a1aeca798689139619dc75a8721018615248f78ccd13e1030e4e7808513a20e5c4e0839f07422734447876b016a272435d86891d6a53cc4e587210bf2085c37c88bb09b254fc0a0948b21d6049c4028977138617a406143a1816a2724ad881d312b50e7e04289d121be273a1cbc0b51392363c4f840b593e2))) (q (ReplayFast.packedGroup 6 0x21b40fa876f28820ccc34284c126da0e1c31083cd091e2d7205fc717025a077c2c99105002e022c0af83bd018234b4387831704a2015405f83cd070e0ccc3fa81f528821a142608cd10c4102fe38b8017025a077c2c9805501fa02fc32b8685098209b49b640bf8d02194413f83ab2881015600b808b02be04b4882805514a602fc51c820d03d2078c16740bfa6ce531c05f41e383c628e20f4d4b9003a48d20f1c17d03c50156030808b220a1bdc1e280ff253e02dc00e805502ca351c3e44055825a319c4aa4017945a018400b8717220a1bdc69186570d0a07a402a828f0f4a09542fc86f5003a103426c943905b60592147c301220a1bdc017839902c9095603087171a46195c342910511ba1bdc3d285f9219655b4159803483d301840969217078a319c4f84017802e5afc6918656802f057c096801703d225541de92150112035485c420d877a078a0f4c6f7220a018438b815f002e04b402a81e9005e007401884dd01560a2c0448a3912be03a452984370dea25b42fc8443087e51046f993ee83d33b1c91a943902ca44a414780e501a626fc05a93f7242a14dc47582550635005e0af871700c244141068055002e07a40968717003a022452980ab1472364c1ba817f018102ae26e8031003a02ac9b340179d8e04b405a828f003a0224529817f002e364c5188a5e851f48d40b280d3242a10a416740558de6048cb6580552a950836096871703be28e4751864302e6078a0efc4d121224d9a0afc12d00c244148438de104d236ec1358e49003e00bc01980d501ca03a4044810502ca0ba44638a39184a0cd2000c0a7220a000484382691b7609ac724801f01aa04141748a2c82af2cb459783931689041605b9233017100060238717014e441437b8105000208340af827b03be552c2a3812302ad077e8bd84dd220a018493b81e903bd057e106910500c21c5c0cc918b04de0f140af954b0dde0a3c19bcc6706690a3e137910502ca0394147830314590a3e07f8657061a4db4342826da22218820afc0ff01361c5c00e84dd2c6e02dc2a0815f05f64222106c26d041a1b4432b420da20a018438b8199231609b410683c50dee19441b88301066e0a3c1ccc0e70c550dc6328910500c21c5c0cc918b04da08341e286f70f920a3c19bc5f905650a3eaa5816509b2423463388eb1d0d0836882806111ba0f1438b819926a61bdc14786510c3e1864159954b12ee13643e48165211a0832159c4dd26310a3e12183030cad09b688287170332462c137827b04fe0a3c2a185410de609b2147c71704f644140cc9353051e187c159933d2a964b2c759820c85671c5c30c910526a61bdc7c482b3079a25dc16c81ed27ce0ed2147d1050486195c720838512824b2ca6493e1041909fe38b91050dee42c4524427b8c3a4ddc121420d98ce26fc1068e8684db1bdc38b910500c2055c26e81e9a46a068689483cc82af3cfcaa54001808e1c5c053910501e642a400040f38342050c21b95a309a24f52000c0470e2e000488280f300ce567c03091050dee059491a912901ce250431540f38dee03cc0b280e70ffa10da079c031267a10dc13791310d9a50b2033c0d301ae200c0b24055ab1a0592000c047014e07a4082806700c21bdc1368c6707820f146e6826f07aa0afc1398da103aa000402a94b91f86167c9324001a6f236dc6d9800101e601142348157051a454424a849b1b7a042c362862a84db029c082910501820e0c743420d9d0a3b5446941e98e2e018488286f7066e42ac1ee80dd01ae039c25881e9041a05942a290db09a24234735826f078a0efc6338ef3016a09544759111274e49da12acd8d12b1083626e85450246486c6f941e9a1de016c1cc4105808e029c08290ad00c2446438b9105033236a47828f03088626fc0c081791dbe3afc1e2923504de187c6f94105808e1c5c0539105020a462c17c89bf033236a478281811dbe06d62f28a4883330e840a14105a15204144df92db006206846d48f05030205e476f92351d7d041696d81a11e0236a42228f04808f029c02381e881573d5c30b8508808f260405580a7220a01ec08281b504a2462c096898100c2441437b825504f6421c1348dbb04d63924136802f0066083406a80e501d206640b48dcd2d6a1cccb15914b24ee0dc47258dd3078e2c8c7048de5083e044404b828f008e1d9413f4371825a05cc6d594971b7e370c147837101962d5213dce1902fa05cc6f492c51b8906d65cb812f14c504168c580ab00c244140828b9704a2260403d8255036a36a46d8902f26de30120dac98100f644140558b9704a2029c37b81430b3a06d459c8e43269e2ffa0dac87f028504164c0807b0156029c882838314c6094418b87cf046a08c45548a3b0d0a020c08292ed028504166dc855d25da2a6a055cc0107fe029e05380ab0c9e04146008a072a62260403d838116fe09ec4fe81b484a708d41fe83270fda1fbc42f86d8836b260466d8a071802338c099855d07ee36e4afb8e44820b02ac0538105036a5bd4368825311060f320dac64f036904163278b3f00c20efc327810525b616fc12981de8853294c0be826e87e748d41f3c1231fc90ef61de8a5287b317fc31985490cd50b261ba8c8080a30b240288bfe859308d41ec40aba3c6018439991050dee168410388b927b249dc9fd80fb0156) (q (ReplayFast.packedGroup 6 0xde1db910500c2011c05383bf1ebe00dc14681a3223a459c7aa8dd300e60af415680aa806f0a347af81a301aa02bc73e80c51e96244c7aa82bd1f8a00dc022824724f23dc2062ce7d1ebe08b48f6945f055d02c6053806100720efc7af81a3220a0edc1218f4b0162040473e91dd23da0aec7aa96671eb102c601c80a700c2090c7a5804f1e760efc7af80f9076e168445c93d903da48743e98f588073013c1e68039008e4be201cc04f079a0c0401c808b240e576201cc0a71086013c1e680b11e960c0401c828d1e763db40d18dd301ea01cc155829f1cfa3d6405282c504221e0c3bf87bf232608e2039c04f1086319c053804725d24c7420c807281630c0472091670552319c97493b6807300dc85e8dd3007a00e47a582a71cf902b600e9188814f0004421815100cf4414053404f80c2011c42180010a1e441437b83b707820f14962820300ce013c0a880a7abae2b2a027c28d03463db47af82bf014e3d2c0278dd3271e02ae7678e7c814f0afc0d1884323ba39f404581b70366489c1528dd31e5a10f459140678a1e4b140d188430486019c7a58f6d1ebe0afc8ee8e7d037206dc9fc850d00e716d47b8406782a20cbc565405b84863b2c77b8151026d0006000801715ae0dd457b40178002005c23680170002478c02d884302661bdc2d08207117259a46cd853d27b216a41c081871585016e882805b070259a455f405b98be19345e940478dee10aa00bc001002e441442186f70b42081c45c80c50a7a4f642d4812d05222b6456a81871b35005e38b91050dee005c0cc807301e5005e421801712120d3200bc04719a22b4450c87171086441402d801700ce2b542ae81b511a5019e268954b0156151a02dc3f115a21074856864d15b6016c4848ad480b71574306881b088d011e568918b1086441437b936715aa0d342ae8db91e420fec1fb844115b62b4c792864d0ca21a0c25281550c56019c1e84001814e000408380472316016a02fc3ef05da2cca02dc5ff00be0184327910501821bdc02d8123016202b41f983e702ca44a4987412380b6017c484815f220a01540608ffd00f61c5432682431c82552c31d81230c9a386409a80ad2339048e09180c080b7017c484815f0e2a03047fe807b00b644149a8864d02fa090ca6480ad21320d0c72281731b9d05f6060807b2102157409883fb1c12108472290990821057e0608ffd00f6017c4848db90247157484040b1820a18ec42840ad8c9e441437b83e70352059202fd1050e2a017a039c62d02be050a02dd1050e2a016c02fc143074218b40a186f702bd016e326918b0182488403d805f00b636e202fc55d12122fca023c1070002029c023918b0e2a1bdc02f912700e6057c38a84d10a8e18ec3268061070a04144b4407380b61934910814300e601ec6dc855d153d01ce326896880bf016c3268061220a1bdc02f814300e6167c6328243015a17bc965802f005200740918ee4815b0f141f9862f04dd01ce38a93510c9a193c37b80730a764b2c2e282b31c821314317810d04dd01ce37b967502ca137409181a72619017e2ce90e080b71c5432691050dee04b4a2094c726ce134493c96732a960c8c31b4047a20a000438a8107014e1bdc02d804712be017c1fd8359025e0dd4537405f814e00040838047015a1c54326910526a21bdc327807300b60e0451c805f299206bc1ba8e451be205f405a40ad8e2a1934882806126a21bdc327807300b601541c08a3900be53247208235035e0f0491a80ad2bea38ec6e787cd065a09da056c715220a1bdc02d895f07f6427a02fc061046a0e0451c81af12be1bdc704805f078a02c4702810b015902c6208841700ae088a02fca3912be08d437b8de702fa017c0568e0506ba1042056c43f1c0e1294315405f9bce05f44af814306020f3402f84171c0a13a41a18963153a02c444a8d8a80bf02b402f841b056d06be33d8082808f462c0538001020e1c5411a80730dee4414326805b0286369c121838900e6018437b91050e2a193c326805b02864d4411a8da7299236cc1218db9050a1f340ef89e31b6a10cc315922b008e0f4202dc05b1211057eab38e8880e701cc11a910500c21c549a8864d0dee057c4df81af039e1344a639367070a59cc1f8954b086618ec316889d020a0c541f981f902f60e5a0e7d10512be073c0f1c23503be18540fc88610dba0c5c41c84f1186d077e1c185ce835f050c02dc3a109a218b4ab3813f1616016c64788130e7a0f620afc07b13e1041e0538a70820b319c1e283bc817f05a40d7801d28cd011e6d382791c820b8c0d040179d8e25ec2a14001814e441437b80470e2e0004096815f002e463c05f805d26ce164c4af805504a20be43fe92da80bb187c02e82430f16195a05fc01704f60404a29848b24ed0156a11810714c204cc5214017802e015405f80ff06060aac32b87a5222249da05fc017025a1c5c88280bf020a52a49b3911101a60594055c1230155041605f815f002e022c5298055220a164c4af8105284615740838a60820b052c38b80610116294c88286f704a21c3c08282cf079a05f41c3912901820cc426e81230fea1fe437a81f510d617c4a2086290c2e107417c410581fa48d400e810501720a9498d40bf80aa1c5c00b808b02be04b488281df077a164c0608d2d04a20c5c38780bf10ce) (ReplayFast.packedGroup 6 0x4a9a039c061048d00ae00d802a80c300cc039402b805653e403040738cf6181c144805c80cf538412340618e7a017e12393ba809f335402783210cf62424974813e80bb19b4257867080b72d445f2404f809e15ac02d404f80ba013c268949b2019013e02e87251f0a013c2fc867b09a21bec0e893bb241e04f4806405d84fa016e7c285f916f61962027cf8502c20b9c37d84ff26e9011e0e38084808b40e482783bb1f7500f60fe83cc8073345439f403780020daa016c21b14b1006628e8f70800300642ce803d008a00b400080471d660d9c2834001807a018400c8045005a167401c80370002441437b8e910bde1cfc1e28201009e15e2022c03d00c200642ce80010a1e441401c80370dee011445f8e910bde1cfc1e2804f11961bac37984d52e8256fc93e8657098a12a45dc404f8b3a254c28793590c9a002cb5184c501d209ac02740458032167493b86770089013e13d8ed8808b00642ce91050072018402783c5008e00f44a980010a1e4d6401b86f711961bac37784d509a6160c943805b008a090c25a8ed92cce19ca02dc8dd04120f148238657022e12d42ec864901d2599c132404f803221fc00c859d27b200e402784c501aa1bdc000850f220a4d644a9803d07b64fec01b8d1100b619341358ed9267a475402e839a80b700642ce93d90072013c26286f70002143c882935912a600f41ed93fb006e232c12184d307d63b64aa2884d205d013e64d8018808f00f400c859d12a60004287910526b200e401b86f701ca039c0f081ed2cea0f6c4a0864f00164fec121826b1db100f600c859d0dee081c9ec803d01f6366a01ec019007a04f401c80d10dee00642ce88b903ce0004287910523e249f4078403d840e00642ce803907364cfc9b683d6803300e401b80010a1e441437b803d11c2168410388b912ba011c9ec80192bb206f408081e701d61314327800b05fe02f49ca86ab1db10066030803d0b42081c9ec9105117200e437b96f51b364fec262873301f60f3406a8101023600648ae9608807b00e4000850f00c2441401e8a7f02d64b1406980e72b5a131201ec039006e0004882803d0c9a104402d804f12be01541a185571d25013e8828001006e00e401e864d00b6050c027922103c62e4c46a8bd0809f00dc027800080b710440a180c1137e016c1ac854f1e4227bc66b405b8182510411a93cd06b100f6000850f2d46050c01b8001007a164c2018875009f462c03d85571b7100f60308143007200dc00091052316016c01e89bf00be10941f89475009e3eb4134825112c63c0c70b8e9f151a189c0d683c51f5500f68c581430dee319c85a827b00c2050c8c58c670782373410483c500b600e401b8001220a0414b33902f04d60ba461280e902ae28e42628ebd001600f202fc061231600e401b8001220a1bdc06089bf084a1ccc027825105f2295c817826b2c56312405a80d501d2131c1c984c52462002c507405b80c2462c0a18039006e000488293410202334405c801f04d204144df842505f20944027c9b724ae26e201ecb4b007a013c0a8805b0a223b22022d10500c20f0446e820916cd00e68c5895100ce018401c80c1220a0004287859f008e319c1e280370712011437b80731d9a017c6c88b9280cf0e2402280610b3e023404081431ef64414000850f008e00e406080370dee01cc79783c51d9a017c5c98b2d0aae019a02fc15121ee017c7a14081a20a0004287859f008e0e240228039018200dc1038f2f12a201ce5a590f725822cca033c38900c200e40608037220a0f148858a532cce465a01cc59f18ca00e4516404f846a10840248b4b1eba2c6a01cd1050002143c2cf8047008a2544103895d0dee00dc6cd848d2bb200e47978698808f4b14b3885ee808b2544121403d846208d43c88048807302340248231169643dc3e540378002210c01c803d0dee011c022803709f24dd201bc03d008e4d1c01b859d08450116022803d006e0004287910500ce545c93f804e80cf00f40238045006e210c000850f220a019c0a880731d964d1c04081ab1cfa2d741cd408182a23cb40ed916911e901ce7658f3b18ce06b40458112808f00dc7ce4045806e522450c403d908600dc1a681430002143c8828045007a01cc5658a1902a23d7476585a902d205ac962804680e700dc236404f8002143c8828169258a02fc2fe40478bfa17bc00e80d30b3e02e2022c843006e00042a9803d8802288a01bc843000200dc01cc55715a100de01b8a27006e193402388430002441401c803d15962b7456a81510a1e2b441fb96a3084a41dc7bb90e702d100f698a8001108600e488280370c9a011418c803c808b1c343888aea807b04cc474883b0fe20c9c41c8375099218240d186df042600f40a88ae2807b0e0409988e910761fc419387a9106e20b40c1818501ea00f411d87bf0f7a1e0c3ba80a52b56020201cc0370c9a011c42180010a1e44145698ae7162a2c4409980c715a100de01b8047008a1044053910500c2000428780470072193c0338843076e27f41218e771e9604b4568850f018e0bdc5358b24808b00dc05391050002143c02380390dee3dc4ac085b4807305a4a2880ac806f00042879105006e16849354037814e013c0d18061220a0edc79d8039077e3d7c07c80b1006e3d2c062808b1ba601cc152825d1eb1))))) (q (q (q (ReplayFast.packedGroup 6 0xee3898afc80573a840588e991d49006e393801b00564db401d85df23d6055201dc01b00564db401d823d12a2008c030806b23422882035c01b04320212030c72702a900ae00d802b1b1e28b2015c06100361be40118217005619dc2fc8ed719a62a9c2a482210dea4a3cb21821f1e3e1d62015c2190046018400d86f9042e01ac5bc8759005501ae00d8c47042e008c122815c80c3006c38d805f8016286a015d11b251d006e0f1801b03fa0e9404b401b83be095c59e81e3004619ec03f83a300361b84374806b0e9a4284335802b2b7e457c2519273004202bc48d91e4803701fc0ef81e30542006c2d3874f0406074200dc1df03c619ec03f82a100461c9c03089e70036017a04bc1df17ad01fe0f180230cf601fc09a83cd0e9e49cc35784610ea60a8c3ab407f83be1c9c1b581e3040619ec1e482fb012e05349dd85a701d6035c9ba86b10dc21b8c3a884ad00fd07a6254922a812f0f0c1e2940f012e41b20f1c1db03bf31dc39389b30cb9076e12b86d283a319eca0a806b0d6249bc3a941cb9c9a3de40ba8fce833f0b2460041478e261332064c1cb057e08a43dd80cc818b101c0a34085912603140648095111220cc39383750ab2427c53884c929a20212062c0c5145a53e42ce85f703de08f411680c9012a22243f581d0818b16940628fd70bee07bc11e80c9012a22243f5822d06ea223c3b5819f03a33fa42fb86f90e464bf40e886f4833f067cb238944818b1694064809511121fac2fb81ef045a0dd439186771862434473991ef0d12199c0ed812d20563cac02e84091dce0744769854d018a0dd41c08095110e2d542918b5e83b70dd419383150702464477d8b552a9a2d5a0e8c6f3062a243428540c9819216742fb81ef0df2187439f41b7952a2ea2064c0c9033b224c51640c992a2067404a8887211e22244248833036e07440ed8be301922f920edc095111220cc0ce8951036e0744443908f1092076c5f78bfd18c247644c041db81922fc4a848bd483a330145fd8bed2a122f7a0dbc59526d9067634a80230df21c8c79190950d521be475a8a210696428a04ac1b70e561c0c04a819d0e023004b608bc0836f067404a872b0e0606dcb6081cf86f6572a0dbc0950e561c0438182c8833b1cbc86f8095104e025486f872b0e0630141c0887f1705025604a863d009e437c8c84095836e171c397854d012a06720dcc23f22b6085a0dbd0df036e1cbc0dc855f199d06e686f8bfb21be32bc0dbd0df0432280c39741b58df213aa049c093193d06ce04982b8835f024c93841ad81260eca007c093001d06ae049914c8353024c3b641a78126454a0ccc0932265061e0498794819b024c066417d81261e320b9c09310410596049912482c33b84023415f845e08ac5b782f11591055e0ab8ad1046a326c0b0415782be1bec0ab803b24f9057e0af816197a248dc25e8bce82bf057c86f837511120a140998c5c82bf18241f68cc9140604cc184872e82af055c3048c7682af182433a8f7f19ce087466f8243048e12f4143829b00b24e5c26195bf22be480c2e186e52ae23ec44af81e51f525be20aac6590016196a09fd69d1bd504de1fe823504a61b6c36e8613260e31ba09ad40f0569048e1fc8b42822f1cd472541138ade0002084c7350001041e03d844d14ea206a082c375191103ce9da93b081b7035406b9224818f04cc94640c587022d5a05fc1f71c5502f6293951681633a8432082931fcd01060bd81cd035a1d1c020837d237902b6389851e81332e6c1ba8c28812f1c6c1e483cb28121c4c10083070caa0f24a0483cb04020c1c084809726da177ca34409782120c3416a85e50ead02562d08fe11119024e04a80c5012502561bd8093815a024c04b8705120e0dd44974093815a024c86f8095013224b204ac0ad012602f4b608094813302b404990df018d025e049872b01590256a3f8924812702f44448097020a041c04a809306d2036a049c0bf284202b412b85290cea20aca00947b0dca1b8c049809906ea252c4458938813302b4496888b122d024e04c809308dd02564448c9b1092025404c80b102260dd40794113909224ec1ba80b0820f02b4393894306ea038a082c889020a036e083837501b5041e47f838112150416a0086851092025404c92e9275e02c41ba893b01e74d1449e40b1812a026448c9345123d025e04b838106ee242a04bc0b12802222404b80f300e20dd449d8375013202544249345127a02b466680230dca1b8c4a5888b064a24e2079c889012e02b44248095013201c448c9345123e333401186e50dc624b44458917246e02b4078c727008d02c647f837511f5025e05f8097121602c406dc37711f502c648586f9199a02c204bc889017e0dd43ee88ef01b623fc118809681b70dd441580db0706237a06dcc91269624e2063c3751295025e0498097053102b605680c681a311e49b940c79cf2243c062c373121502fe49f8375124102f64998375121d02b605680bd015a00042a680bf018a1f7c06088db24ee04c42ca884b123d0316000854d0dee249c90180c5115a4fb446640c58266212c1c188e6817f02b4000856f11c6246205ec9272ad102e6128834d108502c61bc88da815b24ac1ba8948815718d4ac1408192460202053c4d709a6135403080b3006902961ce89bc8103027c05080db01ba) (ReplayFast.packedGroup 6 0x1b6039806d178501ce1b9837b175d01b6007809100fa00e4049806d0b4e49f4082406d981a01b412b80951112182401c814d00e608b4059828506ea287a049c00f00fa303403680391816326c5f880a9246e0f8c5f24091801e01f4606806d0c1200e452885a724fa2e1203ec6b9171e01b60368893007101b66438375180d01a60078ecc80cb0fec06d4059a0ba38dc2209064807f1a14976403980720dd498b403994e60e0c5d7400fa316003c68d8039007e4a44b8d8ce6807300e402c403f807e07d401f80db00b2111437c86fb1a3612f42088d21001e179469981c903be1b146ba82c102f203dc258854d0dc2143c2de8e6d1ade126c0c881990366351419481411a79016601f805903ee33da02cc03f01b6003c68d86e10e7201a4681843f1a0a1b1402c939523be20c202cc09119fe346c01f854d02961b1468682c100ca003c25386e10a1e17940db85bd097a33ec73680f902ee0724683849b03524fac0d7810f00b233e2034cd1b0df21becb45403f80d200fc6844069801e024403485e11ab101a668d84bd01ee003c01c84b100c6346c37085e50bc203d469b86c50a1e14ec6c28d25058205d40e481b70b7a39b46be849b27d606a40498d2b021e01660d1819a807300e406d86f90df6104402c803f8bc2003a01cc4bd1a35003e68d86f90df6003c06d803f00725a2c02ccb53088a110c6b6403980fa00fc02c80db0072003c68d873b0df21bec25e85ef0822033422281f50e7617bc37086e70dee1b942878545036e01b468b8127023201a489c9223040e556a066c6c501ee018c37086e51b0a0b0425080f50a1e15140938d6b03b21d0c96f80cc81eb1be437d84111ae2477c7998d4880fb00fc06d8d1b01221be437d8d592d16077a01fc6fb0df200fcb458d1a807f00e42f68059001e346c03e84bd007e036c0488d2f088234d437c86f70df619642da863b141900fe06d84410df21bec25e815d0d8a4f5c0e680db0882018c01f8d7b058212840e98092807f1be437d803f01ea128424c8d8102b23ccc6a640f5839a06b407a82c1057635340aa8d5081eb073407a80630dee04520aec1cd01ea018c0488d570d8a078c6ae8d1d094205d40ae8093019a1eec1bf81ee82bb02446ae96e3058e35046a781558c764ffa03ec5ed1a6601f40f18d2102ea074208ac1730f6a24740f7407d8bda34cc0e680911aaa03dc0318d6d0d8a12746ba82c1030e21540f58d33039a1cec37c86f70df615c428785b90e8635a48e5834109fa06fc68b405981b600e40078d1b0df21bec02c8d2700fa360c0f182031af101f606d800f1a361be437d807c80b3036c37c86fb00b2360c03ec445040101660488d5b0df21bdc02c82730cb2352c31d82091af101662f68d3902ea07240488d5b0d8a361c16080f701b61ae437b807d1ae600fc22081ab00b235e424d83b71afe4de486881590c46143c6a5927b251501f60488d5b05821be437d841108e612246bf81551a2501a637d8142807302446a98039001e346c37c86fb01b601a425e84111abe11046b0852f23be3ccc001406980d21cec2f740699a36003c37c86fb01b612f42f6841100d2358a02cc0f700f900e637086e503fa15140078d1b1aca143c0488d1f1aa6075c3628d670582128401c85ed02b900e603180911aa603dc0b98773019a436439d8739022a56f40c88d3b0072016400142098df21bec06d82038882080625e84111ae507f60fa86f72bf101a62228d5e801f1b84372800f00d234242a281f480d31bdc37d85710a9a003c68d86f90dee1bec40e841d01b612f42088d031a0232fc1b5809529aa112a007cd0b0dee1bec0fb8d090ae2143c2978d05093a01a40488cff1a361be437b86fb097a17b42088cfb1a0607341e986c51a1a003c8b88c2f085d07de0488cff0dee1bec39c81f50a1e01b467a81192a324edc67982b719fa0a544c580da83eb1bdc37d881683df07349ee41eb8dee1bec2b885e11039078e37b86fb0a5e15c20efc09119fe11146aa405980b244fa048c6f90dee02420aec15d1a3d074637b8046836f1cecb6c96da82bb34040ba8d3082af2fa41ba8c7082ab126c3f240c58f4a19dca7c86f9018a103c27a8b0e81b7470c06d95690cf6443206dd1c30b424434abc936d244219740ab89be81630d640604097836e0dec627407f81b601fc05880970b42006ca1f815c81b701fc04b81550046479c06d8a83016201fc2d0809702bb4db435141558b423f8209ad4ff070254ea058c03b25b2008c63c869d0cea12f43a8943b0b9a130c659407f80364032035c59f14b500ee370807f003600ec666900c807701fc00d86e1007619dc030cd9b146500ee03f801b00760184035871d21fa528c63994fe815b0df459a407f80c200ec035871317d601fc389871b182e1c746018c1303d62f7203fc7131126147a01dc07f0076006c38f86e1015a33343188e8c815b00ec04bc01b169901fe37086771b3600ec00d907280771b8401d86771b3602b2035c71300d6537c035801b177d01ae035801b238d01ae03594bd0e2650da035c0230e261c7c38d871d00d6305c6748bf9187e33b49188b1c80d701ac38f801b0c6216843709375177d01ae00d8caa80c31b8484a403b80761c4c43d403b80c200ec389871b182e48c403584c918f501ae389871d19050186389871f1741)) (q (ReplayFast.packedGroup 6 0x1cd4a1282590066036c8c5818527ea0cac50940338e2601ac2f085ed0e6a1d542b6856f0082446401982970156104c4a88416815701ac39a85e1290e1c4c3aa85ed0ada15bc00f801d015640b400a4033a232521c3898033019e5a1c27b8ee10157061405583128197185c06340758c3602a2035c00100822d3202cd0010886400a020c075008200048618059013607bc079405980b2521c2ee81ac80b301642e6806b008200040118fe32019016602c86c52d76195a02cc04100d617bc2cf90c30e261d542d0873d00021b1403a859d00b21864b3a81b5028e0d0419b406b80821b1425480751b4a17942f5810b2bf62bc4a07864d0d6d01668c78074808301d48c785e726da15bc03a85ed0bce03ccae88143004615b42f0871302b6521c25481bf01b6061c39a82df0d8a01ac262810d079e07ac34b8e571532365c6428a131c5e01640a4804080d701d42b785ed0bce03ccae8868700d6032a0c3c4111fb606cc343806b074e0c8a065c3a70195056e12c948680eb056c086815b075e01d400091a280eb056c2f3818701ba172c03a4187830e178426286c9290d032e2b781430ada450414687351dc2078a03ac0a90196521c073807482b707640ad41eb8ade471a0ecc1eb218600040ec88ed03df1c4c08085dd0eaa521c25483a906c907ae2f381d883c70d7406041d9830e076438981e30bc250920f1c1d903bf1784080924f09890766476800121862bc42e685cb03b203540ef8a8306c9077e03081dba97a064432b41d9820203aa030c0012019003e007806083af003c3fe41d3801e225a0e8c00f061d00460078010823b003c08e41cd801e5d020e4c00f08e906fe0078b78836f003c1ad41b3801e4f1a0d7c00f0b6d06b600793748357003c16141a9801e178a0cdc00f24b1066600791cc8323003c18e4187801e43120c2c00f1cd105e600791d282ef003c3154175801e4cd20b9c00f2cf90576007968482b3003c9fb4155801e489a0a0c00f198904f60079510826b003ca1a4127801e559a08cc00f1b3504560078602820b003c97940f7801e22aa07ac00f256d03ce007926481c7003c93e40cf801e0f82066c00f2169031e00786f481672d845378133148902c6601812f155902468ed816709ae142a03fd4931635010e00787251cbe1bd201fc727004e010c048803f018e036c1b580b30162033c071861d0cb6188c007838300fe366c4b8872f0dfe2224415883312a203344b040e3801e463c06d807b026638d46d786190cb6441c67240cf81660244063872706d6036c0678026816302cc04880c70e4e0dac06d80270162033e06780c081631c9c01f80db018e02cc048836b004e02c4067c07b0c3a024a058c381016252f44c640b38e4e0dac06d80b3007e15342b0855b11e602c2063c0db018e158442140c7807e0244021802701b6033c4a886c100fe08b439788890fd6038c07986ff1086031c58840f3987633649a189f481c708b439788890fd60dd4447876b106620ac03f884301c62bb49a18b1e81c71bfca798af5019b0fdc44c9509019a4fc483c40cf81b6009c021803f0e4e038c56a872f111e1dac444882b0d761a2475a844f019a254456940cd87ee11aa059c03f012208b406680b3108640943978889189604cc112928c819b00fc4e940b381b6009c04886770e4e0db404980ad80f6011a049c00f231e4bcc71a403f812628b401f80268153003c39f4093944e009a048c02712a2085a02dc5990071010e0058027804e016c03980db0122003c3188ccd13ae1c1425c804327822efa021c37b0159009e03984b900b60244013952300e601c4318402781b601cc054809321be222442d88870fe6223c3b5882b0dfe016c04886310b420fe401386d70c2a17c436d800f06f649f40678a930cf64f1423889d70772010c19940a9801e01cc25c805b0122036c31880230c7a333401c837d06f604d44eb87b329462dcc267815107f2009c47889fb24a9024e02d8c588123003c06d80730c620244059805b004612e405480cd199a024a066c071019902ce06d807300b6471c1fd855b0122008c05487270972104491d8ca700460db41d68c23209902a637f87051869024606d807300b600e4048807f238e156c63e88391122440c8458c34812301cc06d863100b61c9c054813d027612e405980cd01e654841fc94fb0e52222442d809081e720142b48c6318d64d4c93c8eab0c0a1c846608652819b158496740b3801e01cc66686308153036c02d8073001e2424a7d8631199a276425c80938e52222442d952107f202463ea861480e74dac02dc25700e62d6402d407d801e4282039c00f199a076a036c00f1999016e00d8257182a036c86f8889106629040ed800f0cea49f4974947b0b4e2fcc01c889917cd01364218ae510a500e6079800f007201340608381199a2642026c06d0072168403980010ada49ac2b78207009a036c02d8c3d163201f4670405b81220dd457c805b01b60fdc048806d026600042a694a510760dd43d4807300f606140498151184d024e03680010ada31fa048c06d0072168403980010ada49ac2b78207009a036c5cc8ad917fa01f603d81510e6a372a02dc05b00da478c01c4073807203cc103800f007201b4079807306c62eec50883ce80e701b401c91e301e601b41b18039177645d49df80ff0a95) (q (ReplayFast.packedGroup 6 0x2600d80090192000401b85e70012006cab280c8806f28b4004c12d007a00dc10385a12bb222e40048735006e04b401e80470036115a023c06d040e16840de81152bb20404b758119091a02ec00e819d026a051a01bc12d0bc2081c01b83cd2bb2081c2d081bd03ce046475c804b003a00040238c67033a055cadd4037abb204042d0820727b22384052803711e500f62d080e2803704b42ce8113003602c404295d9040e06f4924977b2baa03d40f2803c810b006c08980b101e1006e089812d0036021407c4009879e02a407f82ab0011021608989090b3a5764103808b037a56ec0b0401b8036044c10380f8803707bc0968113008e024c1b5918b0122006c32e865b0c3e031200dd42f0b3a044c09689092ef61bac3798081039a05bc00d95d925d212340de96752ba9006e00d85ad010905be0e581771baa05bc6fb4177825a06fc0bd82d6812304b4089836b1212063c1a4812d121216740898047012607ac04880d301ce05dc08641eb89ea07ac06341ef825a044c02385e1012507ae30b865c8127167428685ef22325a246334085812604bc04241df827a051a0eec081027a141a0ecc6270372294a06dc44d01b506fe22080da8373110c06d407780ee036a03cc07901b506de22280da80f701ec06d41b58aba036a0d9c43f01b506be2ab80da8357109406d41a98ae617620d0c57309c506762b991168073163401c419b8b1e00e20c8c5910071061e22f8038830b118c01c415d8b8600e20abc5bd0071053626f80388293138401c413d8b2e00e209cc595007104d626c8038823b05ec08e41238ca249e2070c0e114ad005e2878016802300440d7411d80c604e208ac1e51b29038616e811c814f0c840db40978c12278a04ac06d01f101ce3128fdc80d33eec39a8fcc807700ec327810c807700ec32780b08077193c08a402380d2003c011809500760e0404b403b801e02c40c880a68047008c0078467193600ec96c86750d3a01cc526825f287602c40ae407388ce048c07080728247119c0118c9b007606a2039c0230d4e4ac496c807281c34e5c01d40b1897a1a0405880cd128102c649184bb09860294181868100da130c15884bb06d6038490f94ae8037006c058411580362f2a086c01b0f4503e600d851e81e3006c46c40c980362802053c01b150d025e00d8b74812b006c5f540938036307a042c01b15610206269803880bf167c0cd401b80be006a039c67b050e1a84a1d401b803631da02fc01b00bd017607c80c8807f00fc5c582f116d500fe17582ed1971006e00d803f00e6017401f8081010a090c5208c6d0cea29f2040c0ab007e020202ec03f1482021402e87230d35021600d803f00da1b4a02ec05d010a17fc3919099018d021602e8679007e006c08c8a3e80bb17fc09a8723018e00fc2ff87270cba339c34f83ea807f17fca7c8677007e02146108951042e024c09e813512ee0174a4191bf012a0432049c03f010a0c7c4a882170bfe19dca7c80970482491421886f301b63084013936d01e2158403d809300860cf42ed81aa812f06e40ce40958bfe1ab413193d28103006c59e4027804e2adc566806d0c1d009e55b806d08d9006e30480270292006c0c28c6d00e2048a00dc01b012a222442d822d0c2a0fe406d401b812e05240c382570246006c0c2867b0102029c0d08115029a08b484e81568343048c0c38149030a025c00d867b0102029c2d2860900ce05320c3c18514da06142794123824618c403681488247061c0d08123246e02d2091c123012f061404b41a1830e0254444885b030a05240d08eb1045a01b463641a1829206141ba837900da292a0c3d1c70247036c04a8889030a053411695f502460dd49c44185815605220add40f1cc105265a6860914a2041c51641478b1600e208dc8bf0071043600f802105160172083c5a7033503ee33f88e126be45d493382d324b903ce1fb80da815b153c06d40ab8d0e167c0544059890e02a2020c0db046a0fe405584670c12010432c865d0d9601642088dd70159010606d823507f202ac0208059a3163812020c0db046a0fe430a8861103e02ac226854d0002218c3e8827904ee093422482e308ce010402c8609223259cc0e7851119625cdc70540ab81b601ec0ca40a38c5e18e4063406b8da207ec000865c80b3036c20e96a310ba01642244041846a036c1fc861510c2207c304806b2316036c11a83f908ce182405580410cba1b2c36880a3056d01ae23380db083a01ac224805918c61042056d0a719cd01667b9863b00b23faa055c23501b60fe423386090486010405580ad1c0902ae30482350486036c23383f90156010432e86d1082259cc26880f3262621442f2804700f638040d0836e81e70fe42a68107008d02ae11a80db07f21854430881f08ce1824121806b0156381420881dd0cb102ae06d807b008e0106020911308223fd2020c0db0e6a01040ee841080d7036c20e92db215a11241f48ff50cb2195c36884db1fd6378402cc2731fb1010602c8e048067417482c85751f25003e007806b0ade1784a438713028612a42f085e70bda00cc08d80fb020900ce0a187550046546435f400f80d61784a438033001e1b0c08c400f80d617842f687130082521c01984a90156003c991848d03bd02ae470894f1f0100ce03585e1290e1c4c2b6856f0082) (ReplayFast.packedGroup 6 0x7ac128800f0bc217b403c808f054a003403d8ee11ed2372c98e851d214a38c2047c00f031e09440338e2d209a06fc82790a5047e075a03cc0670bda1784007818f04a221740478ee1001a38b47b090531e26413c7db8079022214740c4887c811f044c033404d811e019c00785ed0099023e007818e80cf0bac12396a3055a019c13280ff0bca462cb38819701260b8c04781190a2a0382047c0ff0bca462c15682472ce2023c0cb806704ca0bacb5190391c62083c13a800b060903fe033826505d6091cb518139023203840d5803f0016462c07f835501c500fe01f8ac704120bbc36040e180ce091c07082c88233046481d40e1848e019c13282030dd60bacb5182ad0016462c12180ff2492038455b413980ce099410186eb05d6091cb5182ad05d204e481c82c90016462c12180e1030a3fda09cc2eb048e5a8c832906304061bac15681770a2604e42d68f650bd64e6401c42658da20832033c2ad23160bac134824704ca5a8c07f828f00161b4410186eb097a0d54208927900ce063ca3b82da851f0bac12396a301fe195c3e18617051e0bac12396a301fe195ca5e8cd10c3e1f0c15b426985d60ab4134964d21fd0ba6045924901fd0b7e87981631e1503fe16f80fe823306cc0dc90372232388a070c23904ca51dc9ff80e105d200ac08c8b49071a2e0a175c23b04050b8ead48dbb1ff1061eb2681872b0505de1328176827316a42d681390bdd0b7e16f8e31036e415a16fc1b3037238ba168c2d105350b7616e82df017e06fc16142df836606dc71442dd9c4e410c0dc904485b70ad408c42d78676028a115c06100e905d630f81748293002403280f3045504d611a838e800300040a44123800204d2077c00101dd0256091809483c7078c04a415b8002056a01fc001007d0136000804c817f02fc04a4117822e025216ac00114690b3e00092e48593000458042c780024ef2162c00128210b0e82480948583000455e415f8002057a140c2810129030e00080c2841f000410741c1812a00040e0400f801e025215fc00112290af677680948577000476242b980022d9215ac00115c90ace00083108257000409542b190ae0252156ceaf01290aae6ce8094855300043ea42a780022402152c001068d0a8e73780948543000447b429f80024daa14dc00116990a6600092be852f0004aaf4295aa860252149d14f01290a4600091b0851f00047ba428980023992142c0011ce109fe47a809484fb000431f400d8002003213dc001242109e6000857c84db0004b2c426b8002494a132d0c30129097e00093b284bb0004ac94259aac2025212bcca1012909569ef809484a700049ad4251a57a0252123d405012909162b6809484831ccc04a423f8e62025211ec719012908ee38a809484730004978423780022a02117c001194908ae0008ca284530004542422780020ec2105c0010415089600089d4844700044ed42218002278210fc001178d08760008bc884330004567421780022f12109c001179908460008cb8841b0004185420980022c12103c7350129080e39b80948403000459841fd80022da20fdc001157107de000898883eb00045b641ef80022d8a0f5c56f0129079e0008a6883cb000457741df800231420e7c00118a9072e0008375159d06f600081ce833b187ca0541098002042206dc1b500ca036a0cac0c10262434c02a418f80020eb2038c061010201c40ee4187844e001a0c2cad702f72c8411b8ac0824f12440aa4113a2de203404a87310c2e049a06bc0e701ae03a4253811280d302542a6873500d237d40df8fb88203005c99c810082ef000462c4171800255aa0b7c001012a0c2c81b8735208903e62d485ad01f10586000900c82af00041b241098c7e4212081c001195100268e38001812a000439a800881f704cc0ca40f58066066a064cff71fea06fc700400980120e0c06480f5028603ec05a8037143a01ec0818dae81f70dd400440f5840e01b407d83cf25f2081c1e785a101e9002604a80010e6a03240848143001203040ab8f1502c201ec8c58dae82c3017c064923882af025406481090286055c00480c100be44642088daf0c9a01ec56e870915ae05760d58f168213017c03685a1021245d407a92f881f7025407d931a82af02542b680008213042404a4113a2be0292064c113012900ce0648032829b193404a414993c20bc450a4147828e052471e81b720e905260d981bf1c7d051e8388e3b037241ba09ac2f3020904667169051037206dc8278709209904567168ff304ea40d2064ce33037e0322086c09504860004185896d14a63b6458080511fde3a5c1af8dfe80c302542d280608167025400796750161027604e80b28203434405240ff9c6a416c0df906281f3061c052c08103bd00d60528191029200d207bc205230d03c67008f4502e23bc2064d0651f2a15d4830404b80963c5205dc13902ba00e2027d04d037e413a00bc017009e03e2038d4470a09013e00b80710219005e2b58017009e0d94889404f809e02ec2b5801716990316202924501ed02ee027810c816702840c840b18bde4f640d440a5829a06140c8409781ce035c06e84b2812b025408640939b963d9c0dc8f64812338e482f81bf20cd021604b89e8809736bc0df8f16808f0dd401bc0b30169006e593843b216e38e4833807b0319)))) (q (q (ReplayFast.packedGroup 6 0x1e03d8db91b5a06d415c4005800e1bcc0018005005a0534121803b041a07fc012833f077a0082012c025007612dc0ff810b000a05340168243041a003c11e8dcd06c2098c03791ab232e0a9a010c00f04a6465c8cc400780060b5c01d802d041a05341218006800b00b4012802f000a12340aa4007877a2ada002c00301fa030c0a682430076083411e80b7000e0b3c105859f003a00841b081e105ae18ec00285430342066a017c0611dce141c20581c1024e52e2012c14d005e009473f949b09aa105402b81c0804b000c01d814d082200b40178205041a00c42f293d1004a0b7416483e500f62ada018c03b050248aa017c03b005500b601d80ab00da00ae14c922a804b06d40d781028047053413f839b09aa4d1c46481c0803714d445a4015840e000a009c1cb03c900460ab8002801b379c7d181b71f3d001e001814306760cf419c831f18ce09f4145805f0286319c6e6853f001e465c51c826f04f5000e007806700061b2c0824003a3160044001812d004e001c32b80130046003400a80e70576006c01584b70049003670e800c80470944add8f2702ce0acc096800d056244ec0c58037038e01ec7118ded1bbe0bc40d280ee802b001c001802301a600541468003025a019c2f684c51dc2078a00ac2b3025a0034158801504863b8407881ff1675009600682b100ce104402a85ed1dc20212011c013001a001c32b8003025a08f409580c70046098c31a834b0056009416291fa8057019c006865704c60ac4a078243281600b414685ed24ba3b84042804c804b009c0a281151eb6009404f809b11da00ac1534025800e000c09680eb01da00942d091ab01ee3b8400a4025800604440ea82cd001a0ac41948ebb031600dc347838b034e002409880ee8047003412a835705c2089a009c00d004e001c32b8251047a18ec31686330036095c66f947705660a44009401b801a08f412880e705aa004e0cc8356800f0034128823d029a17e4003843b01ce06640194007829a0034001802705620944009861f0c36001ca5e8b2700460aec00d4023804e51dc0c38144800f0034009861b0c3e009c2fc814d041a001ca3b4013829a000c09680670a9a17b40098ee1004652f4106820f1c46011c0b7402380ce000c096800d0bda004c77080c1004e0ac41288b2703160634150809105e209b481c401380ce00342f385ed0bc20044001812d05620944add816701ea0394b7595630376022a008c003004e00440a68013005e003411e81412b4a029a009c027000617e4008c00d003a0224720801128ee0964169826a8023003415880671fb6390432b801d011200c4014812d047a098c317863b0022032409285ed04d600e4770805b0109000e013800d04a20094011865702b6000c0098321023e028c4ff401380ce00341588027004600940ad8003084e050c2d0808d0152068c98e880d04a254644bc80130bc217b4091951b008a0abc1638114802709448524003801a0ac4128805d23163bc46d7801304e20aec15991fb0005008e0128027001a0ac41288067029a008ca5e81432d46012c30f812300250096013800d05620944033820d009e01e40a68023007e044ca85802510e21884a3b8683258e099a027c20d001a0ac40338609048601a403d808f04f208d44c18e5900ca40dc7118f0d009e0a8a047cef1011a3802045cb27012100fe10682511e1a5a8c01f815d059101e600682b104a2019c10682bf1e1a0234089931d1c4640dc0df90a5207101a6106801480b70d4c024807d2881015601c80c8809b00341948f631e2a3ab49968fb8807338bc13a90368067003407482d50555008e006921501120354069801f003a099c0b3822706ad00360338245001a019c77485ed1d8e1a9405e80330076015400580232c9e592c0b496631c82000c36286d128ee0ad403480390099015629780548073046c01c805b082100ce128803280d30ad40b8905520a638b47c88f131f6e16bc165811c806700340b4803102d6039c03380bd0d4a4e6403484352cea07240f580bb12a23f6c01940699dd2003202ac439087600c4073816c808f06fc81c4015848601241078fe6801b019c007825103d600340a18055029a011c00a80871086017409a8ef080bb463c66f819d214a012a00ac06703d600340a18055008e3b0c128814d001e005402e949f00d23c54032809880d3003c88c8daf00f60ad202ec15104720e344404015808e019c0f5800d0286003c7898015223e4852023c06700aa07ac128814d001a003c02e9441008e0024060819500ca005488c829480ab0944b51806703d6003403c80550b2601a4128808b002a063482780b90495005603381eb001a050c00780151da2447c167408b80ce07ac006807900aa164c04580b90005022e0459087231e3ebc01582af147101e68c5806703d600340a180691e26003c88f82cf04a2460c21d8f171d863b8404385e11e3614740de406984a25a8c007806703d6003402e814304a23b0c8c58f170bc217b478d8ee10a3a06f4043405d9d7601541c682a101de0fd4004404f80ce022c0f590c9101a054c208400d8b422574006404d809e38b2022c38704a2019c00780692d6a013403d807920724194022805d047216c41104079837e40dc82e849d00b901366e58e371c4638c41dd851d0471003602680670346) (q (ReplayFast.packedGroup 6 0x5425e800b04861b44362803b231603940f688b51d52099c00f80952b4e000c0a3800d04f2012409083bb073e465c1c5800516b500368c58f2f001a021c42183bb04460104112402580c217ba00ec011231608f400b813d0102035c00a801d03ba14142f2933102ea040401681910afe014c03680a901c601d40b98487098a4b1c3e1802b04ba056402280251e5e2e048cb96a907164642015c13d01020054282857f03ba0044036823d02ea005c998802b1e5e07dc1c08086805b04f40408015191e141404e823d07be11cc92280cb00e100ae040813d002a14142bf806d00ea09e200ec13d0102005428280a507be01d4054847d00e1006e0088005802a1a2c31187410d12001400d801d001619d48c58243053a00ac4218087009200b40278e07049a4ffc01981ab036609dc33687cd05ce29d4502402d848600b400a81b703724004132896d005e4ffc067866f04b611cc03884108057188c00287410d16006c00e829d0016090c00a81b5035e00a4015817f030206dc0dc8ef520023e84011864480571a2c00287410036007400581b5035e00a4311829d0486462c00a804f006200cc7018f2f0e8617947054029805600a40bd801700fd00ae028801713062c6a00ec6230d121b0410686572c2a3ad433b85f91fda4ffc9bc801d00f606d40d7802b0012005c164402ba8e2383a00ec20d0d8200540438995041e08c4001924d03b2013a00dc005002a1a2c31187410d12006c043801d001619d48c5804904863824015829d200900ae00a86230d1218940d581bf1fba400c9ff8033049e49243368ff11d360b9c4c7401d908600541068657132a083c75a86770bf23fb411893790526187c001401b802a1a2c311868900361b0432b807b2c2a3ad433b85f91fda4ffc9bc8e190c4a00fa00dc005002a002c8c582430036007403d8e092d5208c41198bb0803b001455b401b800a002c121918b002a1a4434586930e82006c1c582791c1201ec0fd83810431006e311829d2316005400e807b0035007601f8e3f0c4a00c470c401b8c460a7400582430cea462c00a806300ee006c018802b04be00740399004803b1a2400e90ed05b2094c023801f2b32071409f80d115761d8a00ec01d0c4a00e48c09032803b403c8c090088037005431190751ffe09943129041203e46049ff9030800b188c344834f0d121a4c3458691000a012c00d801d0cf6462c02b90ff002a188c013807b006a392c3128e19006200cc0948e3f05ce0e2c11c4035836a0dcc11c8017001100a656b801715a9007633d918b00ae0a3400a86230a1e06ac0d7804300aa018c03d8077005200748134029802a00c4127907500720e540b2401d851a00543a0821520660a1c368803902ca07141ca822720e9006e344867b0096462c02b90ff051a00b400a80050d221a2c34986230e82006c28781ab035e010c02a806300f601dc02686f1003a03a40738267204e08548198253159a07941b0907523b656ec0b383911e4a3e64087817d025e4e8a00ec6890c461a4c34586910096015c00d81ab002a19ec8c5850f00860154031807b00ee013487f828d035e143c00a87410da200e417a81650fc607140a785b322ee00dc84182832b76059c0d49033005200742ee86690069013633d850f008606bc146802d0e8219b40f286d1007205940e2814f0722094c0cc8f6a808710ec1a880968037012c005801b2556077a00dc05b00ba188c33d86890cd64de487f81290cda015c00a8741002e010c16f804d0106094c785801b0296017c5668bab00f606d406f405b8d12012c02b867b002a188c02d866f27fe017400b82e70106052c015804d00be2b345d5807b036a386472280df0c4a4bfc725405f8be6002409981b5294a161441b883b10be1ea4308818303ca2bcc0f9807d1439016e87f866900b601760de8bac80af015c05a405b8de21bbc0e980a1001619ec016801505ce150464a8163095a0bf202bc74106ea021a025c68b00962ed41b9821c80971a2c1bd804a80ab06ac0d78e4a809f37ec3128e06809b0194004404b86ea073a023c2d9052d000e16e8002808b0b5c00140438086000a01fc117000500e61618002806f0af40014033868a000a018c33f000500be19d8002805b0904001402b8682000a011c22b0002033436586568033465c13d400580060ca40ab40018006055c0018001002e081c0028c11214a00ec2f28521001e00641cd9605004601f49ed82dd02be0b2410781af01f20f9484181bf20f9008e0018001002e00ec1038019073658149c086f3001e001460890a502161794290823b059e04241b082dd10fe18d40af82c9041e06bc07c83e51fbe06fc841401980060014000820700c20162002c0030002081c030810b007617949e8922b03d259d406e8157051205e4300825505ae3e6c0e0850d00464fe2000c00300760534002820702164f44290806b08220b74016922b094607a42f2802b0012000c0ab800f0076081c00c8001036a01b410740018006391403d82730002408c19f8fde8033000c0ab8329001e210c0b881b520ee3f7c83d907f067e0d048118019191900b62da814905e21d6c66e80f319d500ae01d802b000b041c0024019815a41dc00c907c804b043442140058006167c0ab85e50a42081c1428143000a27c2010c38103ed001601680051459) (ReplayFast.packedGroup 4 0x20e43f883270dba01942784011829a0b02006c29b001a01b481f400d8006003400b8217001608741068009018206d41688010802f000c10c800900ca0034154861510c2207c060807b01b500360078003042600640058219029a087c00d80150d0a005c00485f901823fb403d81b5001a09b472940198006006200bc003002e006610b80c10432002400a806500f606d433d81ad01060d5472240178432002c10e814d043e003c35c80030c46030400b801b05da0bc41008009002a19ec0d6807b036a020c7298c4d0952064a00bcc1d05e2084a008c20104320bb4006c07b017d00160019143026606c2001c00f10fe005403080030a0a005c42e850700460074008918b047a13941329249249a001409d800d001600ec3628025094e06a40f69737097a039493c815904ce006476c81d9033e00a40278e0c8033210c00c8b80801b00540308505002e008c059801500c21414647823d002e5af432b80c501b202c2002c23d00b20742001c01500c2004400180010bca042c00282cf04fa0a1445a8267003e07c406680e30f850016001800103b60a6a001c16100220054030801d000617bc26b8061002e129c0d481ed2e6e02cc06c88b505ca098410d8f7b0cad000e008823d002e1bcc0e684d7002a00744fe80252e6e000c25381a88007))) (q (ReplayFast.packedGroup 3 0x1aec3449144800f003c000c003053e0024002800d000e08441178015004e00041c18137045204b42d093d90702070c26280af03e9001e006803d000e0e0c11b400780060a7c004800d054204dc0094005801a005c00380050015003e35c865680170dd40ef4005800a52f40b0400786f60032002c00d000a003c44d4005956e00341bd801d0032006c00680050006002c00a820d0c46003400f822d046207dc0da807b2316001c7298a532a16560a00fc00d0042000c0058015041a06d403d918b000e3824a85933d2836092200ec017001a0e040fe401980064df200bc0030012003407d800d004e08d4a19886110c6) (q (ReplayFast.packedGroup 2 0xdec000829b00fa00341c1837503cd0006001829f0012003400086b900ca10440138235000e08341218feb05da01040f7400780060a7c0048065001a009c11a861510c220e4003800b289207e2005c003001a00240998224800f000c14f8001001201940068007004e08d430a8861105e11ac2278a7510ee) (ReplayFast.packedGroup 0 0x28011001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36935 : (runProg 6 (evenMask 217) (s36935,get4 s36935 0) p36935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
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
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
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
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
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
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h84 h90 h93 h100 h104 h112 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s36935 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3609,Z7539,(R u1 Z4 1)⟩,⟨(R u112 Z794 112),(R Z4866 u76 76),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨Z1735,(R Z5385 u90 90),Z1735,Z1735⟩,⟨(R u121 Z2547 121),(R Z6796 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z164,Z3835,Z7819,Z164⟩,⟨(R Z1046 u53 53),Z4980,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1959,(R Z5554 u93 93),Z1959,Z1959⟩,⟨(R u126 Z2813 126),Z6919,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4200 u93 93),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1222,(R Z5118 u84 84),Z1222,Z1222⟩,⟨Z2177,(R Z5990 u28 28),Z2177,Z2177⟩,⟨(R u57 Z3020 57),Z7099,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z564,(R (R Z4765 u76 76) u84 84),Z564,Z564⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5282,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2330,Z6670,Z2330,Z2330⟩,⟨Z3373,Z7299,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3661,Z7605,(R u65 Z23 65)⟩,⟨(R u65 Z847 65),(R Z4910 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1770,(R (R Z5419 u93 93) u100 100),Z1770,Z1770⟩,⟨Z2611,Z6825,Z2611,Z2611⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3884,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1108,Z5016,Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R Z5597 u100 100),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2855 117),(R Z6972 u28 28),(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4291 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R Z5159 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2210,Z6202,Z2210,Z2210⟩,⟨(R u121 Z3058 121),Z7148,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4788 u76 76) u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1586,(R Z5325 u90 90),Z1586,Z1586⟩,⟨(R u126 (R u112 Z2390 112) 126),Z6731,(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,⟨Z3425,Z7404,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3725,Z7701,(R u1 Z40 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z4935,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1822,Z5478,Z1822,Z1822⟩,⟨Z2656,Z6856,Z2656,Z2656⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4003 u76 76) u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1139 7),(R Z5064 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2072 104),(R Z5663 u100 100),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u116 Z2905 116),Z7042,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4403 u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1373,(R Z5205 u90 90),Z1373,Z1373⟩,⟨Z2236,Z6406,Z2236,Z2236⟩,⟨Z3211,Z7203,Z3211,Z3211⟩⟩,⟨⟨(R Z703 u94 94),(R (R Z4815 u76 76) u93 93),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1638,(R Z5343 u90 90),Z1638,Z1638⟩,⟨(R u112 Z2430 112),Z6749,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3498,Z7454,Z3498,Z3498⟩⟩⟩,⟨⟨⟨Z88,Z3782,(R Z7748 u28 28),Z88⟩,⟨Z958,Z4956,Z958,Z958⟩,⟨(R u117 Z1909 117),(R (R Z5524 u93 93) u100 100),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2749 117),Z6890,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4068 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R (R Z5087 u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),Z5753,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2949 121),(R Z7072 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z535,(R Z4740 u76 76),Z535,Z535⟩,⟨Z1393,(R Z5235 u100 100),Z1393,Z1393⟩,⟨Z2262,(R Z6542 u28 28),Z2262,Z2262⟩,⟨Z3321,(R Z7248 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z740 71),(R Z4837 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),(R Z5363 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 (R u104 Z2485 104) 112),Z6771,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,⟨Z3545,Z7503,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3620,Z7574,(R u1 Z9 1)⟩,⟨(R u112 Z804 112),(R Z4874 u76 76),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1755,(R Z5392 u90 90),Z1755,Z1755⟩,⟨Z2560,Z6802,Z2560,Z2560⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3859,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u117 Z1056 117),Z4990,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u104 Z1963 104),(R Z5563 u93 93),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z2825,Z6928,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z368 71),(R Z4256 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1229 u84 84),(R (R Z5127 u84 84) u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2186,Z6014,Z2186,Z2186⟩,⟨(R u57 Z3030 57),Z7107,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z609,(R Z4771 u76 76),Z609,Z609⟩,⟨Z1554,Z5302,Z1554,Z1554⟩,⟨Z2339,Z6713,Z2339,Z2339⟩,⟨Z3380,Z7308,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,(R Z7633 u28 28),(R u65 Z28 65)⟩,⟨(R u65 Z854 65),(R Z4915 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1788,(R Z5425 u93 93),Z1788,Z1788⟩,⟨(R Z2637 u52 52),Z6832,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z270,Z3939,Z270,Z270⟩,⟨Z1115,Z5023,Z1115,Z1115⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5608,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R u117 Z2862 117),Z6985,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4306 u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,(R Z5182 u84 84),Z1341,Z1341⟩,⟨Z2220,Z6266,Z2220,Z2220⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7160,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z4793 u76 76) u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1598,(R (R Z5329 u90 90) u93 93),Z1598,Z1598⟩,⟨Z2401,Z6735,Z2401,Z2401⟩,⟨Z3439,Z7415,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,Z7714,(R u1 Z44 1)⟩,⟨(R Z915 u90 90),(R (R Z4940 u90 90) u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1841 u40 40) u52 52),(R Z5510 u93 93),(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨Z2665,Z6862,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z315 7),(R Z4014 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R Z5072 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2086 57),(R Z5671 u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u104 Z2914 104),Z7046,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4415 u93 93),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1377,Z5213,Z1377,Z1377⟩,⟨Z2240,Z6434,Z2240,Z2240⟩,⟨(R (R Z3234 u61 61) u64 64),Z7208,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4820 u76 76) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5349 u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u112 Z2434 112),Z6753,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3505,Z7465,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3787,(R Z7755 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z967 u84 84),(R Z4966 u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,(R (R Z5530 u93 93) u100 100),Z1931,Z1931⟩,⟨(R u117 Z2764 117),Z6894,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4127 u84 84) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1189,(R Z5096 u84 84),Z1189,Z1189⟩,⟨Z2151,Z5766,Z2151,Z2151⟩,⟨(R u121 Z2955 121),Z7079,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4745 u76 76),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5241,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u112 Z2269 112),Z6570,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3328,(R Z7254 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4843 u76 76) u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),(R Z5368 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u112 Z2493 112),Z6780,(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3550,Z7513,Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R Z7588 u28 28),(R u1 Z15 1)⟩,⟨(R u1 Z817 1),(R Z4896 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1759 u100 100),(R Z5405 u90 90),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6808 u28 28),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),Z3863,(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,⟨Z1079,(R Z4996 u100 100),Z1079,Z1079⟩,⟨Z1969,(R Z5579 u93 93),Z1969,Z1969⟩,⟨Z2842,Z6938,Z2842,Z2842⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4266 u90 90) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1233 u84 84),(R Z5138 u84 84),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2194,Z6074,Z2194,Z2194⟩,⟨(R u57 Z3034 57),Z7124,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z623,(R Z4776 u76 76),Z623,Z623⟩,⟨Z1563,(R Z5314 u90 90),Z1563,Z1563⟩,⟨(R Z2346 u125 125),Z6718,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3386,(R Z7353 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3707,Z7656,(R u65 Z32 65)⟩,⟨Z875,(R Z4923 u93 93),Z875,Z875⟩,⟨Z1805,Z5432,Z1805,Z1805⟩,⟨(R u116 Z2644 116),(R Z6841 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z289,(R (R Z3978 u76 76) u84 84),Z289,Z289⟩,⟨(R Z1124 u94 94),Z5056,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2021 71),Z5622,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u117 Z2866 117),(R Z6997 u28 28),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z453,(R Z4316 u93 93),Z453,Z453⟩,⟨(R Z1362 u28 28),(R Z5195 u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2225,(R Z6310 u28 28),Z2225,Z2225⟩,⟨(R u116 Z3105 116),Z7191,(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨Z679,(R (R Z4798 u76 76) u90 90),Z679,Z679⟩,⟨(R Z1603 u93 93),(R (R Z5334 u90 90) u93 93),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2418,Z6739,Z2418,Z2418⟩,⟨Z3446,Z7436,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3754,(R Z7737 u28 28),(R u65 Z65 65)⟩,⟨Z926,(R Z4944 u90 90),Z926,Z926⟩,⟨Z1873,(R Z5515 u93 93),Z1873,Z1873⟩,⟨(R u116 Z2703 116),Z6878,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4026 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2112 121),(R Z5682 u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u116 (R u104 Z2923 104) 116),Z7055,(R u116 (R u104 Z2923 104) 116),(R u116 (R u104 Z2923 104) 116)⟩⟩,⟨⟨Z503,Z4554,Z503,Z503⟩,⟨Z1384,(R Z5224 u93 93),Z1384,Z1384⟩,⟨Z2245,Z6490,Z2245,Z2245⟩,⟨(R (R Z3258 u125 125) u128 128),Z7219,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4825 u76 76) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,(R (R Z5353 u90 90) u100 100),Z1659,Z1659⟩,⟨Z2441,Z6757,Z2441,Z2441⟩,⟨Z3515,Z7485,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3823,Z7772,(R u71 (R u65 Z127 65) 71)⟩,⟨Z973,(R Z4970 u93 93),Z973,Z973⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5537 u93 93),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6900,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4136 u84 84) u93 93),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1200,(R (R (R Z5103 u84 84) u93 93) u100 100),Z1200,Z1200⟩,⟨(R (R Z2161 u46 46) u58 58),Z5795,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),(R Z7085 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z548,(R Z4750 u76 76),Z548,Z548⟩,⟨Z1461,(R Z5248 u100 100),Z1461,Z1461⟩,⟨(R (R Z2292 u76 76) u100 100),Z6614,(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3341,Z7268,Z3341,Z3341⟩⟩,⟨⟨Z761,(R Z4853 u76 76),Z761,Z761⟩,⟨Z1712,(R Z5374 u90 90),Z1712,Z1712⟩,⟨Z2507,Z6785,Z2507,Z2507⟩,⟨Z3570,Z7518,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R Z7593 u28 28),(R u65 Z19 65)⟩,⟨(R u1 Z827 1),(R (R Z4905 u84 84) u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1763,(R Z5411 u90 90),Z1763,Z1763⟩,⟨(R u116 Z2590 116),Z6814,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3875,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1099 u54 54),Z5006,(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u7 Z1992 7),(R Z5589 u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2851 u53 53),(R Z6949 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4275 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1242 57),(R Z5149 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2202,Z6142,Z2202,Z2202⟩,⟨(R u121 Z3048 121),(R Z7133 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4784 u76 76) u90 90),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1578,(R Z5319 u90 90),Z1578,Z1578⟩,⟨(R u126 Z2382 126),Z6723,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3413,Z7379,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3713,(R Z7690 u28 28),(R u1 Z36 1)⟩,⟨Z885,Z4927,Z885,Z885⟩,⟨(R Z1815 u100 100),(R Z5453 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u116 Z2648 116),(R Z6847 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z295,(R Z3990 u76 76),Z295,Z295⟩,⟨Z1129,(R Z5060 u84 84),Z1129,Z1129⟩,⟨(R u104 Z2059 104),Z5644,(R u104 Z2059 104),(R u104 Z2059 104)⟩,⟨Z2878,Z7019,Z2878,Z2878⟩⟩,⟨⟨Z462,(R Z4379 u93 93),Z462,Z462⟩,⟨Z1368,(R Z5199 u90 90),Z1368,Z1368⟩,⟨Z2232,Z6338,Z2232,Z2232⟩,⟨(R u126 Z3204 126),Z7195,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z693,(R Z4803 u76 76),Z693,Z693⟩,⟨(R u30 Z1608 30),(R (R Z5339 u90 90) u93 93),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R Z2426 u48 48),Z6744,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3471,(R Z7445 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3775,(R Z7742 u28 28),(R u65 Z69 65)⟩,⟨Z942,(R Z4950 u90 90),Z942,Z942⟩,⟨(R Z1897 u53 53),(R Z5520 u93 93),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6886,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4046 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R (R Z5080 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2121 121),Z5716,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2945 57),Z7064,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z518,(R Z4736 u76 76),Z518,Z518⟩,⟨Z1389,(R Z5229 u93 93),Z1389,Z1389⟩,⟨Z2252,Z6518,Z2252,Z2252⟩,⟨(R Z3263 u125 125),Z7234,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4829 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1674 1),(R (R Z5358 u90 90) u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2453,Z6765,Z2453,Z2453⟩,⟨Z3524,Z7493,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z160,Z3828,Z7800,Z160⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4976 u93 93),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u104 Z1954 104),(R Z5548 u93 93),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6909,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4170 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1207,(R (R Z5107 u84 84) u93 93),Z1207,Z1207⟩,⟨Z2169,Z5966,Z2169,Z2169⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7092,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z555,(R (R Z4755 u76 76) u84 84),Z555,Z555⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5274,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6642,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3355,Z7275,Z3355,Z3355⟩⟩,⟨⟨(R Z782 u48 48),(R Z4860 u76 76),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1724,(R Z5380 u90 90),Z1724,Z1724⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6792,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3577,(R Z7527 u28 28),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,Z7542,(R u1 Z5 1)⟩,⟨Z798,(R Z4867 u76 76),Z798,Z798⟩,⟨Z1736,(R Z5388 u90 90),Z1736,Z1736⟩,⟨(R u121 Z2548 121),Z6797,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z165,Z3840,Z7827,Z165⟩,⟨(R Z1047 u53 53),Z4981,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1960,(R Z5557 u93 93),Z1960,Z1960⟩,⟨(R u126 Z2815 126),(R Z6922 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z365 71),Z4204,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1223,(R Z5121 u84 84),Z1223,Z1223⟩,⟨Z2180,Z5998,Z2180,Z2180⟩,⟨(R u57 Z3021 57),Z7100,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4766 u76 76) u84 84),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5284,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2332,Z6690,Z2332,Z2332⟩,⟨Z3375,Z7300,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3663,Z7608,(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R Z4911 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1771,(R Z5420 u93 93),Z1771,Z1771⟩,⟨Z2613,(R Z6829 u28 28),Z2613,Z2613⟩⟩,⟨⟨Z247,(R Z3895 u76 76),Z247,Z247⟩,⟨Z1109,Z5018,Z1109,Z1109⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5602,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z2856,Z6978,Z2856,Z2856⟩⟩,⟨⟨(R u65 Z427 65),(R Z4292 u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5162 u84 84),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2212,Z6206,Z2212,Z2212⟩,⟨(R u121 Z3059 121),Z7149,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z652,(R (R Z4789 u76 76) u90 90),Z652,Z652⟩,⟨Z1588,(R Z5326 u90 90),Z1588,Z1588⟩,⟨(R u126 Z2391 126),Z6732,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3427,Z7407,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3727,Z7705,(R u1 Z41 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4937 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1827,Z5480,Z1827,Z1827⟩,⟨Z2657,Z6857,Z2657,Z2657⟩⟩,⟨⟨(R u7 Z305 7),(R Z4006 u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1141 7),(R Z5065 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z5664 u100 100),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,⟨(R u104 Z2907 104),(R Z7043 u28 28),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4411 u93 93),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1374,(R Z5206 u90 90),Z1374,Z1374⟩,⟨Z2237,(R Z6410 u28 28),Z2237,Z2237⟩,⟨Z3231,Z7204,Z3231,Z3231⟩⟩,⟨⟨(R Z704 u94 94),(R (R Z4816 u76 76) u93 93),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1640,(R Z5344 u90 90),Z1640,Z1640⟩,⟨(R u112 Z2431 112),Z6750,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3500,Z7457,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3783,(R Z7750 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z961,Z4957,Z961,Z961⟩,⟨(R u117 Z1914 117),(R (R Z5526 u93 93) u100 100),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2757 117),(R Z6891 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z329 71),Z4083,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,(R (R Z5088 u84 84) u93 93),Z1182,Z1182⟩,⟨Z2131,Z5756,Z2131,Z2131⟩,⟨(R u121 Z2951 121),Z7074,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z538,(R Z4741 u76 76),Z538,Z538⟩,⟨Z1427,Z5236,Z1427,Z1427⟩,⟨(R Z2264 u48 48),(R Z6554 u28 28),(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3322,(R Z7249 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4838 u76 76) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R Z5364 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u112 Z2487 112),Z6772,(R u112 Z2487 112),(R u112 Z2487 112)⟩,⟨Z3546,Z7505,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3633,(R Z7578 u28 28),(R u1 Z12 1)⟩,⟨(R Z805 u76 76),(R Z4875 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1756,(R Z5394 u90 90),Z1756,Z1756⟩,⟨Z2570,Z6803,Z2570,Z2570⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3860,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1070 u93 93),(R Z4991 u100 100),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u104 Z1965 104),(R Z5564 u93 93),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2830,Z6932,Z2830,Z2830⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z4259 u90 90) u93 93),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1230 u84 84),(R (R Z5128 u84 84) u100 100),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2187,Z6018,Z2187,Z2187⟩,⟨(R u57 Z3031 57),Z7114,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z615,(R (R Z4772 u76 76) u100 100),Z615,Z615⟩,⟨Z1557,Z5304,Z1557,Z1557⟩,⟨(R Z2342 u125 125),Z6715,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3382,Z7309,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3672,Z7639,(R u65 Z29 65)⟩,⟨(R u65 Z856 65),(R Z4920 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1789,(R Z5428 u93 93),Z1789,Z1789⟩,⟨(R u116 Z2640 116),Z6835,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z284,(R Z3974 u76 76),Z284,Z284⟩,⟨Z1118,Z5024,Z1118,Z1118⟩,⟨(R u71 Z2016 71),Z5611,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2863 117),Z6988,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨Z436,(R Z4307 u90 90),Z436,Z436⟩,⟨Z1352,(R Z5191 u84 84),Z1352,Z1352⟩,⟨Z2222,Z6278,Z2222,Z2222⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7167,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z657,(R (R Z4794 u76 76) u90 90),Z657,Z657⟩,⟨(R Z1600 u93 93),(R (R Z5330 u90 90) u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2412,Z6736,Z2412,Z2412⟩,⟨Z3441,Z7416,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,Z7715,(R u65 Z62 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4941 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1843 u40 40) u52 52),(R Z5511 u93 93),(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u116 Z2693 116),Z6865,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4018 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R (R Z5073 u84 84) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),(R Z5672 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u116 (R u104 Z2916 104) 116),Z7049,(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩⟩,⟨⟨Z493,(R Z4419 u93 93),Z493,Z493⟩,⟨Z1378,Z5216,Z1378,Z1378⟩,⟨Z2241,Z6438,Z2241,Z2241⟩,⟨Z3254,Z7211,Z3254,Z3254⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4821 u76 76) u93 93),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5350 u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u112 Z2435 112),(R Z6754 u28 28),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3506,Z7468,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3789,(R Z7763 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z968 u84 84),(R (R Z4967 u93 93) u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5531 u93 93) u100 100),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6895,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4128 u84 84) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1193,(R Z5097 u84 84),Z1193,Z1193⟩,⟨(R (R Z2157 u46 46) u58 58),Z5776,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z7082,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4746 u76 76),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5242,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2271,Z6586,Z2271,Z2271⟩,⟨Z3335,Z7258,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4847 u76 76) u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R Z5371 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 (R u104 Z2495 104) 112),Z6782,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,⟨Z3564,Z7514,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R Z7589 u28 28),(R u1 Z16 1)⟩,⟨(R u1 Z821 1),(R Z4897 u76 76),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1760 u100 100),(R Z5406 u90 90),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6809,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3864,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,(R Z4997 u100 100),Z1082,Z1082⟩,⟨Z1975,(R Z5585 u93 93),Z1975,Z1975⟩,⟨Z2843,Z6939,Z2843,Z2843⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4267 u90 90) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1234 u84 84),(R Z5142 u84 84),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2196,Z6090,Z2196,Z2196⟩,⟨(R u121 Z3045 121),(R Z7128 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z625,(R Z4778 u76 76),Z625,Z625⟩,⟨Z1566,(R (R Z5315 u90 90) u100 100),Z1566,Z1566⟩,⟨(R Z2347 u125 125),Z6719,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3388,(R Z7354 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3708,Z7669,(R u65 Z33 65)⟩,⟨Z877,Z4924,Z877,Z877⟩,⟨Z1808,Z5434,Z1808,Z1808⟩,⟨(R u116 Z2645 116),(R Z6842 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z290,(R (R Z3979 u76 76) u84 84),Z290,Z290⟩,⟨(R Z1126 u94 94),(R (R Z5057 u84 84) u90 90),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2022 71),Z5624,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2868,Z7009,Z2868,Z2868⟩⟩,⟨⟨Z456,(R Z4371 u93 93),Z456,Z456⟩,⟨(R Z1363 u28 28),(R (R Z5196 u90 90) u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2226,Z6318,Z2226,Z2226⟩,⟨(R u116 Z3106 116),(R Z7192 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z680,(R (R Z4799 u76 76) u93 93),Z680,Z680⟩,⟨Z1604,(R (R Z5335 u90 90) u93 93),Z1604,Z1604⟩,⟨Z2420,Z6740,Z2420,Z2420⟩,⟨Z3447,Z7437,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R Z7738 u28 28),(R u65 Z66 65)⟩,⟨Z928,(R Z4946 u90 90),Z928,Z928⟩,⟨Z1893,(R Z5516 u93 93),Z1893,Z1893⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6880,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4030 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R (R Z5077 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),(R Z5696 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2939 57),(R Z7058 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z514,Z4619,Z514,Z514⟩,⟨Z1385,(R Z5225 u93 93),Z1385,Z1385⟩,⟨Z2246,(R Z6494 u28 28),Z2246,Z2246⟩,⟨(R (R Z3259 u125 125) u128 128),Z7220,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4826 u76 76) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),(R (R Z5354 u90 90) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2443,Z6760,Z2443,Z2443⟩,⟨Z3517,Z7489,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3824,Z7773,Z141⟩,⟨Z976,(R Z4971 u93 93),Z976,Z976⟩,⟨(R u104 Z1951 104),(R Z5541 u93 93),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R (R u117 Z2771 117) u125 125),Z6903,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4142 u84 84) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1203,(R (R Z5104 u84 84) u93 93),Z1203,Z1203⟩,⟨(R (R Z2162 u46 46) u58 58),Z5954,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2963 121),Z7086,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z550,(R (R Z4751 u76 76) u84 84),Z550,Z550⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5249 u100 100),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2295,Z6618,Z2295,Z2295⟩,⟨Z3351,Z7269,Z3351,Z3351⟩⟩,⟨⟨Z770,(R Z4857 u76 76),Z770,Z770⟩,⟨Z1713,(R Z5376 u90 90),Z1713,Z1713⟩,⟨(R u57 Z2509 57),Z6786,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3572,(R Z7522 u28 28),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3653,(R Z7594 u28 28),(R u65 Z20 65)⟩,⟨(R u65 Z840 65),(R Z4906 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1764 u100 100),(R Z5415 u90 90),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u116 Z2598 116),Z6817,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3880,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1103,Z5012,Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R Z5592 u100 100),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2852 117),Z6955,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4276 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1248 57),(R Z5151 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2204,Z6174,Z2204,Z2204⟩,⟨(R u121 Z3055 121),(R Z7134 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z647,(R (R (R Z4785 u76 76) u90 90) u93 93),Z647,Z647⟩,⟨Z1579,(R Z5321 u90 90),Z1579,Z1579⟩,⟨(R u126 Z2384 126),Z6724,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3415,Z7398,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3715,(R Z7693 u28 28),(R u1 Z37 1)⟩,⟨Z887,Z4928,Z887,Z887⟩,⟨(R Z1816 u100 100),Z5463,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u116 Z2649 116),Z6848,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z296,(R (R Z3996 u76 76) u93 93),Z296,Z296⟩,⟨(R u7 Z1132 7),(R (R Z5061 u84 84) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u112 (R u104 Z2064 104) 112),Z5651,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z7038,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z473,(R Z4383 u93 93),Z473,Z473⟩,⟨Z1369,(R Z5200 u90 90),Z1369,Z1369⟩,⟨Z2233,(R Z6362 u28 28),Z2233,Z2233⟩,⟨(R u126 Z3205 126),Z7198,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4812 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1614,(R (R Z5340 u90 90) u100 100),Z1614,Z1614⟩,⟨Z2427,Z6745,Z2427,Z2427⟩,⟨Z3472,(R Z7446 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3776,(R Z7744 u28 28),(R u65 Z70 65)⟩,⟨Z943,(R Z4951 u90 90),Z943,Z943⟩,⟨Z1899,(R (R Z5521 u93 93) u100 100),Z1899,Z1899⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z6887,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4059 u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R (R Z5082 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),Z5720,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2946 57),Z7065,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z519,(R (R Z4737 u76 76) u93 93),Z519,Z519⟩,⟨Z1390,(R Z5230 u93 93),Z1390,Z1390⟩,⟨Z2256,Z6522,Z2256,Z2256⟩,⟨Z3317,(R Z7238 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z733 71),(R Z4832 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1675 1),(R (R Z5360 u90 90) u100 100),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u112 Z2481 112),Z6766,(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3525,Z7494,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z161,Z3829,Z7804,Z161⟩,⟨Z1023,(R Z4977 u93 93),Z1023,Z1023⟩,⟨Z1955,(R Z5549 u93 93),Z1955,Z1955⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6910,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4191 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1210,(R (R Z5112 u84 84) u93 93),Z1210,Z1210⟩,⟨Z2171,Z5970,Z2171,Z2171⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7096,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z557,(R (R (R Z4756 u76 76) u84 84) u100 100),Z557,Z557⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5275,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6650,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3357,Z7293,Z3357,Z3357⟩⟩,⟨⟨(R Z783 u48 48),(R Z4862 u76 76),(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1726,(R Z5381 u90 90),Z1726,Z1726⟩,⟨(R u121 Z2541 121),Z6793,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3579,(R Z7530 u28 28),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3611,Z7548,(R u1 Z6 1)⟩,⟨(R u112 Z799 112),(R Z4870 u76 76),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨Z1743,(R Z5389 u90 90),Z1743,Z1743⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6798,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z166,Z3854,Z7829,Z166⟩,⟨(R Z1049 u53 53),Z4988,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u104 Z1961 104),(R Z5558 u93 93),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u126 Z2816 126),Z6924,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4252,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1224,(R Z5122 u84 84),Z1224,Z1224⟩,⟨Z2183,Z6002,Z2183,Z2183⟩,⟨(R u57 Z3022 57),Z7103,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z570 u28 28),(R (R Z4768 u76 76) u90 90),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5289,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2334,Z6698,Z2334,Z2334⟩,⟨Z3376,Z7303,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3665,Z7609,(R u65 Z26 65)⟩,⟨(R u65 Z851 65),(R Z4912 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1773,(R Z5422 u93 93),Z1773,Z1773⟩,⟨Z2632,Z6830,Z2632,Z2632⟩⟩,⟨⟨Z268,Z3898,Z268,Z268⟩,⟨Z1112,Z5019,Z1112,Z1112⟩,⟨(R u104 (R u71 Z2010 71) 104),Z5605,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z2859,(R Z6982 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z428 65),(R Z4295 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u30 Z1305 30),(R Z5178 u84 84),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2217,Z6218,Z2217,Z2217⟩,⟨(R u121 Z3060 121),Z7154,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z653,(R (R Z4790 u76 76) u90 90),Z653,Z653⟩,⟨Z1589,(R (R Z5327 u90 90) u93 93),Z1589,Z1589⟩,⟨(R u126 Z2393 126),Z6733,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3428,Z7412,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3729,Z7708,(R u1 Z42 1)⟩,⟨(R Z913 u84 84),(R (R Z4938 u90 90) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1833,Z5496,Z1833,Z1833⟩,⟨Z2658,Z6859,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z306 7),(R Z4010 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1143 7),(R Z5067 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R Z2079 u100 100) 104),(R Z5669 u100 100),(R u104 (R Z2079 u100 100) 104),(R u104 (R Z2079 u100 100) 104)⟩,⟨(R u116 (R u104 Z2910 104) 116),Z7044,(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4412 u93 93),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1375,(R Z5207 u90 90),Z1375,Z1375⟩,⟨Z2238,Z6418,Z2238,Z2238⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7205 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z705,(R (R Z4817 u76 76) u93 93),Z705,Z705⟩,⟨Z1649,(R Z5346 u90 90),Z1649,Z1649⟩,⟨(R u112 Z2432 112),Z6751,(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3501,Z7461,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3784,(R Z7751 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z964 u84 84),Z4960,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1919,(R (R Z5527 u93 93) u100 100),Z1919,Z1919⟩,⟨(R u117 Z2758 117),Z6892,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z330 71),Z4084,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1183,(R Z5089 u84 84),Z1183,Z1183⟩,⟨Z2136,Z5759,Z2136,Z2136⟩,⟨(R u121 Z2952 121),Z7075,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4742 u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5237,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2266,(R Z6558 u28 28),Z2266,Z2266⟩,⟨Z3325,(R Z7250 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4839 u76 76) u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),(R Z5365 u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 (R u104 Z2489 104) 112),Z6775,(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩,⟨Z3547,Z7508,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3641,Z7581,(R u1 Z13 1)⟩,⟨Z811,(R Z4892 u76 76),Z811,Z811⟩,⟨Z1757,(R Z5395 u90 90),Z1757,Z1757⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6805,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z3861,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨Z1076,(R Z4992 u100 100),Z1076,Z1076⟩,⟨(R u104 Z1966 104),(R Z5575 u93 93),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2832,Z6933,Z2832,Z2832⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R Z4260 u90 90) u93 93),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R Z1231 u84 84),(R (R Z5132 u84 84) u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2188,Z6026,Z2188,Z2188⟩,⟨(R u57 Z3032 57),(R Z7118 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z620,(R Z4774 u76 76),Z620,Z620⟩,⟨Z1560,Z5311,Z1560,Z1560⟩,⟨(R Z2344 u125 125),Z6716,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3384,(R Z7322 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R Z7644 u28 28),(R u65 Z30 65)⟩,⟨Z864,(R Z4921 u90 90),Z864,Z864⟩,⟨Z1790,(R Z5429 u93 93),Z1790,Z1790⟩,⟨(R u116 Z2642 116),(R Z6839 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z285,(R Z3975 u76 76),Z285,Z285⟩,⟨Z1121,Z5027,Z1121,Z1121⟩,⟨(R u71 Z2018 71),Z5614,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2864 117),(R Z6993 u28 28),(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨Z440,(R Z4311 u90 90),Z440,Z440⟩,⟨Z1358,(R Z5193 u90 90),Z1358,Z1358⟩,⟨Z2223,Z6298,Z2223,Z2223⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7184,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z663,(R (R Z4796 u76 76) u90 90),Z663,Z663⟩,⟨(R Z1601 u93 93),(R (R Z5331 u90 90) u93 93),(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2413,Z6737,Z2413,Z2413⟩,⟨Z3443,Z7419,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3750,(R Z7733 u28 28),(R u65 Z63 65)⟩,⟨Z917,(R Z4942 u90 90),Z917,Z917⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5512 u93 93),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u116 Z2694 116),Z6866,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4019 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5074 u84 84) u90 90) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2093 57),(R Z5678 u100 100),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u116 Z2917 116),Z7050,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z499,(R Z4473 u100 100),Z499,Z499⟩,⟨Z1379,(R Z5222 u93 93),Z1379,Z1379⟩,⟨Z2242,Z6446,Z2242,Z2242⟩,⟨Z3255,Z7216,Z3255,Z3255⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4823 u76 76) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5351 u90 90),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u112 Z2437 112),Z6755,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3509,Z7470,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3792,(R Z7765 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,(R Z4968 u93 93),Z969,Z969⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5532 u93 93),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6897,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z334,(R Z4131 u84 84),Z334,Z334⟩,⟨Z1195,(R Z5101 u84 84),Z1195,Z1195⟩,⟨(R (R Z2159 u46 46) u58 58),Z5777,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),Z7083,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z545,(R Z4748 u76 76),Z545,Z545⟩,⟨(R (R Z1445 u76 76) u84 84),Z5244,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u112 Z2274 112),Z6602,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3337,Z7261,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4848 u76 76) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R Z5372 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u112 (R u104 Z2498 104) 112),(R Z6783 u28 28),(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,⟨Z3568,Z7515,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,(R Z7590 u28 28),(R u1 Z17 1)⟩,⟨(R u1 Z823 1),(R Z4902 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1761 u100 100),(R Z5407 u90 90),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6810,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3866,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R Z5001 u100 100),Z1088,Z1088⟩,⟨Z1977,(R Z5587 u100 100),Z1977,Z1977⟩,⟨(R Z2848 u53 53),Z6942,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4268 u90 90) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1235,(R Z5143 u84 84),Z1235,Z1235⟩,⟨Z2198,(R Z6130 u28 28),Z2198,Z2198⟩,⟨(R u121 Z3046 121),(R Z7129 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z629,(R Z4781 u76 76),Z629,Z629⟩,⟨Z1569,(R Z5317 u90 90),Z1569,Z1569⟩,⟨(R u126 (R u112 Z2377 112) 126),Z6720,(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,⟨Z3390,(R Z7355 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R Z7688 u28 28),(R u65 Z34 65)⟩,⟨Z879,(R Z4925 u100 100),Z879,Z879⟩,⟨(R Z1813 u100 100),Z5442,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u116 Z2646 116),(R Z6844 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z293,(R Z3982 u76 76),Z293,Z293⟩,⟨(R Z1127 u94 94),(R Z5058 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2023 71),Z5631,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2869,Z7016,Z2869,Z2869⟩⟩,⟨⟨Z459,(R (R Z4374 u93 93) u100 100),Z459,Z459⟩,⟨(R Z1364 u28 28),(R Z5197 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2228,Z6322,Z2228,Z2228⟩,⟨(R u116 Z3117 116),Z7193,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z683,(R Z4800 u76 76),Z683,Z683⟩,⟨(R Z1605 u93 93),(R (R Z5337 u90 90) u93 93),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R Z2423 u48 48),Z6741,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3469,Z7440,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3757,(R Z7740 u28 28),(R u65 Z67 65)⟩,⟨Z938,(R Z4947 u90 90),Z938,Z938⟩,⟨(R Z1894 u53 53),(R Z5518 u93 93),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6884,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4038 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R (R Z5078 u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),Z5714,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2940 57),Z7060,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z515,(R Z4734 u76 76),Z515,Z515⟩,⟨Z1386,(R Z5226 u93 93),Z1386,Z1386⟩,⟨Z2250,Z6502,Z2250,Z2250⟩,⟨(R (R Z3260 u125 125) u128 128),Z7223,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4827 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R (R Z5355 u90 90) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2444,Z6761,Z2444,Z2444⟩,⟨Z3519,(R Z7491 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z158,Z3825,Z7778,Z158⟩,⟨Z982,(R Z4973 u93 93),Z982,Z982⟩,⟨(R u104 Z1952 104),(R Z5542 u93 93),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6905,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4144 u84 84) u100 100),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1205,(R (R Z5105 u84 84) u93 93),Z1205,Z1205⟩,⟨Z2164,Z5958,Z2164,Z2164⟩,⟨(R (R u121 Z2964 121) u125 125),Z7088,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z551,(R (R (R Z4752 u76 76) u84 84) u90 90),Z551,Z551⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5266,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2310,Z6626,Z2310,Z2310⟩,⟨Z3352,Z7272,Z3352,Z3352⟩⟩,⟨⟨Z779,(R Z4858 u76 76),Z779,Z779⟩,⟨Z1714,(R Z5377 u90 90),Z1714,Z1714⟩,⟨(R u57 Z2522 57),Z6789,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3574,(R Z7523 u28 28),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3656,(R Z7596 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z843 65),(R (R Z4907 u84 84) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1765,(R Z5416 u90 90),Z1765,Z1765⟩,⟨(R u116 Z2599 116),Z6818,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3881,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1105,Z5013,Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R Z5593 u100 100),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2853 117),(R Z6961 u28 28),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4278 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1253 57),(R Z5155 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2207,Z6190,Z2207,Z2207⟩,⟨(R u121 Z3056 121),Z7141,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z4786 u76 76) u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1584,(R Z5322 u90 90),Z1584,Z1584⟩,⟨(R u126 (R u112 Z2386 112) 126),Z6727,(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,⟨Z3422,Z7400,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3716,(R Z7696 u28 28),(R u1 Z38 1)⟩,⟨Z897,Z4929,Z897,Z897⟩,⟨Z1817,Z5465,Z1817,Z1817⟩,⟨Z2651,Z6849,Z2651,Z2651⟩⟩,⟨⟨Z297,(R Z3998 u76 76),Z297,Z297⟩,⟨(R u7 Z1135 7),(R Z5062 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u112 (R u104 Z2070 104) 112),(R Z5660 u100 100),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7039,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z484,(R Z4391 u93 93),Z484,Z484⟩,⟨Z1370,(R Z5202 u90 90),Z1370,Z1370⟩,⟨Z2234,Z6370,Z2234,Z2234⟩,⟨(R u126 Z3207 126),Z7201,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z4813 u76 76) u93 93),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u30 Z1620 30),(R Z5341 u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u112 Z2428 112),Z6747,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3489,(R Z7449 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3778,(R Z7745 u28 28),(R u65 Z71 65)⟩,⟨Z954,(R Z4952 u93 93),Z954,Z954⟩,⟨(R u117 Z1900 117),(R (R Z5522 u93 93) u100 100),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z6888,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4060 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R (R Z5083 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),Z5740,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2947 57),Z7068,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z531,(R Z4738 u76 76),Z531,Z531⟩,⟨Z1391,(R Z5233 u93 93),Z1391,Z1391⟩,⟨Z2257,Z6530,Z2257,Z2257⟩,⟨Z3318,Z7241,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z736 71),(R Z4835 u76 76),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),(R (R Z5361 u90 90) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 (R u104 Z2482 104) 112),Z6768,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,⟨Z3528,Z7497,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z162,Z3830,Z7812,Z162⟩,⟨Z1025,(R Z4978 u93 93),Z1025,Z1025⟩,⟨Z1956,(R Z5550 u93 93),Z1956,Z1956⟩,⟨(R u126 Z2809 126),Z6913,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4192 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1212,(R (R Z5113 u84 84) u93 93),Z1212,Z1212⟩,⟨Z2173,Z5974,Z2173,Z2173⟩,⟨Z3018,(R Z7097 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z559,(R (R Z4758 u76 76) u84 84),Z559,Z559⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5279,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2323,Z6658,Z2323,Z2323⟩,⟨Z3359,Z7294,Z3359,Z3359⟩⟩,⟨⟨Z787,(R Z4863 u76 76),Z787,Z787⟩,⟨Z1729,(R Z5382 u90 90),Z1729,Z1729⟩,⟨(R u121 Z2542 121),Z6794,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3606,Z7532,Z3606,Z3606⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3613,(R Z7568 u28 28),(R u1 Z7 1)⟩,⟨(R u112 Z800 112),(R Z4871 u76 76),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨Z1746,(R Z5391 u90 90),Z1746,Z1746⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6799,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3858,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u117 Z1053 117),Z4989,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 Z1962 104),(R Z5560 u93 93),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u126 Z2818 126),Z6925,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4255 u90 90),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1228,(R Z5126 u84 84),Z1228,Z1228⟩,⟨Z2185,Z6006,Z2185,Z2185⟩,⟨(R u57 Z3029 57),Z7104,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z599,(R (R Z4770 u76 76) u93 93),Z599,Z599⟩,⟨Z1553,Z5300,Z1553,Z1553⟩,⟨Z2336,Z6706,Z2336,Z2336⟩,⟨Z3378,Z7307,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3668,Z7614,(R u65 Z27 65)⟩,⟨(R u65 Z853 65),(R Z4913 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1787,(R Z5423 u93 93),Z1787,Z1787⟩,⟨(R Z2635 u52 52),Z6831,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z269,Z3931,Z269,Z269⟩,⟨Z1114,Z5020,Z1114,Z1114⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5607,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z2860,Z6984,Z2860,Z2860⟩⟩,⟨⟨(R u65 Z430 65),(R Z4303 u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5180 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2219,Z6222,Z2219,Z2219⟩,⟨Z3071,Z7155,Z3071,Z3071⟩⟩,⟨⟨Z654,(R (R Z4791 u76 76) u90 90),Z654,Z654⟩,⟨Z1597,(R (R (R Z5328 u90 90) u93 93) u100 100),Z1597,Z1597⟩,⟨(R u126 Z2394 126),Z6734,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3430,(R Z7413 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,Z7709,(R u1 Z43 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4939 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z5509 u93 93) u100 100),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z2659,Z6860,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z308 7),(R Z4012 u76 76),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1145 7),(R Z5068 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2083,(R Z5670 u100 100),Z2083,Z2083⟩,⟨(R u116 Z2911 116),Z7045,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4414 u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1376,Z5209,Z1376,Z1376⟩,⟨Z2239,Z6422,Z2239,Z2239⟩,⟨(R (R Z3233 u61 61) u64 64),Z7207,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4818 u76 76) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1653 u94 94),(R Z5347 u90 90),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u112 Z2433 112),Z6752,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3503,Z7464,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3786,(R Z7753 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z966 u84 84),Z4965,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,(R (R Z5529 u93 93) u100 100),Z1924,Z1924⟩,⟨(R u117 Z2761 117),Z6893,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z331 71),Z4091,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1187,(R Z5091 u84 84),Z1187,Z1187⟩,⟨Z2140,Z5760,Z2140,Z2140⟩,⟨(R u121 Z2953 121),Z7078,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4743 u76 76),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5238,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2267 u48 48),(R Z6566 u28 28),(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3326,(R Z7253 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4840 u76 76) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R Z5367 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z6779,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,⟨Z3548,(R Z7512 u28 28),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3642,Z7584,(R u1 Z14 1)⟩,⟨(R u1 Z814 1),(R Z4893 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1758,(R Z5403 u90 90),Z1758,Z1758⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6807,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R (R (R Z192 u76 76) u84 84) u100 100),Z3862,(R (R (R Z192 u76 76) u84 84) u100 100),(R (R (R Z192 u76 76) u84 84) u100 100)⟩,⟨Z1077,(R Z4993 u100 100),Z1077,Z1077⟩,⟨Z1968,(R Z5576 u93 93),Z1968,Z1968⟩,⟨Z2833,(R Z6936 u28 28),Z2833,Z2833⟩⟩,⟨⟨Z387,(R Z4263 u90 90),Z387,Z387⟩,⟨Z1232,(R (R Z5133 u84 84) u100 100),Z1232,Z1232⟩,⟨Z2189,Z6030,Z2189,Z2189⟩,⟨(R u57 Z3033 57),Z7120,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z621,(R Z4775 u76 76),Z621,Z621⟩,⟨Z1562,(R (R Z5313 u90 90) u93 93),Z1562,Z1562⟩,⟨(R Z2345 u125 125),Z6717,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3385,Z7346,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3677,(R Z7645 u28 28),(R u65 Z31 65)⟩,⟨Z866,Z4922,Z866,Z866⟩,⟨Z1791,(R Z5431 u100 100),Z1791,Z1791⟩,⟨(R u116 Z2643 116),(R Z6840 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z287,(R Z3976 u76 76),Z287,Z287⟩,⟨(R Z1123 u94 94),Z5046,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2019 71),Z5616,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u117 Z2865 117),(R Z6994 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨Z452,(R Z4315 u93 93),Z452,Z452⟩,⟨Z1359,(R (R Z5194 u90 90) u93 93),Z1359,Z1359⟩,⟨Z2224,Z6306,Z2224,Z2224⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z7188,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u30 Z666 30),(R (R Z4797 u76 76) u90 90),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R Z1602 u93 93),(R (R Z5332 u90 90) u93 93),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2415,(R Z6738 u28 28),Z2415,Z2415⟩,⟨Z3445,Z7427,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3752,(R Z7734 u28 28),(R u65 Z64 65)⟩,⟨Z922,(R Z4943 u90 90),Z922,Z922⟩,⟨Z1871,(R Z5513 u93 93),Z1871,Z1871⟩,⟨(R u116 Z2697 116),Z6870,(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4020 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),(R Z5679 u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u104 Z2920 104),Z7054,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z500,(R Z4510 u100 100),Z500,Z500⟩,⟨Z1381,(R (R Z5223 u93 93) u100 100),Z1381,Z1381⟩,⟨Z2244,Z6450,Z2244,Z2244⟩,⟨Z3257,(R Z7217 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4824 u76 76) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5352 u90 90) u100 100),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2439,Z6756,Z2439,Z2439⟩,⟨Z3512,Z7471,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3822,Z7769,(R u71 (R u65 Z126 65) 71)⟩,⟨Z971,(R Z4969 u93 93),Z971,Z971⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5534 u93 93),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6898,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4135 u84 84) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1197,(R (R Z5102 u84 84) u93 93),Z1197,Z1197⟩,⟨(R Z2160 u58 58),Z5794,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u121 Z2961 121),Z7084,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z547,(R Z4749 u76 76),Z547,Z547⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5246,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u112 Z2280 112),Z6606,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3339,Z7265,Z3339,Z3339⟩⟩,⟨⟨Z758,(R Z4849 u76 76),Z758,Z758⟩,⟨Z1706,(R Z5373 u90 90),Z1706,Z1706⟩,⟨(R (R u112 Z2503 112) u128 128),Z6784,(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩,⟨Z3569,Z7516,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R Z7591 u28 28),(R u1 Z18 1)⟩,⟨(R u1 Z825 1),(R Z4904 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1762 u100 100),(R Z5410 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 Z2589 116),Z6811,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3868,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u30 Z1090 30),Z5002,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u7 Z1990 7),(R Z5588 u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2850,Z6948,Z2850,Z2850⟩⟩,⟨⟨(R u1 Z404 1),(R Z4271 u90 90),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1239 57),(R Z5148 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2200,Z6138,Z2200,Z2200⟩,⟨(R u121 Z3047 121),(R Z7130 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z632,(R Z4782 u76 76),Z632,Z632⟩,⟨Z1574,(R Z5318 u90 90),Z1574,Z1574⟩,⟨(R u126 Z2380 126),(R Z6721 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3412,(R Z7358 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z35,Z3712,(R Z7689 u28 28),Z35⟩,⟨Z882,Z4926,Z882,Z882⟩,⟨(R Z1814 u100 100),(R Z5444 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u116 Z2647 116),(R Z6845 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z294,(R (R Z3988 u76 76) u90 90),Z294,Z294⟩,⟨(R Z1128 u94 94),(R (R Z5059 u84 84) u93 93),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u112 (R u104 Z2058 104) 112),Z5640,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,⟨Z2876,Z7018,Z2876,Z2876⟩⟩,⟨⟨Z461,(R (R Z4376 u93 93) u100 100),Z461,Z461⟩,⟨(R Z1366 u28 28),(R Z5198 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2230,Z6334,Z2230,Z2230⟩,⟨(R Z3120 u128 128),Z7194,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z689,(R Z4802 u76 76),Z689,Z689⟩,⟨Z1606,(R (R Z5338 u90 90) u93 93),Z1606,Z1606⟩,⟨(R Z2425 u48 48),Z6742,(R Z2425 u48 48),(R Z2425 u48 48)⟩,⟨Z3470,(R Z7444 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R Z7741 u28 28),(R u65 Z68 65)⟩,⟨Z940,(R Z4949 u90 90),Z940,Z940⟩,⟨(R Z1895 u53 53),(R Z5519 u93 93),(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z6885,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4042 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R (R Z5079 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),Z5715,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2941 57),Z7061,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z517,(R (R Z4735 u76 76) u90 90),Z517,Z517⟩,⟨Z1388,(R Z5227 u93 93),Z1388,Z1388⟩,⟨Z2251,Z6506,Z2251,Z2251⟩,⟨(R (R Z3261 u125 125) u128 128),Z7227,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4828 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R (R Z5357 u90 90) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2446,Z6764,Z2446,Z2446⟩,⟨Z3521,Z7492,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z159,Z3827,Z7799,Z159⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4974 u93 93),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u104 Z1953 104),(R Z5543 u93 93),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6906,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4154 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1206,(R (R Z5106 u84 84) u93 93),Z1206,Z1206⟩,⟨Z2166,Z5962,Z2166,Z2166⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7091,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z553,(R (R (R Z4754 u76 76) u84 84) u93 93),Z553,Z553⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5271,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6638,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3353,Z7274,Z3353,Z3353⟩⟩,⟨⟨(R Z780 u48 48),(R Z4859 u76 76),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨Z1723,(R Z5379 u90 90),Z1723,Z1723⟩,⟨(R u121 Z2535 121),Z6790,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3575,(R Z7524 u28 28),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3658,Z7601,(R u65 Z22 65)⟩,⟨(R u65 Z845 65),(R (R Z4909 u84 84) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1768,(R Z5417 u90 90),Z1768,Z1768⟩,⟨(R u116 Z2602 116),(R Z6819 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3883,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1106,Z5015,Z1106,Z1106⟩,⟨(R u7 Z1996 7),(R Z5596 u100 100),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2854 117),Z6964,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4283 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R Z5156 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2209,(R Z6194 u28 28),Z2209,Z2209⟩,⟨(R u121 Z3057 121),Z7145,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z4787 u76 76) u90 90) u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1585,(R Z5324 u90 90),Z1585,Z1585⟩,⟨(R u126 (R u112 Z2388 112) 126),Z6730,(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,⟨Z3424,Z7403,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3719,Z7698,(R u1 Z39 1)⟩,⟨Z909,Z4931,Z909,Z909⟩,⟨Z1820,Z5471,Z1820,Z1820⟩,⟨Z2655,Z6852,Z2655,Z2655⟩⟩,⟨⟨Z298,(R (R Z4002 u76 76) u100 100),Z298,Z298⟩,⟨(R u7 Z1137 7),(R Z5063 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u112 (R u104 Z2071 104) 112),(R Z5661 u100 100),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z7040,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4399 u93 93),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1372,(R Z5203 u90 90),Z1372,Z1372⟩,⟨Z2235,Z6374,Z2235,Z2235⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7202,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z702 u94 94),(R (R (R Z4814 u76 76) u93 93) u100 100),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1637,(R Z5342 u90 90),Z1637,Z1637⟩,⟨(R u112 Z2429 112),Z6748,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3491,(R Z7450 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z87,Z3780,(R Z7747 u28 28),Z87⟩,⟨Z956,Z4953,Z956,Z956⟩,⟨(R u117 Z1905 117),(R (R Z5523 u93 93) u100 100),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2748 117),Z6889,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4067 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R (R Z5085 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),Z5741,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7069,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z532,(R (R Z4739 u76 76) u100 100),Z532,Z532⟩,⟨Z1392,(R Z5234 u93 93),Z1392,Z1392⟩,⟨Z2258,(R Z6538 u28 28),Z2258,Z2258⟩,⟨Z3319,Z7244,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z739 71),(R Z4836 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),(R (R Z5362 u90 90) u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 Z2484 112),(R Z6769 u28 28),(R u112 Z2484 112),(R u112 Z2484 112)⟩,⟨Z3530,(R Z7502 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z163,Z3833,Z7814,Z163⟩,⟨Z1044,(R Z4979 u100 100),Z1044,Z1044⟩,⟨Z1957,(R Z5551 u93 93),Z1957,Z1957⟩,⟨(R u126 Z2812 126),Z6918,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4199 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1217,(R (R Z5114 u84 84) u93 93),Z1217,Z1217⟩,⟨Z2175,Z5986,Z2175,Z2175⟩,⟨(R u57 Z3019 57),Z7098,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z561,(R (R Z4762 u76 76) u84 84),Z561,Z561⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5280,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2325,Z6662,Z2325,Z2325⟩,⟨Z3372,(R Z7297 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u112 Z788 112),(R Z4865 u76 76),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1734,(R Z5384 u90 90),Z1734,Z1734⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6795,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3608,Z7535,Z3608,Z3608⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36935 ok36935)
