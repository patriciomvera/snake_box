import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1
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
private def s40446 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260721) (lf 6493947550754970746902) (lf 57349)) (node (lf 11476983971) (lf 1117024658312331376) (lf 11476983971) (lf 11476983971)) (node (lf 56630687948871) (lf 1008900880973856812) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876195) (lf 1103503964429336596) (lf 1876195) (lf 1876195))) (node (node (lf 9740061028098481635332) (lf 3375461) (lf 972862188887408666) (lf 9740061028098481635332)) (node (lf 130304007577771) (lf 1008918473160097816) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731143) (lf 981896874993221684) (lf 7449731143) (lf 7449731143)) (node (lf 16040878283) (lf 5682263782215928414216) (lf 16040878283) (lf 16040878283))) (node (node (lf 11879456909) (lf 139647037456408) (lf 999900283486847014) (lf 11879456909)) (node (lf 1466515) (lf 112155286732828) (lf 1466515) (lf 1466515)) (node (lf 122610110881943) (lf 9150666026733141884986) (lf 122610110881943) (lf 122610110881943)) (node (lf 974899) (lf 6051198665889813790732) (lf 974899) (lf 974899))) (node (node (lf 837756402512576650) (lf 123154362794036) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575583) (lf 864785690750451752) (lf 12953575583) (lf 12953575583)) (node (lf 14832853197) (lf 9372026971011221946454) (lf 14832853197) (lf 14832853197)) (node (lf 1148553160883421374) (lf 6125012668180596998164) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1204357) (lf 3195205) (lf 8781370837496880168982) (lf 1204357)) (node (lf 125355869642914) (lf 139646432673816) (lf 125355869642914) (lf 125355869642914)) (node (lf 14564237449) (lf 8855301941074556616748) (lf 14564237449) (lf 14564237449)) (node (lf 125909316706469) (lf 134702523777060) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000833945388945089052676) (lf 3309935) (lf 8191210140623480274976) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 1035945568885194776) (lf 7449485359) (lf 7449485359)) (node (lf 6107603027) (lf 1026938369496236084) (lf 6107603027) (lf 6107603027)) (node (lf 15906676941) (lf 8191029983444245594120) (lf 15906676941) (lf 15906676941))) (node (node (lf 12013756563) (lf 117656804573212) (lf 7969903263730184568880) (lf 12013756563)) (node (lf 12819259543) (lf 1026922976333217820) (lf 12819259543) (lf 12819259543)) (node (lf 9076798001593970114710) (lf 9150593972437638709312) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2040053) (lf 7010438364923710062604) (lf 2040053) (lf 2040053))) (node (node (lf 4228128799) (lf 1008908580172857402) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 125351036878888) (lf 106115691323553) (lf 106115691323553)) (node (lf 105785658228184424664121374) (lf 9371981940512506298464) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195149) (lf 7453205263087864905748) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3211601) (lf 972878684648833046) (lf 2483101701)) (node (lf 26940786663461) (lf 954857684640038936) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698520779) (lf 9150593961442522431532) (lf 14698520779) (lf 14698520779)) (node (lf 131407143526599) (lf 134701583761450) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 385055) (lf 3506553) (lf 828753601907441700) (lf 385055)) (node (lf 16040583343) (lf 1117019159478976536) (lf 16040583343) (lf 16040583343)) (node (lf 46734814781461) (lf 1035953265466703924) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114734831) (lf 828752500516749320) (lf 17114734831) (lf 17114734831))) (node (node (lf 14228299908) (lf 123151745089543) (lf 122058139566174) (lf 14228299908)) (node (lf 105015911276715) (lf 1144026463994478620) (lf 105015911276715) (lf 105015911276715)) (node (lf 123709622509781) (lf 8855401042256591503444) (lf 123709622509781) (lf 123709622509781)) (node (lf 2089207) (lf 7969714092754625363980) (lf 2089207) (lf 2089207))) (node (node (lf 14966579351) (lf 1144019867529101376) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 1116998268757737512) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612319) (lf 1103469878763061256) (lf 140202699612319) (lf 140202699612319)) (node (lf 3162391) (lf 6272640663966070390804) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221798021) (lf 3342681) (lf 972859989864153110) (lf 13221798021)) (node (lf 102815948431523) (lf 136347495333912) (lf 102815948431523) (lf 102815948431523)) (node (lf 130305886822541) (lf 1035930175722176564) (lf 130305886822541) (lf 130305886822541)) (node (lf 66528037642343) (lf 1103500669249847366) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1695903) (lf 9328459800) (lf 999889283538616356) (lf 1695903)) (node (lf 106114751766673) (lf 139646432772124) (lf 106114751766673) (lf 106114751766673)) (node (lf 9003002017000365523092) (lf 7896161328929044070458) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1974385) (lf 7010555456314998652936) (lf 1974385) (lf 1974385))) (node (node (lf 18143619768329) (lf 94567328546860) (lf 122052770775120) (lf 18143619768329)) (node (lf 434221) (lf 1026943867054456860) (lf 434221) (lf 434221)) (node (lf 122610379350219) (lf 9150666041026793046100) (lf 122610379350219) (lf 122610379350219)) (node (lf 2007277) (lf 76972793921548) (lf 2007277) (lf 2007277))) (node (node (lf 105563922088080) (lf 1080983766665396314) (lf 105563922088080) (lf 105563922088080)) (node (lf 15369543875) (lf 1144034160575987752) (lf 15369543875) (lf 15369543875)) (node (lf 12986944728738332016672) (lf 1103492968776024076) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3326241) (lf 1071957876316946452) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548869) (lf 3473717) (lf 7969687076654419230742) (lf 548869)) (node (lf 15235113123) (lf 94560953008152) (lf 15235113123) (lf 15235113123)) (node (lf 12027736550504854511622) (lf 1116987273641361452) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15504007363) (lf 1103472078725873686) (lf 15504007363) (lf 15504007363))) (node (node (lf 1138699) (lf 3506533) (lf 8781388857392947822624) (lf 1138699)) (node (lf 130304007577765) (lf 1117004865827602456) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040714443) (lf 1117004865827602484) (lf 16040714443) (lf 16040714443)) (node (lf 130857723248842) (lf 6493920521460625080328) (lf 130857723248842) (lf 130857723248842))) (node (node (lf 792721505079361672) (lf 9060122652) (lf 8191327237512327004198) (lf 792721505079361672)) (node (lf 29140480991253) (lf 123151745187868) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609976631495) (lf 9371864829330008408128) (lf 122609976631495) (lf 122609976631495)) (node (lf 1666396739890462770) (lf 828743704692031500) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 18143888236565) (lf 126450682724363) (lf 18143888236565) (lf 18143888236565)) (node (lf 12819325103) (lf 1026915279751708712) (lf 12819325103) (lf 12819325103)) (node (lf 1008927827197329612) (lf 8855446081551400173658) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3318163) (lf 7305604288900155785236) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335431) (lf 3162439) (lf 738672809240461334) (lf 1335431)) (node (lf 125355869642884) (lf 105557411561496) (lf 125355869642884) (lf 125355869642884)) (node (lf 118760544960648) (lf 9150503889449974857772) (lf 118760544960648) (lf 118760544960648)) (node (lf 1099004218327990436) (lf 1103500666968145956) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 112711552868493) (lf 3457393) (lf 8191246169420499304480) (lf 112711552868493)) (node (lf 4228243495) (lf 1008926169741606936) (lf 4228243495) (lf 4228243495)) (node (lf 14430150867) (lf 1144031961552699444) (lf 14430150867) (lf 14430150867)) (node (lf 69826572574823) (lf 7305604282303086018568) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 29138736029715) (lf 136348502523932) (lf 8191327243009885143088) (lf 29138736029715)) (node (lf 16577454231) (lf 1144016568389681180) (lf 16577454231) (lf 16577454231)) (node (lf 48934106603545) (lf 9150620994035402981440) (lf 48934106603545) (lf 48934106603545)) (node (lf 8523817079) (lf 6125012663782550487052) (lf 8523817079) (lf 8523817079))) (node (node (lf 6375596059) (lf 1035930178205564986) (lf 6375596059) (lf 6375596059)) (node (lf 106115624272032) (lf 139646432870440) (lf 106115624272032) (lf 106115624272032)) (node (lf 123710025195727) (lf 8855473108646722584676) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326221) (lf 720657311219318804) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3342673) (lf 7453340372176197894166) (lf 4630618117)) (node (lf 57727649128487) (lf 1080958476085461016) (lf 57727649128487) (lf 57727649128487)) (node (lf 1679437) (lf 9371972904725949218860) (lf 1679437) (lf 1679437)) (node (lf 135805726941351) (lf 1103500667773452336) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1187979) (lf 3359103) (lf 6494019616045590200356) (lf 1187979)) (node (lf 35737416622121) (lf 1144050653250650136) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544182333624451366932) (lf 1080990361923141684) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 132507192058063) (lf 8781388844198808289288) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10256524826167014998022) (lf 125353654517800) (lf 8191327250706466537534) (lf 10256524826167014998022)) (node (lf 104466155454634) (lf 1026937269984591900) (lf 104466155454634) (lf 104466155454634)) (node (lf 136904298930391) (lf 9371927890719907987540) (lf 136904298930391) (lf 136904298930391)) (node (lf 2039929) (lf 8781388846397831544844) (lf 2039929) (lf 2039929))) (node (node (lf 18143888220177) (lf 1026937272601968724) (lf 18143888220177) (lf 18143888220177)) (node (lf 15235375299) (lf 1144026463994478632) (lf 15235375299) (lf 15235375299)) (node (lf 8265145767599913156766) (lf 134702523547656) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3293463) (lf 7969741118750436147220) (lf 3293463) (lf 3293463)))) (node (node (node (lf 319495) (lf 3162463) (lf 6272613645666841002010) (lf 319495)) (node (lf 12550758563) (lf 963872580610506776) (lf 12550758563) (lf 12550758563)) (node (lf 1062970472097464460) (lf 918839882200645684) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129454227497) (lf 16442523728) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1140957193) (lf 102263909990424) (lf 8781650068370359042084) (lf 1140957193)) (node (lf 864788446912544912) (lf 918828887084204060) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52232775720983) (lf 9371900854828492554298) (lf 52232775720983) (lf 52232775720983)) (node (lf 62129454063665) (lf 891813890416492552) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 48930482233365) (lf 1026915282100977708) (lf 48930482233365) (lf 48930482233365)) (node (lf 69823350956091) (lf 1144037459110920220) (lf 69823350956091) (lf 69823350956091)) (node (lf 121510733373595) (lf 9150566962934502342742) (lf 121510733373595) (lf 121510733373595)) (node (lf 2089087) (lf 5903633724897170210836) (lf 2089087) (lf 2089087))) (node (node (lf 1008911880453079184) (lf 1035951068658057312) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 14295867589) (lf 1080989262411497512) (lf 14295867589) (lf 14295867589)) (node (lf 123710025179297) (lf 1103464382010146836) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227943) (lf 7453376399873705295892) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 286731) (lf 3211583) (lf 828750302432985110) (lf 286731)) (node (lf 29140078370853) (lf 116553869918232) (lf 29140078370853) (lf 29140078370853)) (node (lf 15503777987) (lf 8043618180232095678508) (lf 15503777987) (lf 15503777987)) (node (lf 1876069) (lf 134702523695130) (lf 1876069) (lf 1876069))) (node (node (lf 614411) (lf 3457383) (lf 765699902952259616) (lf 614411)) (node (lf 1062946280693907620) (lf 1026937269984591896) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62128917192781) (lf 1008922871206674484) (lf 62128917192781) (lf 62128917192781)) (node (lf 130857051963562) (lf 7969660047360073564168) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1812127763) (lf 102263641554972) (lf 101166479114282) (lf 1812127763)) (node (lf 12416606375) (lf 136347495333916) (lf 12416606375) (lf 12416606375)) (node (lf 122609976533143) (lf 8043744292016778559552) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007219) (lf 7453151215494289850380) (lf 2007219) (lf 2007219))) (node (node (lf 1946378253) (lf 139647037456436) (lf 1946378253) (lf 1946378253)) (node (lf 17114325151) (lf 1144008871808172072) (lf 17114325151) (lf 17114325151)) (node (lf 69825498701911) (lf 9371981937213971415130) (lf 69825498701911) (lf 69825498701911)) (node (lf 3383707) (lf 693635713455046676) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 3293511) (lf 765694407004733462) (lf 1597579)) (node (lf 10846892702916925472774) (lf 123151745089560) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 99739700883462732043010058) (lf 8855392013067104190508) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61029942616135) (lf 1103475378334548006) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 7527046280383705464964) (lf 3424627) (lf 972865486348484640) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 1035951066443415576) (lf 11879702695) (lf 11879702695)) (node (lf 14698602707) (lf 1080983764853276724) (lf 14698602707) (lf 14698602707)) (node (lf 69826572574767) (lf 7305631303900850290696) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 46732801187861) (lf 9060122664) (lf 999907981276201030) (lf 46732801187861)) (node (lf 1107986675349635222) (lf 981890277923356700) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526963769429) (lf 8043744298613848326220) (lf 66526963769429) (lf 66526963769429)) (node (lf 8523800663) (lf 7305604284502109274124) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805829787) (lf 1144016568994218042) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 1035930175722176552) (lf 4765294659) (lf 4765294659)) (node (lf 140202833862871) (lf 9372026978707803340900) (lf 140202833862871) (lf 140202833862871)) (node (lf 3260687) (lf 7010501419716539875348) (lf 3260687) (lf 3260687)))) (node (node (node (lf 10000343173) (lf 3490133) (lf 855766399552307222) (lf 10000343173)) (node (lf 57727112224777) (lf 105557411659800) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388872717) (lf 9150666019036560490540) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108016365720846502) (lf 134703463465030) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1695889) (lf 3473791) (lf 7453277329477995986980) (lf 1695889)) (node (lf 62126769446953) (lf 105557411561500) (lf 62126769446953) (lf 62126769446953)) (node (lf 119311307530389) (lf 1144046255204073524) (lf 119311307530389) (lf 119311307530389)) (node (lf 17114718439) (lf 7010510420318724866056) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256777031044682629126) (lf 131948911853579) (lf 8191327255104513048646) (lf 10256777031044682629126)) (node (lf 855786745484361882) (lf 1144030862041055260) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16711950553) (lf 9150593983432754987092) (lf 16711950553) (lf 16711950553)) (node (lf 206716307161176) (lf 7969786150348663422988) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 53328528744465) (lf 1144030862645379156) (lf 53328528744465) (lf 53328528744465)) (node (lf 55531042086981) (lf 1035944469373550632) (lf 55531042086981) (lf 55531042086981)) (node (lf 9371950412022486253726) (lf 1103466580496564236) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3244315) (lf 792714903646765076) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1368199) (lf 3293535) (lf 720660608143589402) (lf 1368199)) (node (lf 26941055131661) (lf 954868679756480536) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465227) (lf 1008911876090232884) (lf 5436465227) (lf 5436465227)) (node (lf 13282160193960349040680) (lf 134705073422430) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 2214731785) (lf 116557561364504) (lf 8191147093527231856678) (lf 2214731785)) (node (lf 1080969475564880016) (lf 1008900880973791260) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 103367511432038939215151174) (lf 8486484160886587736122) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 132507192107185) (lf 7305766411889671651336) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 50031738724379) (lf 102263909990452) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732696719620923932718) (lf 1144039658134208540) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 120410684874907) (lf 9150593984532266614870) (lf 120410684874907) (lf 120410684874907)) (node (lf 1720444884563509310) (lf 6493929535256949604372) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 2885984291) (lf 1117015862219309152) (lf 2885984291) (lf 2885984291)) (node (lf 14295801989) (lf 1117019159478976552) (lf 14295801989) (lf 14295801989)) (node (lf 123709958062240) (lf 1103473178103300116) (lf 123709958062240) (lf 123709958062240)) (node (lf 3457321) (lf 909808493958610964) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 548899) (lf 3326271) (lf 720658409120333846) (lf 548899)) (node (lf 88255274378863047984037892) (lf 125351036682264) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 8043645201829859950636) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13134550210374361710628) (lf 1103489671583268896) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1663115) (lf 3342697) (lf 972878685319921696) (lf 1663115)) (node (lf 1433647) (lf 1144030862041055256) (lf 1433647) (lf 1433647)) (node (lf 12396716473473078771728) (lf 1117009263874179124) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1941677) (lf 6124994647185017716744) (lf 1941677) (lf 1941677))) (node (node (lf 14161191059) (lf 105557411463179) (lf 891809488611885104) (lf 14161191059)) (node (lf 12416508055) (lf 954865381221548060) (lf 12416508055) (lf 12416508055)) (node (lf 8191327264458147414166) (lf 8855419045659984740416) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1859795) (lf 666609717644263436) (lf 1859795) (lf 1859795))) (node (node (lf 1946329101) (lf 918836587893719098) (lf 1946329101) (lf 1946329101)) (node (lf 35738356162593) (lf 116553870114856) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451415) (lf 8855464099248444571744) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260681) (lf 6493974571253223391252) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3244363) (lf 8191147084731138834454) (lf 7158066364012550996100)) (node (lf 10847144907794593103878) (lf 136347495235608) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416455883) (lf 9371909854331165917228) (lf 120410416455883) (lf 120410416455883)) (node (lf 65428391780423) (lf 134701315325990) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 385041) (lf 3408249) (lf 8191327234213792120864) (lf 385041)) (node (lf 12819226795) (lf 1035953265466703896) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 1035951066443415604) (lf 14698569875) (lf 14698569875)) (node (lf 13503584177088541343790) (lf 720650714149552136) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 116558232961156) (lf 105562444922920) (lf 118759604551760) (lf 116558232961156)) (node (lf 16644571321) (lf 1080969471201902620) (lf 16644571321) (lf 16644571321)) (node (lf 12691792317210438565912) (lf 9150666036628746534988) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 16712130775) (lf 828750301761896460) (lf 16712130775) (lf 16712130775))) (node (node (lf 10671579287) (lf 1026926277485690944) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 1008911876090232872) (lf 13356277955) (lf 13356277955)) (node (lf 122610245099727) (lf 9372063008604333998182) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195157) (lf 738671708118220820) (lf 3195157) (lf 3195157)))) (node (node (node (lf 11074117765) (lf 3178841) (lf 909809595080851478) (lf 11074117765)) (node (lf 10994466657705893576714) (lf 123151745187864) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 112713566560397) (lf 963872580610506804) (lf 112713566560397) (lf 112713566560397)) (node (lf 9076870067985174806694) (lf 16443179112) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1302663) (lf 9059926040) (lf 855774094523088932) (lf 1302663)) (node (lf 91882494649641645491159056) (lf 125351036780572) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 121510330671253) (lf 8486367067296275890234) (lf 121510330671253) (lf 121510330671253)) (node (lf 17114718383) (lf 747672311913824264) (lf 17114718383) (lf 17114718383))) (node (node (lf 963857191810515078) (lf 139647037456424) (lf 1071965570348154950) (lf 963857191810515078)) (node (lf 483357) (lf 1144031961552699420) (lf 483357) (lf 483357)) (node (lf 1558297154224275530) (lf 9150611997831264501844) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 136905708437688) (lf 7453376395475658784780) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 87046201075363972919820304) (lf 1117010364392734806) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 11953940565910645915652) (lf 1008923970718318632) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 53332689952801) (lf 1103475376589717516) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178785) (lf 101165002522644) (lf 3178785) (lf 3178785)))) (node (node (node (lf 22541666230281) (lf 3408225) (lf 828753601236353050) (lf 22541666230281)) (node (lf 26941055082509) (lf 1080969471201902616) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 1116998268757737524) (lf 5302214727) (lf 5302214727)) (node (lf 16040960171) (lf 828739306377019400) (lf 16040960171) (lf 16040960171))) (node (node (lf 5436088337) (lf 126452897726488) (lf 891813892429758502) (lf 5436088337)) (node (lf 3557187619) (lf 1116987273641295900) (lf 3557187619) (lf 3557187619)) (node (lf 119311441748167) (lf 9371972912422530613306) (lf 119311441748167) (lf 119311441748167)) (node (lf 16175186096) (lf 1071931485487693832) (lf 16175186096) (lf 16175186096))) (node (node (lf 85232590957989897410068490) (lf 116557292929076) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691405487) (lf 1117024657037197340) (lf 106115691405487) (lf 106115691405487)) (node (lf 990912328639266970) (lf 9371972927815693402198) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 140204243271902) (lf 7969669061156398088212) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 11208532131) (lf 1144039659006836836) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182341) (lf 918828887084269612) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778806339) (lf 1103489670777962516) (lf 6778806339) (lf 6778806339)) (node (lf 3309867) (lf 1071938082557263892) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90117) (lf 3309873) (lf 828747003898052630) (lf 90117)) (node (lf 12013854883) (lf 1144050653854679160) (lf 12013854883) (lf 12013854883)) (node (lf 12027664488512300269574) (lf 1026915279751774252) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15369789635) (lf 134700107366420) (lf 15369789635) (lf 15369789635))) (node (node (lf 9740061028098951421958) (lf 3391845) (lf 7010501426313609642016) (lf 9740061028098951421958)) (node (lf 95119232770189) (lf 1026932871938015256) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 1026932871938015284) (lf 7449862223) (lf 7449862223)) (node (lf 16040878251) (lf 5903624711100845686792) (lf 16040878251) (lf 16040878251))) (node (node (lf 10805715081) (lf 9060024348) (lf 101166210678822) (lf 10805715081)) (node (lf 12550824099) (lf 116553870114844) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 7896125303430559924288) (lf 135804250415303) (lf 135804250415303)) (node (lf 811091) (lf 6124985642184786214924) (lf 811091) (lf 811091))) (node (node (lf 981871590588432522) (lf 125353386082356) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 17114341567) (lf 918828887084204072) (lf 17114341567) (lf 17114341567)) (node (lf 15101305045) (lf 9372062999808240975958) (lf 15101305045) (lf 15101305045)) (node (lf 3162371) (lf 6272586620770541846548) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1335429) (lf 3227973) (lf 6493992586751244533782) (lf 1335429)) (node (lf 1026915284114751620) (lf 94560953106456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14497136836) (lf 9150449846254446313516) (lf 14497136836) (lf 14497136836)) (node (lf 130307497435301) (lf 1103486373316771876) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 81000834017446539126980612) (lf 3342703) (lf 7453376406470775062560) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 1080981565829988376) (lf 3154468903) (lf 3154468903)) (node (lf 5704933395) (lf 1035945568885194804) (lf 5704933395) (lf 5704933395)) (node (lf 15906676909) (lf 675614717875765256) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161240211) (lf 119855827861532) (lf 972874282441506864) (lf 14161240211)) (node (lf 12013854871) (lf 1035930175722176540) (lf 12013854871) (lf 12013854871)) (node (lf 1777753) (lf 9371954901322555981888) (lf 1777753) (lf 1777753)) (node (lf 2007269) (lf 675616915288408076) (lf 2007269) (lf 2007269))) (node (node (lf 6375612447) (lf 1008908580441292858) (lf 6375612447) (lf 6375612447)) (node (lf 106115288670369) (lf 126450682724392) (lf 106115288670369) (lf 106115288670369)) (node (lf 105785658228184424395685918) (lf 9150666047623862812768) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3244301) (lf 720657309608706068) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3244369) (lf 999900282413105174) (lf 4630585349)) (node (lf 22542605918217) (lf 1008900880973791256) (lf 22542605918217) (lf 22542605918217)) (node (lf 14698537163) (lf 9371954890327439704108) (lf 14698537163) (lf 14698537163)) (node (lf 131407143526567) (lf 134702523875376) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647199) (lf 3187075) (lf 8191102056431446442020) (lf 647199)) (node (lf 1450033) (lf 1144040757645852696) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 1080989262411497524) (lf 48933972254741) (lf 48933972254741)) (node (lf 16175194319) (lf 7010501413119470108680) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237015) (lf 123154362794024) (lf 891817185193279550) (lf 1237015)) (node (lf 105015911276699) (lf 963886874261880860) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384981) (lf 9150548947436481200212) (lf 14564384981) (lf 14564384981)) (node (lf 16577781975) (lf 8191075021639542636556) (lf 16577781975) (lf 16577781975))) (node (node (lf 14966841503) (lf 963886877550231636) (lf 14966841503) (lf 14966841503)) (node (lf 14161600707) (lf 1144019866924613672) (lf 14161600707) (lf 14161600707)) (node (lf 140202699579599) (lf 1103472077786349576) (lf 140202699579599) (lf 140202699579599)) (node (lf 3211543) (lf 828753600833699860) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1105927) (lf 3359067) (lf 999881587628425238) (lf 1105927)) (node (lf 11611234467) (lf 139646432870424) (lf 11611234467) (lf 11611234467)) (node (lf 1062970472097464516) (lf 1080966172666970164) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129454243881) (lf 134703462809670) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1695919) (lf 9060122648) (lf 90166933454884) (lf 1695919)) (node (lf 132504104607917) (lf 94561490010140) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002018649834291348) (lf 8265096210403906191418) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 62129856913489) (lf 7305703361494888349704) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 48930482233367) (lf 837764098019508268) (lf 999917871512141912) (lf 48930482233367)) (node (lf 434205) (lf 1035951066443415580) (lf 434205) (lf 434205)) (node (lf 122610379350171) (lf 8412697199984778100822) (lf 122610379350171) (lf 122610379350171)) (node (lf 2007261) (lf 8191327223218675843084) (lf 2007261) (lf 2007261))) (node (node (lf 123156108132496) (lf 1117012563684425818) (lf 123156108132496) (lf 123156108132496)) (node (lf 117111747289283) (lf 1026943867054456872) (lf 117111747289283) (lf 117111747289283)) (node (lf 1585320401054597152) (lf 134699570298892) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3227941) (lf 855765298430066708) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 155655) (lf 3506485) (lf 693636812966674454) (lf 155655)) (node (lf 8338730055520019054755) (lf 3489890328) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768159698950) (lf 1144008871808237612) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15504007331) (lf 134702523662358) (lf 15504007331) (lf 15504007331))) (node (node (lf 106507) (lf 3539301) (lf 828753601639006240) (lf 106507)) (node (lf 130304007577741) (lf 963886874261880856) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 1144026463994478644) (lf 14966972615) (lf 14966972615)) (node (lf 130857723248810) (lf 828743704423596040) (lf 130857723248810) (lf 130857723248810))) (node (node (lf 1204243) (lf 3489890315) (lf 999890383721447462) (lf 1204243)) (node (lf 3557072917) (lf 125351036878876) (lf 3557072917) (lf 3557072917)) (node (lf 122609976631447) (lf 8265096213702441074752) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023669) (lf 7010429357724455305228) (lf 2023669) (lf 2023669))) (node (node (lf 18143888236557) (lf 131950724382772) (lf 18143888236557) (lf 18143888236557)) (node (lf 12819325087) (lf 1035922479140667432) (lf 12819325087) (lf 12819325087)) (node (lf 1826911) (lf 9150593986731289870426) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 7453178241490100633620) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597575) (lf 3211591) (lf 8781388851895389683734) (lf 1597575)) (node (lf 1368103) (lf 116553870016536) (lf 1368103) (lf 1368103)) (node (lf 14497136776) (lf 8265096202707324796972) (lf 14497136776) (lf 14497136776)) (node (lf 9003074083391570215076) (lf 1103503965503078436) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 112711552835717) (lf 3482023) (lf 891800694129475616) (lf 112711552835717)) (node (lf 7449468967) (lf 1117012562409111576) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 1008926169741606964) (lf 14698586323) (lf 14698586323)) (node (lf 62129856897103) (lf 6051252706886319079432) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 29139004497941) (lf 136348770959388) (lf 1071953475720249392) (lf 29139004497941)) (node (lf 855785096216887446) (lf 918839882200645660) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 66526963769431) (lf 9371981922920320254016) (lf 66526963769431) (lf 66526963769431)) (node (lf 8121147495) (lf 6272586616372495335436) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228112407) (lf 1080966174210916410) (lf 4228112407) (lf 4228112407)) (node (lf 106115624206496) (lf 864793387331960872) (lf 106115624206496) (lf 106115624206496)) (node (lf 140202833862875) (lf 9150621013826612281444) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162383) (lf 6125057704176870785044) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4630683653) (lf 3375445) (lf 855766397941694486) (lf 4630683653)) (node (lf 57727112241161) (lf 1116987273641295896) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921925) (lf 8855473077860397006892) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143297191) (lf 134701986414640) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1187975) (lf 3383707) (lf 828759099465662500) (lf 1187975)) (node (lf 62125695688745) (lf 94560953106460) (lf 62125695688745) (lf 62125695688745)) (node (lf 1531270608053633044) (lf 1117019159478976564) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 132507192058031) (lf 6272640657369000624136) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 84023517438318590189256710) (lf 126452897726504) (lf 972881980096708670) (lf 84023517438318590189256710)) (node (lf 104466155454618) (lf 1035944469373550620) (lf 104466155454618) (lf 104466155454618)) (node (lf 16711885015) (lf 8412724220483030745172) (lf 16711885015) (lf 16711885015)) (node (lf 66528440295513) (lf 828753600296828940) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 35736342732825) (lf 1035944471588290644) (lf 35736342732825) (lf 35736342732825)) (node (lf 8338874188302428700867) (lf 963886874261880872) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9371954918371161194654) (lf 134699301863432) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3326231) (lf 828755799856988180) (lf 3326231) (lf 3326231)))) (node (node (node (lf 581639) (lf 3211615) (lf 828750302701420570) (lf 581639)) (node (lf 6862972516324592599178) (lf 1008908577555300376) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8707854107422429315212) (lf 954868679756480564) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 66527500738601) (lf 1103503968992739416) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2214731789) (lf 105557411430407) (lf 1071946878650482724) (lf 2214731789)) (node (lf 1080969475564880044) (lf 954857684640038940) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 48934106488855) (lf 8043744288718243676218) (lf 48934106488855) (lf 48934106488855)) (node (lf 1657386792662138960) (lf 972878683709308936) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 48929945329673) (lf 1116987274916986924) (lf 48929945329673) (lf 48929945329673)) (node (lf 69823350956079) (lf 1035953265466703900) (lf 69823350956079) (lf 69823350956079)) (node (lf 122610245066955) (lf 9371927891819419615318) (lf 122610245066955) (lf 122610245066955)) (node (lf 69826438225983) (lf 6051207677487115059220) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 123158188531856) (lf 1080987064931844192) (lf 123158188531856) (lf 123158188531856)) (node (lf 15369609413) (lf 1117018059967332392) (lf 15369609413) (lf 15369609413)) (node (lf 123709890961569) (lf 1103466581033435156) (lf 123709890961569) (lf 123709890961569)) (node (lf 3260711) (lf 891794095449096212) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 548875) (lf 3244351) (lf 7010483406417541988374) (lf 548875)) (node (lf 55528357437477) (lf 117653515763736) (lf 55528357437477) (lf 55528357437477)) (node (lf 14430101703) (lf 9150422824656682041388) (lf 14430101703) (lf 14430101703)) (node (lf 57731139018789) (lf 134700510019610) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1155211) (lf 3178857) (lf 792721500716531744) (lf 1155211)) (node (lf 1062946280693907596) (lf 1035944469373550616) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12396716473473078771788) (lf 1026937269984591924) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1974509) (lf 8191020976244990836744) (lf 1974509) (lf 1974509))) (node (node (lf 10134659219) (lf 102258473926667) (lf 93465468338218) (lf 10134659219)) (node (lf 12416606359) (lf 139646432870428) (lf 12416606359) (lf 12416606359)) (node (lf 135804653068439) (lf 8486466149786613104704) (lf 135804653068439) (lf 135804653068439)) (node (lf 2023651) (lf 666609716033650700) (lf 2023651) (lf 2023651))) (node (node (lf 18143888187405) (lf 139647305891892) (lf 18143888187405) (lf 18143888187405)) (node (lf 9371810785588751483038) (lf 102258474123304) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 69825498701903) (lf 9372026973210245202010) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178761) (lf 6051252713483388846100) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3342663) (lf 7453277321781414592534) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 125351036780568) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12175202411205714526218) (lf 9371900847131911159852) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 61029942616103) (lf 1103478676869480486) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 918828891648401546) (lf 3506547) (lf 999887084515360800) (lf 918828891648401546)) (node (lf 12819243183) (lf 1080987063388209176) (lf 12819243183) (lf 12819243183)) (node (lf 14430134467) (lf 1117012562409111604) (lf 14430134467) (lf 14430134467)) (node (lf 69826438291535) (lf 720650712538939400) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 83417800140907063963435012) (lf 9328558120) (lf 108864000032838) (lf 83417800140907063963435012)) (node (lf 1107989974287171734) (lf 1008911876090232860) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 53332287332377) (lf 9150611993433217990732) (lf 53332287332377) (lf 53332287332377)) (node (lf 7986798679) (lf 693631313797922828) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805829783) (lf 1144016569262653498) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 1080966172666970152) (lf 5033730115) (lf 5033730115)) (node (lf 123710025162911) (lf 9372063007504822370404) (lf 123710025162911) (lf 123710025162911)) (node (lf 3293455) (lf 7231862348601457147924) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11074084997) (lf 3359063) (lf 8191246163922941165590) (lf 11074084997)) (node (lf 57727649128457) (lf 116553870114840) (lf 57727649128457) (lf 57727649128457)) (node (lf 1495239061920104516) (lf 864793387331960884) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1071983720075411622) (lf 16443179088) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1302667) (lf 3506559) (lf 792723701350400036) (lf 1302667)) (node (lf 62125695639569) (lf 116553870016540) (lf 62125695639569) (lf 62125695639569)) (node (lf 121510599237829) (lf 7527136375461634375738) (lf 121510599237829) (lf 121510599237829)) (node (lf 16040911055) (lf 7305658325498614562824) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671546515) (lf 131950724382760) (lf 972886378143219782) (lf 10671546515)) (node (lf 532539) (lf 981902372551442460) (lf 532539) (lf 532539)) (node (lf 1117015867454570708) (lf 9371954912317672259668) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 206716307046488) (lf 891813890684928012) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 53330676293657) (lf 981902375571374166) (lf 53330676293657) (lf 53330676293657)) (node (lf 55531042021381) (lf 1080980466318344232) (lf 55531042021381) (lf 55531042021381)) (node (lf 1843297) (lf 1103469879031496716) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 7969786154746709934100) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1630343) (lf 3318163) (lf 7969714100451206758426) (lf 1630343)) (node (lf 3020251173) (lf 963875879145439256) (lf 3020251173) (lf 3020251173)) (node (lf 5436465223) (lf 1026926274868150324) (lf 5436465223) (lf 5436465223)) (node (lf 13282196222757368004648) (lf 134706147213416) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 3288473609) (lf 117656804573208) (lf 792724800862027814) (lf 3288473609)) (node (lf 1080969475564863632) (lf 1026915279751708700) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 103367511432038939215151126) (lf 8855419042361449857082) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16175186156) (lf 8191246156226359771144) (lf 16175186156) (lf 16175186156))) (node (node (lf 85231410240267290920763402) (lf 105562176487476) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11732696719620923834398) (lf 1080990361923141660) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 999920078253867210) (lf 9371954913417183887446) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 140204310388959) (lf 828744804740546580) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 2886000675) (lf 1144037459715145824) (lf 2886000675) (lf 2886000675)) (node (lf 15369543813) (lf 1117024657037197352) (lf 15369543813) (lf 15369543813)) (node (lf 123709823844512) (lf 1103478675661520916) (lf 123709823844512) (lf 123709823844512)) (node (lf 3162411) (lf 972858889278717972) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3350935) (lf 7969714098252183502870) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 126450682527768) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564253893) (lf 8265006130714777223212) (lf 14564253893) (lf 14564253893)) (node (lf 1603336999258325028) (lf 134700912672800) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1155085) (lf 3162479) (lf 101165808025632) (lf 1155085)) (node (lf 3288719403) (lf 981902372551442456) (lf 3288719403) (lf 3288719403)) (node (lf 12396716473473078755344) (lf 1144030862041055284) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16175177957) (lf 828744803935240200) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403111059) (lf 105562444922908) (lf 7969885249331675054128) (lf 10403111059)) (node (lf 16577405095) (lf 963872580610506780) (lf 16577405095) (lf 16577405095)) (node (lf 9076798002144061571222) (lf 8412724209487914467392) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1859763) (lf 8781316788803793485836) (lf 1859763) (lf 1859763))) (node (node (lf 1302559) (lf 954865384644313146) (lf 1302559) (lf 1302559)) (node (lf 4362477601) (lf 117653515960360) (lf 4362477601) (lf 4362477601)) (node (lf 69825364418639) (lf 9150612004428334268512) (lf 69825364418639) (lf 69825364418639)) (node (lf 3293449) (lf 828750302298767380) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3342667) (lf 792716004769005590) (lf 1089541)) (node (lf 15503515811) (lf 139646432772120) (lf 15503515811) (lf 15503515811)) (node (lf 13893214411) (lf 8855419034664868462636) (lf 13893214411) (lf 13893214411)) (node (lf 61029808136231) (lf 1103478677137915946) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647185) (lf 3424633) (lf 972865487422292000) (lf 647185)) (node (lf 16040452267) (lf 1080989262411497496) (lf 16040452267) (lf 16040452267)) (node (lf 8043744303020015894674) (lf 1080987063388209204) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 110621361578709332299202606) (lf 6125057697579801018376) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 14228299922) (lf 116557292929064) (lf 12348883024) (lf 14228299922)) (node (lf 1531963) (lf 1116998268757737500) (lf 1531963) (lf 1531963)) (node (lf 12691900403601495457816) (lf 8043744303011894837332) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 2040055) (lf 7010483400919983849484) (lf 2040055) (lf 2040055))) (node (node (lf 12819095707) (lf 1035933476472012864) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 1026926274868150312) (lf 13624713411) (lf 13624713411)) (node (lf 140202699612375) (lf 9372063014101892137072) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227925) (lf 8191093040436098662420) (lf 3227925) (lf 3227925)))) (node (node (node (lf 13221601413) (lf 3211609) (lf 972859988790345750) (lf 13221601413)) (node (lf 10994520702000933650442) (lf 125351036878872) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 121509793849485) (lf 981886979388424244) (lf 121509793849485) (lf 121509793849485)) (node (lf 62129454243941) (lf 134706147819630) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1433735) (lf 9328361496) (lf 8191210142822503530532) (lf 1433735)) (node (lf 106114751783085) (lf 126450682626076) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002018649834406084) (lf 8855301948771138011194) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203773452495) (lf 8781397851398063046664) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 18143619768341) (lf 139646432772107) (lf 111057654382666) (lf 18143619768341)) (node (lf 532533) (lf 1008926169741606940) (lf 532533) (lf 532533)) (node (lf 1558297154224275482) (lf 8855473099850629562452) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1121531563521802424) (lf 891789699013197836) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 87046201075363972919787536) (lf 1117010364661170262) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 11953940565911115702276) (lf 1080981565829988392) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 53332287299617) (lf 1103478675124649996) (lf 53332287299617) (lf 53332287299617)) (node (lf 3211553) (lf 972878684514615316) (lf 3211553) (lf 3211553)))) (node (node (node (lf 79790579942186610048679940) (lf 3440993) (lf 7969786158045244817434) (lf 79790579942186610048679940)) (node (lf 3288702989) (lf 1116998268757737496) (lf 3288702989) (lf 3288702989)) (node (lf 6375989323) (lf 1144019866924613684) (lf 6375989323) (lf 6375989323)) (node (lf 15906660555) (lf 7305541231908302716936) (lf 15906660555) (lf 15906660555))) (node (node (lf 5436219409) (lf 131950455947288) (lf 909828290939273254) (lf 5436219409)) (node (lf 3557187603) (lf 1144008871808172060) (lf 3557187603) (lf 3557187603)) (node (lf 119311441748119) (lf 8855473085556978401338) (lf 119311441748119) (lf 119311441748119)) (node (lf 16175169712) (lf 5534689831825006821388) (lf 16175169712) (lf 16175169712))) (node (node (lf 120407194820755) (lf 116557561364532) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691405471) (lf 1144046255204073500) (lf 106115691405471) (lf 106115691405471)) (node (lf 999919527894007962) (lf 8855473100950141190230) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 140204243271870) (lf 8191029990041315360788) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 11476967587) (lf 1117019160485757030) (lf 11476967587) (lf 11476967587)) (node (lf 8412670172895966150788) (lf 954857684640104492) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778806307) (lf 1103492969312894996) (lf 6778806307) (lf 6778806307)) (node (lf 3178801) (lf 8191327227616722354196) (lf 3178801) (lf 3178801)))))) (node (node (node (node (node (lf 155653) (lf 3326257) (lf 7010456384819777716246) (lf 155653)) (node (lf 15235080355) (lf 1144050654123114616) (lf 15235080355) (lf 15235080355)) (node (lf 12027736546106338197510) (lf 1035922479140732972) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789603) (lf 1103512760522489876) (lf 15369789603) (lf 15369789603))) (node (node (lf 9731907717) (lf 3424613) (lf 8191093047033168429088) (lf 9731907717)) (node (lf 130303739125901) (lf 1035940071326973976) (lf 130303739125901) (lf 130303739125901)) (node (lf 13893198023) (lf 1035940071326974004) (lf 13893198023) (lf 13893198023)) (node (lf 16040681643) (lf 6051198663690790535176) (lf 16040681643) (lf 16040681643))) (node (node (lf 11879456905) (lf 94567060045852) (lf 1071957877524906022) (lf 11879456905)) (node (lf 12550824083) (lf 117653515960348) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 8265060184905422045248) (lf 119311441649815) (lf 119311441649815)) (node (lf 811059) (lf 6272559594774731063308) (lf 811059) (lf 811059))) (node (node (lf 981886983952621706) (lf 125353654517812) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 140200686117039) (lf 954857684640038952) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101305037) (lf 8412724223781565628506) (lf 15101305037) (lf 15101305037)) (node (lf 3187075) (lf 828747003763834900) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1597573) (lf 3260741) (lf 7010501420816051503126) (lf 1597573)) (node (lf 125355399856260) (lf 3489988632) (lf 125355399856260) (lf 125355399856260)) (node (lf 118760544960648) (lf 8486421102795223040044) (lf 118760544960648) (lf 118760544960648)) (node (lf 1099008066820260036) (lf 1103490771363348516) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 81000834017453136398098442) (lf 3375473) (lf 891800692518862880) (lf 81000834017453136398098442)) (node (lf 4228243499) (lf 1117010363385823256) (lf 4228243499) (lf 4228243499)) (node (lf 6107619411) (lf 1080981565829988404) (lf 6107619411) (lf 6107619411)) (node (lf 15906480301) (lf 6051225685288554807304) (lf 15906480301) (lf 15906480301))) (node (node (lf 7748434236364146507923) (lf 125353654517788) (lf 999895880608383024) (lf 7748434236364146507923)) (node (lf 12819161239) (lf 1080966172666970140) (lf 12819161239) (lf 12819161239)) (node (lf 53332287348821) (lf 8486529200181396406336) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007253) (lf 7969669056758351577100) (lf 2007253) (lf 2007253))) (node (node (lf 2080595991) (lf 1026922978950807610) (lf 2080595991) (lf 2080595991)) (node (lf 869299194036617376) (lf 131948911951912) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 105785658223678075989245982) (lf 9372026976508780085344) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3260685) (lf 7969714097152671875092) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409392645) (lf 3260753) (lf 101165136936982) (lf 1409392645)) (node (lf 57727112241189) (lf 1026915279751708696) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698504387) (lf 8855464070661142249516) (lf 14698504387) (lf 14698504387)) (node (lf 127008828350631) (lf 1103489672657010736) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647215) (lf 3219847) (lf 747687705076613156) (lf 647215)) (node (lf 26941189365801) (lf 1117024657037197336) (lf 26941189365801) (lf 26941189365801)) (node (lf 1531272257522516036) (lf 1117018059967332404) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16175194287) (lf 7305649318299359805448) (lf 16175194287) (lf 16175194287))) (node (node (lf 47830433718291) (lf 123154631229480) (lf 972881979022901310) (lf 47830433718291)) (node (lf 105015911211163) (lf 981901273039798300) (lf 105015911211163) (lf 105015911211163)) (node (lf 136903762043093) (lf 9371909876321398472788) (lf 136903762043093) (lf 136903762043093)) (node (lf 2023655) (lf 6493992581253686394892) (lf 2023655) (lf 2023655))) (node (node (lf 1318945) (lf 1008922873824018516) (lf 1318945) (lf 1318945)) (node (lf 15235342531) (lf 1026932871938015272) (lf 15235342531) (lf 15235342531)) (node (lf 140202699579551) (lf 1103473177297993736) (lf 140202699579551) (lf 140202699579551)) (node (lf 3227927) (lf 7010510426915794632724) (lf 3227927) (lf 3227927)))) (node (node (node (lf 73735) (lf 3391835) (lf 1071939182069088278) (lf 73735)) (node (lf 12550774955) (lf 918836583665713176) (lf 12550774955) (lf 12550774955)) (node (lf 990904631520952460) (lf 1116994970222805044) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 66527500754985) (lf 134703731245130) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 7600842271574581133446) (lf 9328558104) (lf 972867686445547556) (lf 7600842271574581133446)) (node (lf 132503030833297) (lf 837764092583575580) (lf 132503030833297) (lf 132503030833297)) (node (lf 1761367) (lf 8486457139288823463994) (lf 1761367) (lf 1761367)) (node (lf 62129856913457) (lf 8191147077034557440008) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 48929945346057) (lf 1008900883591462956) (lf 1071975465952804952) (lf 48929945346057)) (node (lf 368669) (lf 1080987063388209180) (lf 368669) (lf 368669)) (node (lf 121510733439179) (lf 8486484176279750525014) (lf 121510733439179) (lf 121510733439179)) (node (lf 1941725) (lf 972854492306014220) (lf 1941725) (lf 1941725))) (node (node (lf 123158188531870) (lf 1144034161180262490) (lf 123158188531870) (lf 123158188531870)) (node (lf 125907840311491) (lf 1117015860944044072) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025212121) (lf 1103503963892465676) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162407) (lf 7453367392674450538516) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548871) (lf 3522869) (lf 6125039690877872898070) (lf 548871)) (node (lf 1351717) (lf 102258473926680) (lf 1351717) (lf 1351717)) (node (lf 13893165251) (lf 7084387488397454164012) (lf 13893165251) (lf 13893165251)) (node (lf 1859779) (lf 1103500666028621846) (lf 1859779) (lf 1859779))) (node (node (lf 221195) (lf 3359079) (lf 747685504442744864) (lf 221195)) (node (lf 130303739076749) (lf 981901273039798296) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040714439) (lf 963886874261880884) (lf 16040714439) (lf 16040714439)) (node (lf 130857723052202) (lf 7305577260705321746440) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 1543675923) (lf 9328558108) (lf 1071947978162110502) (lf 1543675923)) (node (lf 1387137825643986964) (lf 126450682724380) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 118211661586583) (lf 8855392024062220468288) (lf 118211661586583) (lf 118211661586583)) (node (lf 2007267) (lf 7231790286609372577804) (lf 2007267) (lf 2007267))) (node (node (lf 2214830107) (lf 136348502523956) (lf 2214830107) (lf 2214830107)) (node (lf 17114325179) (lf 1080958476085461032) (lf 17114325179) (lf 17114325179)) (node (lf 53332690034775) (lf 9371954915616207143002) (lf 53332690034775) (lf 53332690034775)) (node (lf 3482023) (lf 693635711844433940) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 3227975) (lf 828753600967917590) (lf 1204363)) (node (lf 56627600613411) (lf 117653515862040) (lf 56627600613411) (lf 56627600613411)) (node (lf 14497120392) (lf 8412670155297269645356) (lf 14497120392) (lf 14497120392)) (node (lf 1099008066820014244) (lf 134701181108260) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 774698310208405636) (lf 3359091) (lf 909815091028377632) (lf 774698310208405636)) (node (lf 7449600047) (lf 1144034160575987736) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 1026940568519524404) (lf 14295916739) (lf 14295916739)) (node (lf 62129856897071) (lf 6125039683181291503624) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 46731190542357) (lf 139647037456412) (lf 104465953521726) (lf 46731190542357)) (node (lf 1107989974287270054) (lf 954868679756480540) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 53332287348761) (lf 8412670172889455689804) (lf 53332287348761) (lf 53332287348761)) (node (lf 8121147479) (lf 828747003226963980) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375596055) (lf 1116994971229945914) (lf 6375596055) (lf 6375596055)) (node (lf 106115221553312) (lf 918836583665713192) (lf 106115221553312) (lf 106115221553312)) (node (lf 123710025195679) (lf 9371981942711529554020) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211535) (lf 6493992585651732906004) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630814725) (lf 3391829) (lf 7969849206241004863510) (lf 4630814725)) (node (lf 26940786647049) (lf 1144008871808172056) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388921869) (lf 9150620983040286703660) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805189808295) (lf 134702926594110) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1302673) (lf 3408255) (lf 7010555471708161441828) (lf 1302673)) (node (lf 62126769446959) (lf 3489988636) (lf 62126769446959) (lf 62126769446959)) (node (lf 1531272257522401300) (lf 1144040757645852724) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 140203907735759) (lf 6494001586253917896712) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 10256777027746147745798) (lf 126453166161960) (lf 7969903275824812474438) (lf 10256777027746147745798)) (node (lf 104466155389082) (lf 1080980466318344220) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101272277) (lf 8486511196778003169364) (lf 15101272277) (lf 15101272277)) (node (lf 1693419988264484952) (lf 828755799320117260) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 53328528777241) (lf 1117009264881107028) (lf 53328528777241) (lf 53328528777241)) (node (lf 1613893) (lf 1008922871206674472) (lf 1613893) (lf 1613893)) (node (lf 9371954918371161129118) (lf 134699302060040) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3162395) (lf 765693305882492948) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1122439) (lf 3244383) (lf 7010483408616565243930) (lf 1122439)) (node (lf 1417261) (lf 1035930175722176536) (lf 1417261) (lf 1417261)) (node (lf 1062970472097415308) (lf 963875879145439284) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 66528037642281) (lf 134704670769240) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3288473613) (lf 105562176487448) (lf 828755801064947750) (lf 3288473613)) (node (lf 1080961229026328720) (lf 963864884028997660) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 47834326425623) (lf 8412679170193105797178) (lf 47834326425623) (lf 47834326425623)) (node (lf 1657386792662138928) (lf 999900281473581064) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 48930482233353) (lf 102263641554996) (lf 48930482233353) (lf 48930482233353)) (node (lf 69823350956063) (lf 1080989262411497500) (lf 69823350956063) (lf 69823350956063)) (node (lf 122610245066907) (lf 8412724221582542372950) (lf 122610245066907) (lf 122610245066907)) (node (lf 1720444884563640414) (lf 6124994653782087483412) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1335331) (lf 1117015860944044039) (lf 1335331) (lf 1335331)) (node (lf 13758931077) (lf 1144039658134208552) (lf 13758931077) (lf 13758931077)) (node (lf 123709958095064) (lf 1103469879568367636) (lf 123709958095064) (lf 123709958095064)) (node (lf 3309863) (lf 8191246162823429537812) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 286739) (lf 3277119) (lf 7305631311597431685142) (lf 286739)) (node (lf 55528894308389) (lf 119852807454744) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503843527) (lf 9371783753541599313964) (lf 15503843527) (lf 15503843527)) (node (lf 1603338648727339076) (lf 1103472079396962336) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 1269899) (lf 3228009) (lf 792721502327144480) (lf 1269899)) (node (lf 1062944631225090188) (lf 1080980466318344216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12396644407632502292496) (lf 1035944469373550644) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1941733) (lf 666607518621007880) (lf 1941733) (lf 1941733))) (node (node (lf 10403094675) (lf 102263909990428) (lf 972870984980430890) (lf 10403094675)) (node (lf 12819308711) (lf 864793387331960860) (lf 12819308711) (lf 12819308711)) (node (lf 135804116066455) (lf 8265123235300205346880) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023635) (lf 7969660049559096819724) (lf 2023635) (lf 2023635))) (node (node (lf 2214830101) (lf 864793392096739386) (lf 2214830101) (lf 2214830101)) (node (lf 1581121) (lf 105557411659816) (lf 1581121) (lf 1581121)) (node (lf 69825498701855) (lf 9372063002007264231514) (lf 69825498701855) (lf 69825498701855)) (node (lf 3211529) (lf 6125039689778361270292) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3162443) (lf 792716003158392854) (lf 1597587)) (node (lf 10847144904496058220550) (lf 126450682626072) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12175256455500821782538) (lf 8412679162496524402732) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 57731273252903) (lf 134702523793446) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 918828891447050372) (lf 3252619) (lf 87967910199328) (lf 918828891447050372)) (node (lf 16040468655) (lf 1117015860944044056) (lf 16040468655) (lf 16040468655)) (node (lf 14430134419) (lf 1144034160575987764) (lf 14430134419) (lf 14430134419)) (node (lf 69826438291503) (lf 7969714090555602108424) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 83418980732527781374738436) (lf 102263909990440) (lf 1071965575314260038) (lf 83418980732527781374738436)) (node (lf 1107989973884518550) (lf 1026926274868150300) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 66526426865689) (lf 9371972922318135263308) (lf 66526426865689) (lf 66526426865689)) (node (lf 17114800375) (lf 7969687071156861091852) (lf 17114800375) (lf 17114800375))) (node (node (lf 12819112095) (lf 963875882433953856) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 1116994970222805032) (lf 5033746499) (lf 5033746499)) (node (lf 140202833862863) (lf 9150666050922397696102) (lf 140202833862863) (lf 140202833862863)) (node (lf 3326223) (lf 7305649324896429572116) (lf 3326223) (lf 3326223)))) (node (node (node (lf 13221568645) (lf 3424599) (lf 891795196571336726) (lf 13221568645)) (node (lf 10920940892388331929608) (lf 117653515960344) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1495239061920104460) (lf 918836583665713204) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1108012517094375590) (lf 134704671424600) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433739) (lf 117656804573195) (lf 855785095276511268) (lf 1433739)) (node (lf 91880723694654925561987088) (lf 117653515862044) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510599237781) (lf 7896071256936496496698) (lf 121510599237781) (lf 121510599237781)) (node (lf 16040911023) (lf 7453232278088559411208) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429642899) (lf 136348502523944) (lf 999907975907491910) (lf 14429642899)) (node (lf 483381) (lf 1008923970718318620) (lf 483381) (lf 483381)) (node (lf 1794139) (lf 8486529211176512684116) (lf 1794139) (lf 1794139)) (node (lf 136905775325369) (lf 101164465651724) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 87045020344130017658339344) (lf 1008923970718318599) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 11953868503918561476612) (lf 1117009263874179112) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 53332690018385) (lf 1103472078054785036) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293467) (lf 882806691967041556) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1122313) (lf 3342687) (lf 8191075029336124031002) (lf 1122313)) (node (lf 24741897609229) (lf 1008911876090232856) (lf 24741897609229) (lf 24741897609229)) (node (lf 6376005711) (lf 1035933474257109044) (lf 6376005711) (lf 6376005711)) (node (lf 13282196226605860044840) (lf 5460866824533992112136) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 5435957257) (lf 119855827861528) (lf 855785095410728998) (lf 5435957257)) (node (lf 1466419) (lf 1035922479140667420) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 9150566947541339553850) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 132507124990128) (lf 8191327221019652587528) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 85232590831888008332066826) (lf 105557411659787) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732696719070832476190) (lf 1117019159478976540) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 999920078253867162) (lf 8855464093750886432854) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 140204310388927) (lf 7010438369321756573716) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3422871587) (lf 1080989264223535204) (lf 3422871587) (lf 3422871587)) (node (lf 117111747289221) (lf 837764092583641132) (lf 117111747289221) (lf 117111747289221)) (node (lf 1859683) (lf 134702523645972) (lf 1859683) (lf 1859683)) (node (lf 3195179) (lf 999880487445594132) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 8191075027137100775446) (lf 1106053)) (node (lf 125905692565637) (lf 131948911755288) (lf 125905692565637) (lf 125905692565637)) (node (lf 13356277897) (lf 8412580083304722071596) (lf 13356277897) (lf 13356277897)) (node (lf 1603338648727093284) (lf 1103473179177041956) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 42334217805837) (lf 3260783) (lf 855771895499833376) (lf 42334217805837)) (node (lf 3288719399) (lf 1008923970718318616) (lf 3288719399) (lf 3288719399)) (node (lf 1728595) (lf 981902372551442484) (lf 1728595) (lf 1728595)) (node (lf 16175177933) (lf 675614716265152520) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013723795) (lf 116557292929052) (lf 8191246178216592326704) (lf 12013723795)) (node (lf 16577405079) (lf 981886979388424220) (lf 16577405079) (lf 16577405079)) (node (lf 9076770979996205891734) (lf 8486511185782886891584) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1728691) (lf 6493929530858903093260) (lf 1728691) (lf 1728691))) (node (node (lf 2214846491) (lf 963872583899070522) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 119852807651368) (lf 106115691389105) (lf 106115691389105)) (node (lf 105785658228184424664186958) (lf 9371972933313251541088) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 3326217) (lf 7010483405318030360596) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3391821) (lf 909828289865531414) (lf 872488965)) (node (lf 15503581351) (lf 94561490010136) (lf 15503581351) (lf 15503581351)) (node (lf 120410282221763) (lf 8412724198492798189612) (lf 120410282221763) (lf 120410282221763)) (node (lf 108203214782563847118798918) (lf 134702523826218) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 253963) (lf 3449251) (lf 1071944679627227168) (lf 253963)) (node (lf 12819226791) (lf 1117018059967332376) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 1117015860944044084) (lf 1744981) (lf 1744981)) (node (lf 13503584176538181550126) (lf 6272631650169745866760) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 116558232961156) (lf 116557561364520) (lf 999917876880851032) (lf 116558232961156)) (node (lf 4228341787) (lf 1144019866924613660) (lf 4228341787) (lf 4228341787)) (node (lf 12691900407449987498008) (lf 8265105231896812109908) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 17114783975) (lf 7305631306099873546252) (lf 17114783975) (lf 17114783975))) (node (node (lf 14966579355) (lf 1035933476740448320) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 1035933474257109032) (lf 14161584323) (lf 14161584323)) (node (lf 122610245099679) (lf 1103463281693196296) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277077) (lf 738671709728833556) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11074183301) (lf 3227993) (lf 82470352060438) (lf 11074183301)) (node (lf 102816082665643) (lf 126450682724376) (lf 102816082665643) (lf 102816082665643)) (node (lf 130305886871693) (lf 1008908577555300404) (lf 130305886871693) (lf 130305886871693)) (node (lf 66527500755045) (lf 134702925938750) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1695879) (lf 9060024344) (lf 8191246171619522560036) (lf 1695879)) (node (lf 132503030849709) (lf 131948911853596) (lf 132503030849709) (lf 132503030849709)) (node (lf 9003002018649834406036) (lf 7822338323837052616762) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203773452463) (lf 7305676339897124077576) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 13745439023113) (lf 139647305891880) (lf 972888577166475338) (lf 13745439023113)) (node (lf 532525) (lf 1080983764853276700) (lf 532525) (lf 532525)) (node (lf 1558297154224209946) (lf 9150621005030519259220) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1121531563521802424) (lf 7969903243938975268876) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 123708011454623) (lf 1144031962157006934) (lf 123708011454623) (lf 123708011454623)) (node (lf 13758931139) (lf 1117010363385823272) (lf 13758931139) (lf 13758931139)) (node (lf 1585320401457315920) (lf 134702523580428) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3244321) (lf 999900282278887444) (lf 3244321) (lf 3244321)))) (node (node (node (lf 9739988966106397196292) (lf 3490145) (lf 101165405372442) (lf 9739988966106397196292)) (node (lf 97318390292645) (lf 1144019866924613656) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 954875276826345524) (lf 7449731147) (lf 7449731147)) (node (lf 15906660523) (lf 630578719991365640) (lf 15906660523) (lf 15906660523))) (node (node (lf 9731940489) (lf 136348502523928) (lf 101166210482214) (lf 9731940489)) (node (lf 1532083) (lf 102258474123292) (lf 1532083) (lf 1532083)) (node (lf 122610110881991) (lf 9150620990736868098106) (lf 122610110881991) (lf 122610110881991)) (node (lf 974947) (lf 5682263784414951669772) (lf 974947) (lf 974947))) (node (node (lf 120409073901723) (lf 117656804573236) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200686117051) (lf 94561490010152) (lf 140200686117051) (lf 140200686117051)) (node (lf 15101305051) (lf 9371981935014948159574) (lf 15101305051) (lf 15101305051)) (node (lf 140204243140798) (lf 675621314945531924) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12013838499) (lf 1117019160754192486) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 963864884029063212) (lf 1630279) (lf 1630279)) (node (lf 6913024035) (lf 134700107169812) (lf 6913024035) (lf 6913024035)) (node (lf 3211569) (lf 972858890352525332) (lf 3211569) (lf 3211569)))))) (node (node (node (node (node (lf 286725) (lf 3391797) (lf 693636811356061718) (lf 286725)) (node (lf 12013887651) (lf 2684583960) (lf 12013887651) (lf 12013887651)) (node (lf 12027736550504384708614) (lf 1080958476085526572) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892579) (lf 1103469879702585366) (lf 1892579) (lf 1892579))) (node (node (lf 79174032212100) (lf 3457381) (lf 738678306798600224) (lf 79174032212100)) (node (lf 97318390243469) (lf 1080976068271767576) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972619) (lf 1080976068271767604) (lf 14966972619) (lf 14966972619)) (node (lf 15235375275) (lf 6124985639985762959368) (lf 15235375275) (lf 15235375275))) (node (node (lf 11879587985) (lf 94567328481308) (lf 8191246172719034187814) (lf 11879587985)) (node (lf 3557187605) (lf 119852807651356) (lf 3557187605) (lf 3557187605)) (node (lf 135804250415255) (lf 8486421113790339317824) (lf 135804250415255) (lf 135804250415255)) (node (lf 679987) (lf 6493920523659648335884) (lf 679987) (lf 679987))) (node (node (lf 8043618172539877081226) (lf 126452897726516) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200686117023) (lf 1008900880973791272) (lf 140200686117023) (lf 140200686117023)) (node (lf 14832804045) (lf 8486511200076538052698) (lf 14832804045) (lf 14832804045)) (node (lf 3195139) (lf 7010456383720266088468) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1204359) (lf 3342661) (lf 8191093041535610290198) (lf 1204359)) (node (lf 1026915284114751620) (lf 102258474024984) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13289160840) (lf 8855355984270085161004) (lf 13289160840) (lf 13289160840)) (node (lf 1099008066820260004) (lf 134701180911652) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 112709673787525) (lf 3441009) (lf 7969885240535582031904) (lf 112709673787525)) (node (lf 7449468971) (lf 1144031961552699416) (lf 7449468971) (lf 7449468971)) (node (lf 5839151123) (lf 1117010363385823284) (lf 5839151123) (lf 5839151123)) (node (lf 1957999) (lf 6125012661583527231496) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 126450682527755) (lf 96764003221552) (lf 1220629)) (node (lf 16577454247) (lf 1116994970222805020) (lf 16577454247) (lf 16577454247)) (node (lf 66526426882133) (lf 8855473088855513284672) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023543) (lf 675616916899020812) (lf 2023543) (lf 2023543))) (node (node (lf 4228112411) (lf 1035930177937129530) (lf 4228112411) (lf 4228112411)) (node (lf 106115624272048) (lf 136347495333928) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025195735) (lf 9372063005305799114848) (lf 123710025195735) (lf 123710025195735)) (node (lf 3293453) (lf 8191075026037589147668) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3293521) (lf 7305766419586253045782) (lf 2483134469)) (node (lf 26940786663433) (lf 1035922479140667416) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043708269824413548682) (lf 9150611975841031946284) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 135805726941383) (lf 134701986218032) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 81605370723245044590002182) (lf 3416479) (lf 8781397866791225835556) (lf 81605370723245044590002182)) (node (lf 35737416622125) (lf 1144046255204073496) (lf 35737416622125) (lf 35737416622125)) (node (lf 1531272257522515988) (lf 1144039658134208564) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 140203907735783) (lf 738665112659066888) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 47830836387863) (lf 125353386082344) (lf 999903577189777470) (lf 47830836387863)) (node (lf 102816351084699) (lf 1008922871206674460) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101272279) (lf 8265123246295321624660) (lf 15101272279) (lf 15101272279)) (node (lf 2023639) (lf 738667311682322444) (lf 2023639) (lf 2023639))) (node (node (lf 53328528793625) (lf 1026937272333533268) (lf 53328528793625) (lf 53328528793625)) (node (lf 14161633475) (lf 1117004865827602472) (lf 14161633475) (lf 14161633475)) (node (lf 9371954918371161194702) (lf 1103478674856214536) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3277079) (lf 747678907372978196) (lf 3277079) (lf 3277079)))) (node (node (node (lf 188423) (lf 3440987) (lf 6125039693076896153626) (lf 188423)) (node (lf 12550791339) (lf 954865381221548056) (lf 12550791339) (lf 12550791339)) (node (lf 1062962225558880396) (lf 1144016568389681204) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 66528037642341) (lf 134704670638160) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1187857) (lf 102263641554968) (lf 999889284209819684) (lf 1187857)) (node (lf 132504104607889) (lf 864785690750451740) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232775721031) (lf 8855392020763685584954) (lf 52232775721031) (lf 52232775721031)) (node (lf 62129856716849) (lf 792708308187611144) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 18143619751945) (lf 1026915279751708679) (lf 1071978764487688286) (lf 18143619751945)) (node (lf 1564735) (lf 1117015860944044060) (lf 1564735) (lf 1564735)) (node (lf 121510733439131) (lf 8855419057754612645974) (lf 121510733439131) (lf 121510733439131)) (node (lf 16376496348) (lf 5682272796012252938260) (lf 16376496348) (lf 16376496348))) (node (node (lf 1008911880453079184) (lf 1026943869403299936) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 125908377182403) (lf 1035953265466703912) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025212065) (lf 134699570495500) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211559) (lf 882786896194338836) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 155659) (lf 3162431) (lf 6493974572352735019030) (lf 155659)) (node (lf 55528894275619) (lf 105557411463192) (lf 55528894275619) (lf 55528894275619)) (node (lf 14430036163) (lf 7822257251347178405932) (lf 14430036163) (lf 14430036163)) (node (lf 1859747) (lf 134700241584150) (lf 1859747) (lf 1859747))) (node (node (lf 352267) (lf 3408231) (lf 8191102054232423186464) (lf 352267)) (node (lf 792728653582860428) (lf 1008922871206674456) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 981901273039798324) (lf 16040845519) (lf 16040845519)) (node (lf 129757540335786) (lf 666607517010395144) (lf 129757540335786) (lf 129757540335786))) (node (node (lf 1812111379) (lf 102258473926663) (lf 891813892698193962) (lf 1812111379)) (node (lf 12819308723) (lf 131948911951900) (lf 12819308723) (lf 12819308723)) (node (lf 135804653068487) (lf 9371900858127027437632) (lf 135804653068487) (lf 135804653068487)) (node (lf 2007251) (lf 7305577262904345001996) (lf 2007251) (lf 2007251))) (node (node (lf 15944730714125) (lf 136348770959412) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114325167) (lf 1116987273641295912) (lf 17114325167) (lf 17114325167)) (node (lf 69825498701915) (lf 9371972930014716657754) (lf 69825498701915) (lf 69825498701915)) (node (lf 3514795) (lf 7969687075554907602964) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3260743) (lf 8191102048734865047574) (lf 1335435)) (node (lf 56628003282983) (lf 119852807553048) (lf 56628003282983) (lf 56628003282983)) (node (lf 1663051) (lf 8486457131592242069548) (lf 1663051) (lf 1663051)) (node (lf 1892455) (lf 1103512761596231716) (lf 1892455) (lf 1892455))) (node (node (lf 918813498284261508) (lf 3391859) (lf 7969903254934091546656) (lf 918813498284261508)) (node (lf 11879702699) (lf 1026943867054456856) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 1035947767908483124) (lf 14295916691) (lf 14295916691)) (node (lf 69826572574799) (lf 828750301493461000) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46732801155093) (lf 94567328481320) (lf 107764488405060) (lf 46732801155093)) (node (lf 1107989974287270038) (lf 963875879145439260) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66526426882073) (lf 9371900864724097204300) (lf 66526426882073) (lf 66526426882073)) (node (lf 8523800679) (lf 7010456379322219577356) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375858207) (lf 1116994971498381370) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 954865381221548072) (lf 1597507) (lf 1597507)) (node (lf 123710025162959) (lf 9150666049822886068324) (lf 123710025162959) (lf 123710025162959)) (node (lf 3244303) (lf 828752501322055700) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9463472261) (lf 3424597) (lf 8191210135125922136086) (lf 9463472261)) (node (lf 57727649128485) (lf 102258474123288) (lf 57727649128485) (lf 57727649128485)) (node (lf 42336231399437) (lf 9371981911925203976236) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108016365720846534) (lf 134703329247300) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 1433745) (lf 3441023) (lf 7305703376888051138596) (lf 1433745)) (node (lf 62125695672361) (lf 102258474024988) (lf 62125695672361) (lf 62125695672361)) (node (lf 119311307530437) (lf 1117024657037197364) (lf 119311307530437) (lf 119311307530437)) (node (lf 140203907735727) (lf 828753600028393480) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10256777031044749778950) (lf 131948911853575) (lf 108858631127110) (lf 10256777031044749778950)) (node (lf 102816283967642) (lf 1117009263874179100) (lf 102816283967642) (lf 102816283967642)) (node (lf 16711885013) (lf 8855446078252865290324) (lf 16711885013) (lf 16711885013)) (node (lf 206716307161192) (lf 792710505600253964) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 53330676293661) (lf 1117009265149542484) (lf 53330676293661) (lf 53330676293661)) (node (lf 55531042021443) (lf 1026937269984591912) (lf 55531042021443) (lf 55531042021443)) (node (lf 9371954918370892693662) (lf 1103463281961631756) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 3195163) (lf 828759098391920660) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1237127) (lf 3277151) (lf 7305631313796454940698) (lf 1237127)) (node (lf 26941055131685) (lf 918839882200645656) (lf 26941055131685) (lf 26941055131685)) (node (lf 1695823) (lf 981890277923356724) (lf 1695823) (lf 1695823)) (node (lf 13282196226605860044900) (lf 1103512765085892696) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 5435957261) (lf 116557292929048) (lf 828759099599880230) (lf 5435957261)) (node (lf 8855301943827497320592) (lf 981879282806915100) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232641372183) (lf 8486466146488078221370) (lf 52232641372183) (lf 52232641372183)) (node (lf 1657386792259289136) (lf 101164197412872) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 1269787) (lf 102258474123275) (lf 1269787) (lf 1269787)) (node (lf 11732417495893935505438) (lf 1117018059967332380) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 122610245001371) (lf 8855446079352376918102) (lf 122610245001371) (lf 122610245001371)) (node (lf 1720444884563640382) (lf 6272568606372032331796) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2617548835) (lf 1117015861950873696) (lf 2617548835) (lf 2617548835)) (node (lf 15369674949) (lf 1080990361923141672) (lf 15369674949) (lf 15369674949)) (node (lf 123709958095008) (lf 1103472078591655956) (lf 123709958095008) (lf 123709958095008)) (node (lf 3326247) (lf 891794097059708948) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 548883) (lf 3309887) (lf 7453205264187376533526) (lf 548883)) (node (lf 55528894341157) (lf 123151744991256) (lf 55528894341157) (lf 55528894341157)) (node (lf 15503909063) (lf 7896071249239915102252) (lf 15503909063) (lf 15503909063)) (node (lf 1603338648727339044) (lf 134702523744288) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1400971) (lf 3309929) (lf 8781442900588476366880) (lf 1400971)) (node (lf 1062946280693858444) (lf 1117009263874179096) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12396716465226540220432) (lf 1080980466318344244) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1941709) (lf 5903633718300100444168) (lf 1941709) (lf 1941709))) (node (node (lf 12013707411) (lf 105562176487452) (lf 101166881767472) (lf 12013707411)) (node (lf 12819308695) (lf 918836583665713180) (lf 12819308695) (lf 12819308695)) (node (lf 9076798002144061571270) (lf 8486484164185122619456) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2023603) (lf 8191020978444014092300) (lf 2023603) (lf 2023603))) (node (node (lf 2214830093) (lf 864793392365174842) (lf 2214830093) (lf 2214830093)) (node (lf 4362592289) (lf 112155286732840) (lf 4362592289) (lf 4362592289)) (node (lf 52232909938767) (lf 8486529217773582450784) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227913) (lf 6272613642368306118676) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597603) (lf 3195211) (lf 7969786155846221561878) (lf 1597603)) (node (lf 10847144907794660253702) (lf 131948911853592) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 12175256455500754599946) (lf 8486466138791496826924) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 61029808365639) (lf 134701315129382) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 253969) (lf 3375481) (lf 1071944679627030560) (lf 253969)) (node (lf 11745452199) (lf 1144037459110920216) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 1026943867054456884) (lf 14698569923) (lf 14698569923)) (node (lf 13503521126143398363182) (lf 8191075019440519381000) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 10000416900) (lf 105562176487464) (lf 111063023288394) (lf 10000416900)) (node (lf 16711688377) (lf 1035933474257109020) (lf 16711688377) (lf 16711688377)) (node (lf 66526963769369) (lf 9371981929517390020684) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130791) (lf 6272613637970259607564) (lf 16712130791) (lf 16712130791))) (node (node (lf 14966595743) (lf 1008911878707740736) (lf 14966595743) (lf 14966595743)) (node (lf 5570617411) (lf 1144016568389681192) (lf 5570617411) (lf 5570617411)) (node (lf 140202833862815) (lf 9372026979807314968678) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178773) (lf 7453223277486374420500) (lf 3178773) (lf 3178773)))) (node (node (node (lf 10000375941) (lf 3490135) (lf 7969903249436533407766) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 119852807651352) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 121509793849541) (lf 954865381221548084) (lf 121509793849541) (lf 121509793849541)) (node (lf 1108016365720617126) (lf 134705074077790) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1695883) (lf 136348502523915) (lf 101166076461092) (lf 1695883)) (node (lf 91882494582086001678942224) (lf 123151745089564) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307415701) (lf 8043645209526441345082) (lf 119311307415701) (lf 119311307415701)) (node (lf 17114718415) (lf 8191102041038283653128) (lf 17114718415) (lf 17114718415))) (node (node (lf 14429708439) (lf 136348770959400) (lf 8781650087062056714310) (lf 14429708439)) (node (lf 483373) (lf 1080981565829988380) (lf 483373) (lf 483373)) (node (lf 52232909840411) (lf 8855464092651374805076) (lf 52232909840411) (lf 52232909840411)) (node (lf 136905708437720) (lf 101164465848332) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 87046200935750735069642768) (lf 1008923973335646294) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 11953940561512599404548) (lf 1144030862041055272) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 53332690018337) (lf 1103473177566429196) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326235) (lf 891813891221798932) (lf 3326235) (lf 3326235)))) (node (node (node (lf 22541666164741) (lf 3375457) (lf 6493992588950267789338) (lf 22541666164741)) (node (lf 3020251149) (lf 1026926274868150296) (lf 3020251149) (lf 3020251149)) (node (lf 7449747535) (lf 1080969471201902644) (lf 7449747535) (lf 7449747535)) (node (lf 16040960203) (lf 6124949611188743929864) (lf 16040960203) (lf 16040960203))) (node (node (lf 3288604689) (lf 123154362794008) (lf 882806693175001126) (lf 3288604689)) (node (lf 3959857203) (lf 1080958476085461020) (lf 3959857203) (lf 3959857203)) (node (lf 122610110882003) (lf 9150611983537613340730) (lf 122610110882003) (lf 122610110882003)) (node (lf 132507124990128) (lf 972852293282758664) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 85232590957989897477251082) (lf 105562444922932) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12953575611) (lf 1144040757645852700) (lf 12953575611) (lf 12953575611)) (node (lf 999920078253801626) (lf 9150611998930776129622) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 140203773386943) (lf 675621313334919188) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 6644097059) (lf 1117018061242564708) (lf 6644097059) (lf 6644097059)) (node (lf 125907840311429) (lf 864785690750517292) (lf 125907840311429) (lf 125907840311429)) (node (lf 6913040483) (lf 1103486372243030036) (lf 6913040483) (lf 6913040483)) (node (lf 3244331) (lf 81370840432660) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3178821) (lf 720658410730946582) (lf 1138821)) (node (lf 94569074278532) (lf 136347495137304) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564253833) (lf 8486367059599694495788) (lf 14564253833) (lf 14564253833)) (node (lf 130307497681061) (lf 1103478676735262756) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 80999653353768227677749252) (lf 3285391) (lf 7969849211738563002400) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 1026938369496236056) (lf 4228259887) (lf 4228259887)) (node (lf 5839167571) (lf 1008923970718318644) (lf 5839167571) (lf 5839167571)) (node (lf 16175177901) (lf 7969669054559328321544) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161207443) (lf 116557561364508) (lf 891809490222497840) (lf 14161207443)) (node (lf 12819259559) (lf 1008908577555300380) (lf 12819259559) (lf 12819259559)) (node (lf 9076798002144061472918) (lf 8855446067257749012544) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1108019663920054450) (lf 828744804203675660) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 2214846487) (lf 981886982408585274) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 123151745187880) (lf 106115691389089) (lf 106115691389089)) (node (lf 105784551419033653416149022) (lf 8855473106447699329120) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178765) (lf 7305631310497920057364) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3178833) (lf 101165136740374) (lf 1409359877)) (node (lf 1035923583015338118) (lf 864785690750451736) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 13758980291) (lf 8486511174787770613804) (lf 13758980291) (lf 13758980291)) (node (lf 108203214782563847118798886) (lf 134701583564842) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 385035) (lf 3473785) (lf 6494001601647080685604) (lf 385035)) (node (lf 16040452263) (lf 1080990361923141656) (lf 16040452263) (lf 16040452263)) (node (lf 48933972369429) (lf 1144037459110920244) (lf 48933972369429) (lf 48933972369429)) (node (lf 16175194343) (lf 6493992579054663139336) (lf 16175194343) (lf 16175194343))) (node (node (lf 116558232961156) (lf 117656804573224) (lf 118759604682840) (lf 116558232961156)) (node (lf 34638576050203) (lf 1008918473160097820) (lf 34638576050203) (lf 34638576050203)) (node (lf 12691900407449987481624) (lf 8412679184486756958292) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 17114783959) (lf 720652911562194956) (lf 17114783959) (lf 17114783959))) (node (node (lf 12819095703) (lf 1116998269764829248) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 1080969471201902632) (lf 15235326147) (lf 15235326147)) (node (lf 140202699612367) (lf 1103464381204840456) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326229) (lf 8781388850795878055956) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13221666949) (lf 3277145) (lf 8191327228716233981974) (lf 13221666949)) (node (lf 11745468587) (lf 131948911951896) (lf 11745468587) (lf 11745468587)) (node (lf 121509793800333) (lf 1026922976333217844) (lf 121509793800333) (lf 121509793800333)) (node (lf 57731273498665) (lf 134703328591940) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1433759) (lf 2684551179) (lf 909817291662245924) (lf 1433759)) (node (lf 132504104607919) (lf 136347495235612) (lf 132504104607919) (lf 132504104607919)) (node (lf 9002984002601856041108) (lf 8486421110491804434490) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9372026984762097385646) (lf 828759097586614280) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 48929945346069) (lf 94567060111404) (lf 118754235842640) (lf 48929945346069)) (node (lf 532509) (lf 1144034160575987740) (lf 532509) (lf 532509)) (node (lf 1558295504352788506) (lf 9371981933915436531796) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 136905573990584) (lf 999876089399083020) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 123708011454609) (lf 1008926172358901850) (lf 123708011454609) (lf 123708011454609)) (node (lf 14295802051) (lf 1026940568519524392) (lf 14295802051) (lf 14295802051)) (node (lf 1585320401457315872) (lf 1103489670241091596) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3277089) (lf 101165002719252) (lf 3277089) (lf 3277089)))) (node (node (node (lf 9740061023700435124228) (lf 3514795) (lf 8191327230915257237530) (lf 9740061023700435124228)) (node (lf 97318390292621) (lf 963882476215304216) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 963882476215304244) (lf 6375989319) (lf 6375989319)) (node (lf 15906463915) (lf 5534689829625983565832) (lf 15906463915) (lf 15906463915))) (node (node (lf 10805715085) (lf 136348770959384) (lf 972878685722574886) (lf 10805715085)) (node (lf 1466531) (lf 105557411659804) (lf 1466531) (lf 1466531)) (node (lf 135804653084887) (lf 9371981919621785370682) (lf 135804653084887) (lf 135804653084887)) (node (lf 974931) (lf 5903624713299868942348) (lf 974931) (lf 974931))) (node (node (lf 120409073868947) (lf 119856096297012) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953575599) (lf 837764092583575592) (lf 12953575599) (lf 12953575599)) (node (lf 14832853205) (lf 9150666042126304673878) (lf 14832853205) (lf 14832853205)) (node (lf 140203706269886) (lf 6051225691885624573972) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 15235063971) (lf 1144040758518464614) (lf 15235063971) (lf 15235063971)) (node (lf 56630687883331) (lf 981879282806980652) (lf 56630687883331) (lf 56630687883331)) (node (lf 15504023779) (lf 1103500665894404116) (lf 15504023779) (lf 15504023779)) (node (lf 3244337) (lf 5903651740395191353366) (lf 3244337) (lf 3244337)))))))
set_option maxRecDepth 524288 in
private def p40446 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bce1da8436a48b491406352f18546485a41bc8c5106d4bbe04b82af01c91eae03280c70f56230c3c9807f000e4b02976c2e501c94bae08381e2a5d31dac2d25247818e491c0a552e780e20ac4072408381064b9692f81daa5bf069c04692dea5c7174c24a52e18ba6126296fc11124b54b7606882f0a5b700f405152d98f2e1fda96bc24705b246f490b52d588e201941da8404a5a7019420252d1818e1eac461883f092d01f6032800900f91ed63da80c6a59f1dac1ba52cd80ca05840a552cb8bb2462a964c79710854b1e3c48408a50b058494252c58f56031a961c0c70f56230c3c9807ea58308a411952a5a54a031a457c8c7115e1c2295fc83f09294af607892bb80ca020a95cc0650486010403d52b7867e0dba95ac7970ffd4ace9088082a56305840788247053a1fb2957c06500f94ab6032804300f94aae1cc82d8a553176424c52278336033406f876b0d760dcc370839505e11fb6032924d10e61fb41188015000e489a926c0650f361f249265245a48a08da953c76b06e54a963d88815913e2052916c0c7245a076a91ac01b018e48d43c347f990e61fe2951c06f038214040ac52a1873e0ce294ec1a7011a4a72411c8b510454a7e0fd82929067206c419529d86de05cc40b88730fa91f963f280c6a5370164141929983f6087a3d6c7ad018d4a5e1d18338a317031c24c918b0f554a5615a86f28f7300fc03280f1031201f43dc8132a5270e7419a529180ca03a404f807d251f1e5c3d14257867e095a946c4a50b1a156a945c58d1b394a2625084c4a50f023c12b528580ca03c40cf81d502924a0e3e287dca50301b40289208a38701b402891c2a4ff212440d87a88f4f1fe443987a6a4fb040414382e8a4ab024c080828724a91fc645587f0a4f7033406c924aa4f3128429a91fc8f1f1e3c4285277a39a177a93ac7290e9d49ce4668865918e2192938c7c50fed49be2ef91cd0ea122ee45e88ba8f671ecc063485790ae21fc469484d918e2132936c7310b221dc2935c65d230d49a607f920e9193232c46491f88f731ee446287948f1703f43c5526783f2087a572c35515c91fd606392350fe91fce46187f2a4cb0d54605526383e618ec11c5261916a1fa292fc7dd0f2f22d43cb525d82c2075292dc067018e491c0a847fd8fea1ff416b47a1918a1e8292cd21305ad495e8ba8880a43b185c384921d1101495602c80aca4a323143fa5245a48a1fa2920c06924a11f963d588c30f3d1e2e049804f01591e2641980c70f161ed23c2c7e50fda1e143c48793106249023d7c7af018d4906920807ea4a7031c20287af105b22d4416525183e608ca927c3b509de102a926c07b000a05223fec8c50ff9492e0288086a493490c06347c5916a1f12923c7c5248b22d43d752438f6246dc0a448038f12200a920c0090809483e049920e8f83230c3e0523f80ce01040788161247b01ec908c0c724221e4a3e9c89f0fa5488e91187e4a47706940a45239857a0cc291bc8c30fc91f3e46287ce9053230c4145235918a1eb2919c3a1072548c63ec81d6a45f03dc0ea80c7245b48443ec4185812a0612915c0cd05d148a607e80868f8f1f1c44f87eaa44f052403d92258f82488e4618792a4431f6c90fc8c50f71487646588aca4371e243f6521981f20752114c7ed018e1e243d942218442008c1144187812a061a90bc1f30461061e08d8186a42b0b54909c0c70ff6484646187aaa41f015c056520d80e20af40fc823e91532344376878d8f1a22a28bbd1770e99482e0128037043d48260818086a40f02540c3517b8e5245ea902c6c70ef5480e39283e90b0e136a900c203040a1c7a8ffc7210a9e1d5a8fec4c710a21d443c7c78f11811e463c888c8a3f707342ef51f98e521dc28fbc8b9100f231c40347918f2222dc3a851f581c6173a8f9c73b0e420cdc3ad51f1a3ce177a8f7c7290ea147b68d98038a3d7177c24f887b109e131a8f4c1fb00b2088a8f3c84d118e21e28f2c4a50ab5478e25084c6a3c316043b3484f917a213a8efc7350ef5477602e822290c7218c46588b6a3b7041c17451d98e421d5a458c70910ce22f445851d789e2212c429c8cb10a5475617382df01c9474e15c826aa3a31a5c2c0844108c522963b686eb1192232c45251cf8e9a17748e6c8bb117a21ea8e5c7230c4a1d9426d51c9893e13128e3c5110a1204928e2c06d2387041404351c1822e04da28fc3c10a3d46fe0898136a37b1f9446187fa901f230c40751bb81a203840f151b9905e46de44f87c6a36b035c06e8038a36707f40ff871ea36301cc3ab87370e7210628d7c1b303c146b637986fb056a46ae24780e4a353046425d51a78b0a11a28d2cffb1ef613ac7f651a3836e17223aec7370eb94686081919f8366078a8cec103233701b40434869918621a28ccc113027107ae2c2846c83cb07ac06681e48ebf15443af51978d4a1d9a8cac7210ebd464e39087350eb546461d182f0a31f12548c6c8292317230c41f45cb856a1b7a28fc099090a111a28cc51f0e2a14622e3c5cb01c2171a8c4c20104d5461e3a78617230b22e4441c8c71105460e38791818d4a45fe2c28766a2fb06ec197517b8e9e45e63b79177916e45d646588c8a2e71cb42978750a2e3048c0c1516fa2de353c2938d6ea2df14ac2988d40a2db12b42578038a2d716348b4c4a50ab1) (q (ReplayFast.packedGroup 6 0x4fe614f83990f66205c1b753f7808610149fad2fb255d4fce2be85850306008405753f1809e02ba9f7c5b9096215ca9f6c1b9023606029f5c56d22e14fa637186310d6d4f9e39f877aa7cb027c9c081d6a7c706ac0a453e1896215f42d38572a7bf04540d88180a7bb03bc024845101454de634a9378a7b706040c281230ae51ff613781f10ff94f660d983a103d14f5e2f58766a7ab13a40a853d3808201fa99bc60f266d4f4601a8117023210649e7c6410c8e1c7a9e6c10724d2015c14580af02824f2e2c393c98e4a1d9a9e3c5b10bd94f162a88338a7870c4c18e83c3878a0f0c38f53c19066100a3d8c08f054a0cfc3d853bf8b0a118a9ded22304654eee3668778a77316340eb52b983de4ae49dbd22304614ed61b08132a767122c20c53b188ea21fa9d7c73f0b621df29d6c03d08a24abc9d5d28f01414ea63ce884909314e9e34b868ea74b00848cd52318f8248c29d1c6010c494e86360868ca73f0ad4174531780de4c5a9cec2a70f5d4e6e23b887ea7331a743b3539785fa0d3a9cac2e927270bc434f829486f70dec07251ab838646aa9c8c6df271f181c34752038a8612a4901538d8bb612529c5c3b108054e2636180e4a70f13940ac53858d6e4e0e40d87eea7031e843ed537f84664df600c8404a6e3123c9b8537b853a18cc37286b6a3570b048d553798c021a3a9bbc6070ca94dd6349868ea6e7497c0eb53718eee4d729b6c7bb0f424db29b7c45101414db60998361013d4dae2ed81d6a6d31f1c11c53678012100a9b2c7210ecd4d8e2eb84e903ae4a0c0a5536189de05429afc87f24614d7616086dea6b7130c09a535990e61ae29abc3b908314be693092f8a6ab13943178418851b0a343b35353867605ca9a8d1b3044d4d3e03f934da4464bc29a5c79700fd4b7e07992dea693014c8cd53478c6a4c8e1d88404a63f1cfc3bc5305891a03923fec29b0ffa09621dfc6970ecd0ef61df83bd0e3d4be60d484750f5d4bce0d4887ea5d301ec912923aa5bf1b9c23b8496a5b71cfc2d88778a5af01448cd52d390fa1772199c33302b14b360b0923aa58b494440843338e8e0cb2195c32b0e2e0cca913c483244d020e0328082a583022c98252b180d24b02922c06924894aae07d9300a55311e497c5291853a4b5a3c2c06b0f0948fe0cf923ea4c701a49914257811e095a927c0f50929492e23a92a8a3630a7c95548cb81224bca463c48325d1231615492de918701ac93148bd88f6493a3dcc10f0f7122d6045929091671c848d848ad833e4c7a455c19f2599228e0cf92b0914311cc969489f81164b6a3afc7210ebd01fe032807e80f7019403d408180ca02020b9c08d02e508c603482308147022c0514259811e09620bac08d02e905e60468178880f01ac203440580d6101204fc08b013d10ce0488432880701ac201440b80d6102a204c06b081105de0468176846b01a411a423980d208e2119c069046508de034823682a3019c0a8414b80ce052a0a6c0670299053e033814e8293019c0a44431812210c221ac0910869028604580a0814b022c05244538922114a12dc08f04b510de04884368eaf1c843ab489b80de492a42ac8bd10a9221645e8884907b231c41e4895916a225242ec8b510b91f8e45a87e28f7722d43dd487f91864b123c1c8c30f0520d6461889a903b230c41a480d903a203243ec87f10f9214643f8850912322ac44848879156221a3c3c8cb0f0d2236465888c9037206c45148999036226243ac81b10e9218640d88609093206c42448279036209a439c8731141225e439889690df227c437485f913e217a3efc89f0fbd006e462801a90432314410470991661c223c3c8ad0e11006e3c3801a8f071e0c00d5345867e069c152836ea5e301a4978523b8222019c91d5339833a4ce28e9c09723a51d76390875ca68701748e044478132111a05ac093016902c604980b08c4f1c8c313423f80e208fa135c09704d5462604b918889bb1c9426e40af812602ba056c093015902ce04980b282b301bc0ac46258e461892316c7230c5918a639186288c571c8c31544e38e4a138a26fc72509bd136e39284da89c31c9427047598e421d623adc7210eb545c604a9170830702540c14181812a06029a0c73723b14cfe3ee81d4a41301bc0279208a67b05b40eb533b84da087a99cc08d021e06240b940838bb6020a99bc60d00714cd634986faa6671a843b353318d4a0a423abc54b0e721d5a997c29f01ee0e6416a5229809e01bc91452a58d4a118a2cbc5990b2e4a941ba532d80ae04da995c1b70bd2078a994c5e903c910660398418a64f13540a053258b9a173c2588578a56f1a641495217a49a205e43988168fd30aa403481a7256e1fa490b53238552069c19f921706ea1fa63f488b5102520ee40d883a8f9b230c3e6532186a62c7298fc10d02b6052298ec03507f54c6e0ca81d6a63308548c353178366039298ac03707f54c4e0fc8224a62307e411147f5882e14723d8c7f504b5031e3d880c6a61f013c0369228a61b014c8ce530b80a64712984c04f23894c1e08280869a6313bc69840878052008c04353058fca028a981c06f02b2008490447bd913e1ef2921c065018e019492153018dce125a97fc39503d14bf6047925aa5f720a43c952f980ca02443c492d4a5ef1f3c41552d780ca4b5a97ad28303b5) (ReplayFast.packedGroup 6 0x4d2c4215579904620e2348c6070d2155de07080d103d155d636986070c9d55ce22c95718776111aab7c10f031e05d2ab6c7410ef552c615080ed0f5d1f562b6920682e70cfc13887d502e6001400a94b08fab1f543e987f90f4a095c003809e82f3155c0bc52cf835e0ab496754b1853652c2ab5c1a502220542ab4c067035a1ecaab3c3c90e3d55962b7851eaac70a8c11c55618356054221cc58108724fbaa8dd51b0d6d557e1ad8c62aabb1a0438f555b8a8e17b2aacc5b10a8217b2aabc6d10ef555560ac833496935554aab8a19025e2d22aabc12b02622a42aaaca5b161604b4649498391b223bc09888e292f325e4484812f123925e6096812b12f1251eaaa89470422260aaaac217042624c2aa9c06f02b200b4072555180e208fc01780e4aa9f22e44418614aa9b1b1c39e8778aa971cac3a6554989525152aa3c705061955163a083830ef947de3339545110e185c37e87050e9e47dc1865545901222fc18687010e9d550e0da82b8aa831ca43a6446b888211aaa9fc5ff0c4954f6300825f0d1554ee3a38516aa73163c2ac551d87c20fcc01c531d80424c729c7c099012e4e3a9dec2c30dd9229e1068616910b22144534963a77a01fa4b0c9612a3a258aa9bd1111eae09c488b55359096214c2795519825a5462a99c12d2a2d481639e9204aa63084c30e552f8e6e1d62a81c5492a0525861ab8960aa4b1614a92552d8132024c34b8468a7431a4c9d047098e1254ae42884c4aa531a6c3b3476f8d4e1dbaa93cf9b1f0a062c78455258d3a3cda4b0c35512c1548e049809705260a3c351950aaa43153426d551f910e20227c1c093012e0b8c7c1551d86c225c23fac7430fe9516e2c1854128b5546e43987b2aa2b15f40f14f378132024c2344f2b812e3cac79b818b031e3e5a79bcf2b0126025c78281891e6d25ee336874e923f19a430b490d813202542bf951491cb243448f88e5026223c248fc12d025625ea486c8db121a04bc48f55199ece3bec0c58f68aa2f127c29484c6aa2b12ac2bc5513803e00bc10f55118cd2255a794c093012a419c7c081931e51543e049801f012e00bc3b39069a7fe0a527c1c69f05253cae0498097012a3cac83481931f05504623c9410aa1b0a54a85c01f005e08929d0c099012e4e82a7fc66b0cce254a797cf2f1e7753fc7ce818f1e753cbe797906caa13163c2ad5507807a4abc947889eaa0b265c1ad8970aa071ce43ad4f338326062479955018d821bda797cf8703263cbaa7fc18903163c2aa7ec18f1e8153ee15b8201047d53e695694f7a44a0522a7ac2b129d953ce02d80b0a9e3081c104871ea9df023c14d87b2a9db07e411f54eb8bd2173aa74c10707460ba2a73c63b081153961299102a9c70aa40d787aea9c305940a754df8baa168aa6ec10104fe02c2a6dc1bb068a0602a6cc72f0edd535e08394d5836a0392a69c10729a306dc07254cf855e09f4a66c1fb04d5532e46488b6a993103c01c54bd80de52f2a63c44d08963c32a62c6ed29871e3445f53f5a7ea100aa60cf1502ca3bea939d2730ab552fe3488697088d52f60398518a97703fc789540d88e6503420454b9807a52de22680a0a96b155c21854b184e252c2a59c05d027952c604f87a7250d52be15982e8a95b4b2424b54aba51e027a9adc04b26b50ae604b82b901c952a634b868aa94f04340888efca94b0484903524780ce491aa51c06100715286304949f8e8a1c7aa4ec2e10d4a02a4149549b853607c41378258a93312043188404a92f1b9c16c549585620bb2179c10101610bae17980cf05d5524e1bb82fd06915246a489493174e19a466254938cda199c5d05491999e2e943358cc2a91f52242c8884b22ea1db260acc6706c23052a46c52523d5522e2fb8616a913127c29284c6a90f139c263484f893e213a90ec5f7243952162c8926d2907177c43e88d2909f149493684c7109e233aa40c58309b551fe39d8758828304540c0413b8282008409d547d8e321892a3dc4ab09b551e63498766a8ef1a6c37d54758d321d9aa39c58f0bbd51c62bf84ab09b94f8622093e0a8df213444186150e061312a36c49f109a1312a34c69528d151ae25584e0a8d31c8c3b354678e8e1482a32c747065d518e1f794618952137aa2fc5910a56177aa2ec3ef09c5516e25484dca8b309941a751fd8a4e47f2a2bc6010d1150ee2c0943aa3970fbc8e554558e8e1c7aa29c6930de515762c7855ca8a30ae41c9544f90422102a26c58128971c8c999544990f221ec42688bb098e1bfc3a8544783a6178aa22c3cd0c29510e3028603007151062558572a5db0b74976543f8d9e0392a1ec6950ecd50ee2208572a87319dc3b3543785c60eaaa1ac70d0d1550ce132868aa8630b8c37d542f8c02189a4c4c2650691249e4938363131150b617186f6a8570244045845589221152a14d28d10ce509e45d8750a84b1cfc3c0542380d220c4416921b0f5e00441195421812211f443f541f812603fc072541d8042087aa0dc5810af14e060ea9381013d506602d80aea82f0cfc1ba541580ba0892a09c7a110553d3e07a80e901e63d3aa08c3b5281f1014a06d2fb00fd502e0d893eaa813019c27788bd23720542a03c04500ce03aca0188ad280b1f043cf54038326027aa00c29f07320dba9ffc72304494ff602180f304a601fa9fdc6070d11))) (q (ReplayFast.packedGroup 6 0x1262b09c1ef055208c29f8c0fd27e14666028919895d32ba457983d115d558460fd8222ac1f12ac2ba560d837a0502b05c0ef08ee4b02b04c60b007145de39491770ed9581e1d9844b0861581607494ab00f5580e026861307ad5806243856f0b9957fe34b860d087e1a22afed5fd2bfe2b8c10a8af2abff08441098b0aabfb2b2c56c8217159957ee174869f05e15456a8a8182abf3041c0f055f7804a04daafac265052157ce158823eabe33f3c745930b1f5d462e14f80fb0dd2462aaf7c05b015957b6228804901de11cc1d895ed271620ac416882110860f542998494abdb114402480ef0a5214b41ea944f09293546294852d0a5e3542af5c82d0805553e39585f72a9e1d3aaf4d5e9138a14ac4e155e98a62149c4eb4f3d8bee197479e874eabcf23dc039806f0a4a14c447988fd0a32162c264557d8c7655f23f1c0cb003a02b210cc7a30fc60862af2c58709c1578e387870b0a415786350872322fd1e463c8876cabbf1afc32955dd8ade060aa77c21f0c554a1e94387f929dd4e060759380abb712ec38f4f358326062479a55d9899223f2aebc7150e3a0cd2aeac1ad09de052aae9c35d05ad57461af82d4ab9f160423455cd832603ac05055cb8e8e0cd29ccc5852731118613c80a288bf117c23055c983de08c2ad5c6a90c795666396875092430d8c490559589de275aa07c1f3256149061519240a573090c95c51f1a99649d28aac69f0ecd41be39a91d8a043058c0cf81daa01b1d04aca49ad86aa26b20fbc36913421d1cac941f583ee07d43c34f3d8f0e22da798c82f105a46dc3d7800f02953b9e2ff86269db31c64389851c9d6f3b9c76c4ead85521fb232bc98d06c624a2329c6570e26194a744c19f1df5118623087669d0f3a1c837818f1e793a1e0c981891e613a06394876c9397110434449bb876a10c249fc57f0ecd24de0c58e8091db056c2ef45e190fa177a264d5b30a9656cc2a785e111da24dc49f815d02c20364add80cb03d256cc291807300da009c00e8427079a26ec264813d2b4224ea264c49f23e213224ddc027003a04f4ad08942926f24fc47685e102ba0584ad9852300e601b44eb854f084e270c1e685df23ce13323c2c019000e503a2f0c5e1127e03d406c95bb019623b40f495b301ba01cc038806f126e407480f9015201a173c12584730c6a1e1411b82ab055240843bb9012926f01c40378027003a059c2a7813d1efa3db41258936927f23b4ad9806f00da009c00e893f0a9e04f44bc8e7e927f0364add80cb11da07a4ad980dd00da24fc75b91550b9e01b475c80731d6201c4756863500de26ec32a86570e361ddc19a49bb804e00744a5854f139604f44c3812f2b4124fe06c95bb019623b40f495b301b601cc038806d004e00740ad854f0e7604f4ad58e951d0e3a34acc8635126e092474482f1127e26ea476d5b32b76148c039806d11ee23b42a5854f084e23cc47783cd093e131442688790bbe073c46c55c78d361892ae2c043255e0f5cae1c8210f29570617183acab5701bc03695aaab7f1e4c4148402ab7b504c050407780ee48d2addc73b066e1d62adbc2252b6b1a8c3b355b380e601b421553f787624fda4dad2b505ad17864da91550bc24762ad8c0dd01b201cc03785cf2b621732ad7c07300de12a428e515581ba036439c95ae936b56cc19b85e122aa01bc82f89b51d42036406581e921720584038910911ba092c8b151558bc226d48aa95b52b6d56e641083d4ab6f3a840378071205e036406581e9203a05b446e824b20c556d619b95b2a2ab26d427585e11d42059446e807100e6441c12591549d4301cc037806d1dea3a842758ef2936b56cc19b806f0bc201cc28c89b506b625f2ad9c5e1232956c6258851cab5f1cd42e755abab5256ac745806f00da56b60ad8e9aab5701bcad4806d1d5d56a6ad4816102ce3dcaad4cf9b02ba40424ddc9bb03a627a23e3c2390f8e054274ece9d02b63a3aad3c4d50ecd3a4e037806d1d423a4c75b55a5866e07a2accc0d901ba173c013801d027a01bc03695991d423a4e0ad8e92ab3301bcad281671ef524de4a181d3126d1786a3f85e101b203742a585cf2b32153c03680cb00de009c00e95a71d420cdc0f4901d02ce04f47bd55a78bc2036406e854b0b9e56642a795a5066e036406e85cf019601b4013801d03d23adc0ad813d1d25569606c80cb004e00740ae8161066e07a409e8fa6a2af56948aa863322ad569631a863b22cd568e0399130ab335664a3f559b8ee24b4e96988d2ab33566419b88ec9dcf0904773559782c2059c7bb493f80e601c436386568bc3564429187570a9e565c46e893f128624ec19b893703a6178443c884d2b0e24c2acbc735066e565a4cdc8e311cf0d54473498392f2260a4b4c3551335251e4a3895f042208544b45597804e007409e80d9019607a4aca959b2b42568c1a99596ab47266c4b6812f11cd5686038806d1f523e541258e82ab37566cacfc9a12b3b0d544c0559bab2e074caccc35b11c5565e4b9899586aa2652acac07100de0e34ac9c2fd0669564639a8758ab1f091c12190caab1b1a8c316558b8bfe1952ac4c07100de0e0c1955587825e522203ec799105e01f420155858d0a1a1c327540183425002ac1c7850465082e38c871d041556060dc850502b155fe0f7957d855608caabdc4952697) (q (ReplayFast.packedGroup 6 0x50b2b96c2fd06a15b96b728516aa5754ac444571dae5a5c72b95c217042a2e02b8ed71d2e555cb61ad83632e592bce1b18af2aecb21cc4184c1986b63062bb1cc7506ba3012bb0c12f098d5d7eb94876c98470d6c611575d86c22bbabadc3d128dd308e1b08c22aeb30d74604575798de0d745ff575581fe02b2ba9c12d14c55d46385870d0c9d5d3e2c285ecae9b13bc78b574b84222f3aba4cbfb06ca2c0ab20c37d2c815d1e44b8830ae275c4c4444b91842a2e42ba2c5910ed95d0e1b28b0cae830d94585488d911a22da935c5f70e5649aab9fc53119715cf61098b98a52b4a5437d573b8e8a0cc2b9cc4b12a755cde2b8871eae6b041c17480df03c15cce1ad8b0aae631d0c20b8516ae5f1cd43bc572d86c22b9ab95cae306ba2bfab94c6a70de55c9e2a891d8ae131cacb8457258d4e1bda57cc36115f1559e1e39566ae47149c2988d6ca9df00dc01294eeae3b0d7cb8e572186c22baa579c36115e55c7e17e837706955c761b28bf6a9df0f241dd94eeae37016405757198962519ab8bc35b16115c5630a91852a815c4e42884ccae230d6c59b570f96020d7c634570daa3a1892b85c21529155c2632e874eae0f0e343a0877ca3d716448f5570587a24722b81c7430c9d5c06211805508554e5e0c19396ac8359043be56ff85fa5bf61c58348adf71ca43978daaadf30d3cb7bc3490376060ab7ac0ab052525be4b7891386c60d54489496f92160d644b756f388b61d9ab61c73f0e3d5ace0e781cb155d3f76b6196b290c73f7459a455f90c6157a6b1c5911ac5509e3949426ade3045409b4cdb86aa336ab77c35318b55bb61ad835519ad5bae62d835318dd34361ad8d0cadd30d6c53e4d1986b63462b73c12f15895b9638c864ea4f304bc93c4d0f86b6343ab71c3391c415b8601a802502795b7e97686f6adbb0d6458356db90a22222b6cc73d0cb15b5e1e483bb0c49082610481fb0c4d5b56586835f18e95b4e33096b91c03380446756d18cc2552ab67c7190e26145ab66c3eb2a7d5b2e19796c98372046c0c156c7879a54fab62c707098d59d61be9674ad870d8c1ad8b3aad83199c37656b396220d7c63c5685ad665a12b5fc8b90e9d5af645c8752ad075abcb4156bb86ce05bc1a54b7b86c62deab5cc72f0d521db2b5bc36316e15ad61af8c6ead630d8cb5856b386c60d6c59c56b186b62cc2b57c36306b62cf2b56c58f0b2234eab55c131025e2882b54c039060a5a9e25a871ead4b12d40aa9466ad4751bc45c56a1826204bc507569f8b1e47c2b4ec06104495a6e1b18b34ad33466c213569781f64b4298cc66b263147f624f91fcad2b04b493c5693804a0892b48c1b107555a3e24486f6ad1b14c426651cda39a1d4ab45c35318cd532ea658750ad1316442ef56878aa217b28fec1310e5a47f2b42cb0f06be31dab41cb1306be31eab40c3f72cff08743154e01917649d26fbce011bee1dac70254d98d525362b3ec1b103c159ee0d880e496670d8c1ad8b32acf304bc0988a16a2ef18d48bb565b91721d32b2bcb152cb53f760e68a7698d73f647cd85d91fb92cb6635836306b62cb2635cb0306be31aa48bc9172cad59de0e98a0aaceb1a143bf567398c60d6458756718e6a1df2b37c115027d59b62958a8aacd70d5450641e78362079ab34c3ed08d9317670d8e710bb239a258fcc5d06c60d5458f4c5d98ba0d645845667acc659961aa83631631598e581835918ad59867d28ff30bb23fea48bc36306b6245a58ac35b06c60d5458a565f98be0d64585565bacb659761af835315f9596e57f835918a55966298853314c1595e484835f12e555ee07a957a82e70a7c0b953e581d64f929b1c1a326c51ec60d387b0810703d4041565581ea5852aa7c65d2a9d41a63b09068ab571cbcad5407d81ea01f2a58c08b2961525e07d9496a9c701a4a71533d81e24cf2a47c731291d537e23a94dea81b03d4a065409835a5022a0bc2a5282d4fa624093e8a7a312349e852ab88ee4aaa954c0f525514a460799290aa2b06c4a8a55f58d3257d29ecc10727b11186023846082f306a40bc446b8b0211aaaa4c7252a914f560d693d4a9cf1204a73536f81de4dbaa6bc2b329ad53ae0db94eaa8070114a0156538d3a1bea9d6c0ef2759095e1528256a49703e492551b181ee46c2b28c4791195231e0d788c691870a9c46148bd80d622f23dcc1670f7122d601e88b4aa43160ca90560788e2581ab00c1bd2c01593e0de95dcab9b0114ae6553d8d3254f2a96c5852a5959360d98158ab03046cac05495820a5252b25c65b291550be34d942e915b019c456489f81d2227aa2bc69528ad1f560de87d4a7d706f49f55189856e4622b24c63b2b05591e247964585760392b21c4910bb9590638b8348ac7f0bf4196563d825e545a48fc215123d58ee2a184daac730e0cab656378cbe084ca45563580660084112563390fe004c20147858f0a08d2b18c71b0ca958be30086950c4d52fea5f868aac5b0584756562b8dde530c3a9562981e6560ab13d225255d58961d195f8a4cf014c93356238762101aac1c7852b05588624781c30eee1732ab1c1f32ac553f61b1836518113cd679a94fd20e5587e2c184dc9b731ccc39687311b71587608385f0ac371d142ff864eac33041417856178262213ab02c03d2c09221644286ec8fab048c3ea56158bb6) (ReplayFast.packedGroup 6 0x1dec3be83a9074e627e15a94d2870f0e1c1c280e4b13b077c1d5589b8b5617ba820cfdb1dd605748205899b0ee0bb2c4bc095013215e2c4ac1550661624e8789856b1231c5438b8124b11f03f4058417381da05cac46c71b0e260cbac45c7cf0f296226324871eaeff1d1432a4d8b8c0a086c3134d69aefe35a46c5582d8c0a6202be5c7472f9536e66dc982cb10f0c7438f55ad86a62fd2ad4d0d71eae09d48884eafab523abcad68e8ab10b1afc34556a78e865a9ac41c095012e0d3ac40c69b0c4d499604c9264b0ff070c1a5587da1e25152c3dc0c901aa0ba2a2ac4b128a961e69928576b0e3038cc385877855e0ad4345587583720562c2ac6010c4e6154c39c0610c4948ae06f922ab0e30344174536f80924dbabe9c71b03fa5f4ac37c1bb240d5076019941ca4cb0eec01c4f7986ae499267accb306aa33d274fce9f1f4a3a440b08f78b0db1ae440d8818b0d7003c43f5869821a052ac33c2e3052d3a7e75a8e9f02ce406a75ac15b02ba3ad2c32c3c7088d618e198832d037e0562c03c0cd300d618615e823eb0bf0cfc513433386660caaac7c74521e21c7a76fcedf1d82563c8604ce399220d54671585d8662616e08f871eb0b3033c0668392b0af1d1cb5358558c021a3c94c8626a1e30bfc878585386261c7ac27c50709f61c7a76fd84f1dbd45968b2914b0ed6458a878c30100713b9677290f104a63b5a772c24904963b92c28c2bf047d45e63949178ad5b44548a5833f21011e4639487909ad316446b44d47ad5a351ac27c24d04823b3ac26c9f313ca16344ee584b9dde445c1239102b0931d1c25a83010e3d2eae5d5835306b62e4a5d5cbab1729611e2c58e00b08b54ec3a397e58e3a0cb26a3cd3d0b32351a554d7e51552166454e5843955a16345534edfa1de563c76f584180be04f2c1fc73b307560f608b81190e3d336e66d866d175560ee180832cb07306dc2e7582bb05643bc1258edeb06f0ce4196583586aa269ac19c9430cca27a24b9c96d06a625cac18c35318c51ec60f987b0b05f01bc06c8393065560b63958d7c97570d545d5582b8492094c76756e98e4651d2700ce011d0134eeb748a6286f70994a49437986f20dea54dcd3b0a4e14d454d5829855e0bb2c13c48b085560962978a949a772a342978d3ab047358456285291afd60863358b8cb03f10acb80919ab03b1ca43968d80b03719743338cc8b02709e4b024c4d989a085c66557a986720cc2614d81318513086bd48c20b0331d1432858178942127c68858158a8e17cac09c213178d60461e68422ae7b5cf45fd580f8e765c9ac06c73110ae1db2c05c8371081602639b9726b00f03442e848ed91da45cac02c52b1a7d600e3749258b0031d0c38f96098c125822bffc53514615ff62cc96baaff714bc55b485790ae13cabfcc8490fc12e061ad836117015aee45c88b710ca45d4b5d855a91db22e445b88c1109a214c43e88eca9972134baf54278e52532a467d26d284e233aa14c52b28515fde0309350afeb1a7437957f3882e108abf8d27f09295fbe36386f2afdb20743cf57eb8cce2a52943c29b250d3106620836119795fa61b08c90aee314d42938a9ca907031c437859ea4e7105c32947718e6212942cc92730ee1302ea41877097232e441b0977097232e4460557e78a4a5c12625c36118955ea61ad97a89843308463b4d678b1e16446b357e58b1e164454d57e384262892610c36118415f8624385c8a60b01cc98257df806e12eaa8ad51507555f7637d930b084d5f6e1e18418afb3146c28e848b0b995f5e1e695c6afab015c09e57d38c4a018410f5535893e54d2be8c0d10b9d45e68bc8750a8531cb4a1457cf891e17221e5c4b3081e0f2a476d51711da13cabafc8cd2ebd5f3616786ecaf9712cc38f562b892219b4167962aaebf1cc42c8975eaf931644b5c57c7862a0d22be2c8bf112218fabe1c6a70ef15f0636686f2aa131d0ca8457bf882e10aabdec5ff0c515eee20b9702af731a6c7735509882e1952a4fc7230bfe527a63cc4a12a11308e6118c789aa7354c29b8a98af6f0b3cbc657b58cca5d8abd9c30306915ec60ac832aaf5f2ff41ae8c6caf5b5eb465a858d19515eb62c8858f19395eae5ca835d16f95ea6603835d18ed5e9e157810105d95e96336866519915e8e1a5834d012e0c0abd0c095012e0d32bcfc48f2345452625496c2a28f03442e450a1a292451c2ed90a0a293175c2ea909ca13f427c8a285d922910c0e181830500715e761d5979b81c603441765799891e1deabcbc0e30b915e561a497938d061c7abc8c37d0ef954a63919528a36b46d406985ccac7712a4b1d48a58d522292aaac37705fa5552bc7c5991d015e36a629274af171aa433086eaad9b1a84b66578985fa0e341a5578785fa0e341a457858b2217728f5c52523d559d62c891faac8359d4b20578386c62daa6b1c58f1ac52e1e10b8215170d5d6615886f498f35d6463c5781842e08545c7577f8b32163c6b85743ae863012bbecc0b06ca2c4abbdc35d1815307e1b08c1eaef31a749e5577785fa5522bbac5991ad95dce38d8348a9fb53f45884af986c62be2bb8c21317515dbe34d953eaedb1d0c38f576b84222f8abb4c2fd07120d22433c57f09561386030805d09c115762c78867119e1574b5dd6bb23f153be34d94eeaecf085cba5542d8d3e)))) (q (q (ReplayFast.packedGroup 6 0x153c4f544a780c613244c689ad01b201c40139555094d23ce4c6807100de0cc4476c2fd13592356038806f06620bf44e944a786b626fa200c2fd06610ffe1ff81f683eb037406c85cf00c607dc037806d094e07d420088d511da0ffe47e83ff099123b6296904091ab1d6c4ec440180de01b420088f30a6e4102200c06f00da14ac82083ff227907d625380dd01b2173c0fb807300e201bc46a84010e5223b48f788b722ea23e42c8926d1d424544884905f234a0aa42768929021a06ac0ae814903ea4da247cc8ed094e0364065806f00da23cc0f18e9e91db26ac200c1f711aa23b420085910a5a5762200c8ed03ee129c4ec84c9080251c44e185332bcd23b646a84a701ba03642e7806f00da23b44ec88f31d3e036406595a491db07dc039806f0b221324750905f234a057447e48d5894e26444ee81f701b2032c037806d120214b474f81c503d20cdc501959911722304426887d2b0e2744a3884010bbd129e013801d026d0516490897c80c7018c48b4077821a129c279406383ee1d1c03b89550e8223b403189dd13ca50a40b7971f13a5018e4f988ed0e8e27bc4aa81f700ee0e543938063028a23544798751284e1e4446082ad10fa177c2ee81c703a211dc063881511eb0d541b7414591ea45cc460887d23f6509c3c882ad072a1c9c4919173118221f48fd88b710a61294a1484f3028a0d5494e48f591ea1d1447c87270e261d443c888b90d4e1aa443288fb22d61a4c772c42f0d1127ce3a38077135727cc0fb48ed83ee01dc3a389f30e8e1d044f781f700ee23b44ee890122e6230443e91fb125923b647689ef12aa01dc39387130e8a1d443c888b70d4e45d44d59433120926ae2bf89ef0e163b944d396b913553b961aa895491db03743a380d90e82173c4f781f700ee23b43a2874900e601c4037806d004e007409e85532212417c77a91511ff6057449488f891db1c9c4ee89d1093e23b4480490586c20d8c482491186aa0d8c4884e8d82e24a324f7c74113dd27eeb20857293e714ac29b88f2933b0d544ce49ef8e8e27bc490895493df07dc2c8895506c624b24e9c3551361261e40b887092ab1d044aa44f1893e13c24aac1f70e8e25f406e80d900e601c4037806d0b9e26442c8895520a63bcc88388e32b46058485489310746091c88e495583ee1d1c4be89910b2201dc2958955130e5504460887d03ee25f44c8859100e201bc06e80d90b9e40bc0368ed711c605842ef498792fa26442c8852b0f221d14318898692ab24a43a28986925318ec8bb48d781e2075492f92ae880307dcc2685910b1e274a1ffc9010b2223ca03bc73b0e8e037406c807100de27641ff8077205a10044c0407787fe255447e874713de276446b81f701ba0364039806d00c605140a387452b1227ec2e789eb045a08bc7768077226110063a085ce87ff1d1c4aa89ef03ee037406c807100da0ffc47e87410b9e27ac76b910b02c23b941d1908e87ff1d1c4ec872703ee037406c807311fa14b43a2874113f6173c50189eb22ae1a9c3b688d310fa47ec494407787fe100403c807693df07dc06e80d900e601c403787450e8227ec2e789eb205e414c31a906293d7280c2c889d893d314c493749aba8f226aa4efc73f00e601bc25889de93cf150cad749df8b7614824ebc6672d822716a61874e930301cc03890f909de44024a1c15d02b63ae247bc71b0e260cc20fbc94301b2032c038806f004e00740fb89ef09921d5c4eb95bb0e7626048ff88f703d2271409e812f2b42279c4ef8f6c93cf01cc03684ef02c23a324efc06f00da3df41258e7e936f13bc9fa49a185fa26220fbd11f13d21cacc1996bf13d607da4b2c6c128ad07de441911f13d260cc4d0807100de27cc8ac931913ce58dc4b289df0b1638048f886a706ce50b40fb89b693bf447c4f4872b297a150c4e2806f00e623dca3384b113be49e44c05319a2b2447cc19884d134201cc03786012b8e0f341f789c5263227cc06e80d90b16173470086a728ae1584a945319a97a148c262849d28cd456642689a12632279c3009158a633447c4f485f70e564c628acc9d72b8e0f341f789c52bd2472288fd11f134144ae8f7946d1171447e03980712bbd4196039807100de1d14bbf871b066926868328745134141964d0807300e24dda4d0c9a101ba036c36f89eba01a567a4d0c9eb134227bc89589e90cc613242c5972f13e644ac4f486a900e601bc3ab90652b2a45624d0d11f13d644ac4f489a12c7227ca4d0c72b12f622dc8ba86a929b20d9cbdb959d12ca2684c5bd43304ca5dcabdbc66d2f6d50ce34c9432a23f447c895c07100e6194a88fc9e913d6032c06d82f1136e0b44331807300e244ac88f863b21e54c6698c8980b16b1a6cc59c3ef2a7d62c63259850ad0f1614b43407d88e601f2a4bc2a1292d505e0d39416b15f056cc5745498e721522c42c69331095a063529680acbb0d6cb2e446181da1182235c69708d5500e07594029b171a8c6c5547b8afe51eaaacc1132c994fe62c19558a44f0ab4913524980ce4922798c1a127f1119e0338f3088cb119c3b28464b15f067cc3453f582c201f48db88ab002e00149fa58ad80a647b2c55c2e105b60392c4dc57d313515262a491d8b153220c30e58a7905a101236ec73d0dba1deac52c5b70bdd628e0ef8386a87f1b34a1f58a1870e) (q (ReplayFast.packedGroup 6 0x19943918417157124f6291893c938f01bc39288e501c924f63b1872308565c048ce85f3155d24ee391870d0e161c8439287610e1e24ec49e89c91ab2271c332866d1aaa6364c6e8d56927b1c3438587210e4a1d84387865f0cd619a46ae89cd139e637c6b0493b8e461c3438587210e4a1d84387893b179e24f45ea86670cba2f4c5e898df882e637628e864f0a2e070424786cb01ca636e37d8105085563663918725082e3552c6bc7230e4a34fc3358bcab1ab1c9452a8a1302622a2a32cc04b0cb1610e5549843156d484e07d9212b1a71d1419a58d18d32181c34558cf84ca09a411158cd8d261b0437958cb83624baabcac34727d65e52c5fc6070da21a2a535ca590da2181c535868b06c2290c13298beb18f0df41d3546fa8de596a535c73d0da21a643bd8a43318e0d5c53558c786fa631ac64c6d10c9d631e1ae8a74b18b1b44b1c58c38d46189ac60c10303c562fe1aa8a6ab127624c01c58bd8d8e62ee34d86f2b13f123cc4f58b98e7e17143be587f891e121c9fd50f3837a61fa869c73d0da21942862c4b130c93ade8628eb71d8d431686282470486434a862d0c5049a43cac47c54d07f5418e0d281a920c5622e0d2819d03524072c42c5d903b161d603280f30536031aa0ac1f9282924fe392893eb09b163c74051cf8e5a16348e74857893e1cc493685910a4a215ac1ac57d030555e61d984332af20f5ac19c04f311d60bea2d85830a825f9602f84daa3af472424f91d6ae6f5cdc1a756498d3209941a683490e360484b27868e9e5b181cc424db5ac9236d479657658d4218b2b97c6bf27f559260c98f2cac530aa411b560f8e2a5f92b01c4812c9157a627598aeabcf03a403f55d9834203e43da55afab5e435c88b8241220556bead7824f048a43baad7d0cb04924302ad2c3870ef941ae2c384e29f3f3e7c7874f399e723c0a7c7cf151f1e062c7d24f9f9f3e062c7c44f399f02062c7ca4f2d9e7206247964db5831e41aa5f8cbe91b6a2fac5f9865b17e136a65f58ba7042e2e3a5f7c211042633124e2c9c50ddd2fa66d48bef17d219845f34bef8cba199c5f74da98cca19ac3368da89b6b36d46d786631b5536d632f86691b69086602382790432118298ac0412629568e12992baab3f0104957559d8fbe2002acad41d026d562611f831b2401550601e809ea9e304440a553c98b064f22a6cc11102e9530e089805f026d52f6a78826aa8db121c2b79570a80b06ec1a293daa6d7121cab85369833e058446b5361a9e2474a95ad2b505a94c6614f922ca00b06848025315849a01ea97ac3b508f21012961c03d255d49be0de8180a4270a849099496a4bf067c92f5257833e495c92fd2f50291495e0ad8f08a42b023c14d826f2429209e41387a8a467014c112821f234b1a8c31250a181f24daa84fd0a1213d45de067919aa2e7041415882f0a2b3046cc3a515780a204f28a8c48507821062898c6332afe1fbc44c8670a257508c202911f8026006495848a98d52536433182d11151442688481d3039e284a884ca73039a2cba59ed1091a4629f40e68b3ca21344245b481cb156d44260e981cf1441441ebb286b6a153120c23b85dc866f1a5419b46bd89061af2847c69f052140be220941a8b271abc2c9876ca01b03cc4da807e9de716342ef4ea180c24c541134e9388e2125a501c061044d27ce2a291d8919f14ac46749ef825a13324f5c73f0ef216ec4f2c487088d27762c3846c93b3181c32849d38b36031a4e8d68f0d861a22468c89111a1270625a851c937f536492b964a93570184932499d90f223342ee86e30ed92656293912a932301bcbd1811b0071263614e96288617220c426861d0616132a4bec1b5246525ce03292c292b300fc087818901e205d4c4592ae92ab112cb014929835a13a4c34492388e613ac9c54921812e0adc072490188f20ed420148fd821e06740ba48fb8bae068c99e48f98236593a479c1a5029523b60d693608cb30ec4264c4c307a91006ae6940511590cde300868a83eb15fcb07414583ea25f40a2900d13390bd6079807e83eb07d42c58145099207dc806899b0a5a0bd44c69173118221f420042f5a01a24420fac1452a8a05140fa82f5201a265217ac14506b607d68068972828b07dc0fa8523066e0514acc88c110fa0bd44c8859111c610068fd890885eb0bd403181f5066e0514200852303ee566445b91750e920364039807100de009c19c955513a61644936879106ce1a9c19a871b0cb260d2276c3ef0d4654fa17ac06303ea0cdc0a2840103ee1d2406e80d90b9e01c401383392aaa274c2919599116e45d4396807300e201bc2c8926d0f220d9c353833505ea455c27648d581e222b401f96268c6f1e6495744ed80e601c40379107205e18dc2768786894f208c1eb44018a4610040fb80d900e2009c253955513a5129eacc88b722ea01c4037926d06ce0caa200c0db00e201bc200982e87ff181ca194337828a07dc19b898d132216442644337894e0ffc0fa80dd01b2173c03181f7066e27ac46a88f900e201bc479839f11da0cd247cc06f1d2623e47d381611ef523e60ae8167203923560fb80d9019601bc0f489bf1d26074c7d3815d20390cde06c81f7019613242c8833703d227040e989592b42153c09789d0866f07dc2648591066e2352253c1f503ee009c00e813d094e) (ReplayFast.packedGroup 6 0x32406a82e904a2094c03280990126022400f8097005e025410f89a92196434483b90cf1e8a432411f8319062a11e41da80e90c5e408c8668405034a0a943c449b3ab7624e649c835b126526a606a80c9003e00bc174821f134b092c1298251217d255e4d28956931f24ac1b1898e934b025cb3f89f70cbe19a44fe8f2d140124de49b8e8292bb3a1c7cf45a5acfe16924a9c7172c61253678086131e1924d62e785798afa15e22d2c5a5019223a600f919a91c3025c04a88e08b4b025c04a89350b4a23861c6972c8b4b24d447488e1129a63bc31886350ed20354049801f012e00bc04a9591047e089475d8ecb1d4e39dc76d81f104ea16947689417258a095a2d2c769062e1ddc74c85a51dad25364fe89a92b76254a49ac8e901aa034c73d893513fa27fc4d495bb072626f41b480d5003e00bc11f894d044a3b441228ec2926b39ec47488e10c6a269432f895701aa034c01795bb072608fc4ae893513663b424d2c0d501a600bc4fb89f9134a56ec1c989b906d208fc768495386a626f24a2c7d7107610da2d2c0951d4e069404c8ed5076a11e427785570b4a57ac43648e98e8a254c9bb88e9062a25124a9c6070caa23a418a8759125e254c7528a0513c654944f8858f1dd9254e4748367125e026404a890d1d52254c2bd87150e3212c432a83150eb228144ed89f1139e24acb0b898e92a724bc4748ea901ae034c04c809512a64c92754c099012a15f42bc87150e32195418a9525128b1d644a24ea5925e035c06985cd0ba2151c21549af8316075a474c92f11d226ba4d1c06b01de494a4c9c8332bb123a604a80972e5a56ec06980c9003e00bc1128ea9132626cc4d2893511d225c44cb82153012268c0f481d31d5526ce00f802f044a025c04a8369137225dc75289389327007c0178225012e02544fc89b312ba264c752c2151d493aa600f802f044a025404b972d1d623aa449a4eb1812e024c76180d50192093c9ca8ee09d530d4c49c49af931e27dc00f8097005e0254b9689af12ae089410a8ec31d4b3a9419f8ebc928b25144fb48bd917a4bdc0bc4945aa222802497c73d0c0e6322470c8e1125e3ba44a289538eca4e3a4a2c945312e278c04a8ea912a639ee17e9882928b1c5438c871d0caa0c5404a8ea9012e3b7477883511289254e4d781711255251619f89ae925f024c06a80c9003e025c01795bb044a3b144979393051d24be0498e7b012e3b7413a987b125e093c77148e1b1da63bc4a98ed30cbe54944a280d3019256ec49c88e103d2074c7584ed381aa007c0178ed31291254ec78865f0cb6254ac78c9f50cc62522c77c9f70cbe255aa92c031003e5494215988f084d63b64a680d5003e00bc769c23f1da609141128ec48d431a84312526f806a12dca0d926f0ae563ae01c817f2f4563a6300803504ca0c14a199379069e12240bf8446acff025c04c937887f31a8c1fc967eb1cf0994afa829531cb040405758e38bda63563b286f2aed74c2c1d6535d89124d729e3c547278d5d9e246931692c33e0c4b05185a30a592ab5fc10d035a052ab2cc711005e025c00f8093310641a44b04b878ade468a5c2c0f501e6391a558d2e70ca129ae086814c846b07bc1218234939b356410a8bd4938f2dc410a8ae093870d7c582493b973e32dc1098c008d972e1cbb58c3c8b5f1b2c39187250b5e2e12365c7230e4a5d9a2d7c21518590c26365830902d2386c29183090d96270c29a893b0a6e273439187250ec22ac4987930d020629ac5a78b49138e35742d781e101c65964c558296acb31c8c39295fd02565cf25a7c7230e4a352c5e6821519212ac618486cb02d63732535d30d1c59270ec718b4e897f0ce472c430986121c845308725152e04c450f433d890e123c34443098d96148c39087250612294cb2c8a5514b212fcc728a632d7e169c52b858b0e2249d48f888b92d762194527833d0ab50c26392830906c62842184d8d50a6212fc26198e70d9663a44e18ab714d60c2455849c3897e130c4e158e98a4604c425f86cb0e226394b5f858b0b4e288450a835524ea5aec50658e78e461c945a456bf8ec617b24e1c72906165afa49dc7251276270ac72c763278d3cf6385870f0b7a055c28d43098bee1cac3a78f3d11720c2444186188b5f1d8c2d780e4b1c71c8429a812f025a2c424e3c72531aa271c29a8b4302563232c70c1ef31bf0a7411958dd9052207ac6dc45907f563662889150b1af03bc480844d2b795c060d59868adcf03d495649c78e42271a653c1fb1355271e65387210e4a271c6a1555b8b864eea6aec70b0e1e06dc0d9851a8b5f16bcaad4d558cc22aea662cd4d0a6e2a4a5a7c7210e4a326454b812b169d2f76298853515612f3e5a7812f1621273639288e4927b14c429a8ab292771c2c387806f00e61472365c6cb139a24f449d49cd8e421c94c6b8d42927b1c8c390893d194e271e0978aa4927b19ac29a8a9e92771c843928a2d179614d45ee46cb8a461c8c49d893d138e14d451986670cba28dc3658a34938f24f4291893b0e422e9c0978a38927b148c49d87230e4224f432f866b0cd2273436596e729211b2e385870d082e193c3878517091e14740e087610d96636c4e349cd8e422b040978cca93931b2c37a493d8a4624ec3918721127a33140978abc927b148c49d85310a6a24f4291893b0a6a))) (q (ReplayFast.packedGroup 6 0xb9416e82e31bc25f5465e8e3d235e382c0f286e11c22174c0ae80410ec6394c07a89810bda2f94a69847300e63942708c5d302ba0104370846f17ca394a4c0c0650bd2395c23a89810f26567a4c0ce57035a043404787c110fe61a4aea82a505460a9c4c08e511c9a396c24694d69bc31c945a78b152faa0b8c70b8cbd169638442e982e51ca6059c07887230e4a1b84acf879d1092126c2248de11691384658a8b4b169e1c9417186e11c2e03c4bea8cbd02ce273472a8e532b3e38443ce87c1109238649258e569c331c84392855325461394c578e0a9c2303c402087931c2239540b6959e9c2320fc3c980f10e421c942a992af2496058472b85011c153786a0c8e4f0c26396258ac2e31d6e2c5417282e304da22d43908725067204ec6f08cbc962b384407a8b4b00821c8417282e304da0ce475b8b15013e1e8c3cb807f04a2396258ac72106721c9458a813b197a064c0ae8e170366382a708c72105c60ce47294de586be2b626f0c193031e385cb3e8e10969737841718b4b1d6d374603083fa969738646f08de504fa2d2c391950b1ba22d3c17282dd05c609b43708ebf1d7a114471fc7211c7d3af607a87210e4a541c44f87a9067252cc75e4ebf81ea1c8c390872500c20fec2249507113e1ea419c98411d7b32f4424815d092e382c23793169d7703a4a834e199bc20b8c70c8eb78e420ce46ee4e199c32379271fc3391c9d386601e827d04da3cb4a7a8e371cd238fc0f982a30496096496c95e69bbf016c39187251d7537662258e931baf21046e9c8370865374616e82e31ba203c40748e1524fa374a6e8cdd1169e1c94171826d1bc237546eb8e191bbe3af445a8193296637e26ebc72105c63adc3918061044a07e40f6872504fa2d2c1fd8449169e0b8c1368ebd2966541c6ec8dd71b9e0a8c01f92af0f261fcc12c4ebb8776636a6f2c2e31ba937466e88de185c60a1c6eac7212dc537461718ebb00860f345a787630e4a1a7c370846d1d7e378c6ea827d1d7a2d2c957879d1092492c6f29435091e3a4c6f084470aaa15bc6e8819d12b252cc6e74e9388963a4a75fcb4f05c609b439096e300861c9475e92af116a1e540c987a129664f746fe4ebd8e4a059ca598cbc9d771c8475bc3391c2d2ec65d1835517613ac6155824b0f553aae39182e50d3e4bb497780932a192d3e5a78ea98e4a04ea753c1a5236e1f4c3ef814b277205d25a7c027005a1c2c38887210e1e0b9416e82e306723aac0928b4f22fa03925a7cea9169e0b8c39083390e4658d47108e5301ea3a9a755cea90e420b8c19c87232c6a388465e811b1d6206cc7554eb19c221c8c3928e1703122d245058215140d3aae17182e503c13aa65a782e30e420ce465e82e502ba059c70591af1c2d3a9e5a7804108de01d401a80210e461c9434f86e11d4e4abc3ce8849092e11241fd84269d4f12343794cbd8e420ce46fa4be581ea126496492ae939b27341844b4f80420b941718ea4939b1c8439289cd169e14942958c98969f27343908cbd169d27363918721139a2d3c2938d9b042a2f924e6c7230e421c94292852b13993a968cd8e76997b149c65e4e99a4fe125a743c33928c939de39083391b912d2e01b802520d12c56392813b03c20ce470b81671be9286e15386b893b31afc4ec4a05a48e119c500c017080527fe4ff90d72206090c77749ff93fe092c1228ec093ff43041288ece93fb286c5a5812f161927e6c15984a93ef06f42b1818493eb5aacba98b1293e309141258ec893b7276c4f1c9e303a6073456849e39772072c56b49db946228a40e78a06937b17344d480e4937304840c049a59d6e26f44d289b91d6e26f44d28ebe939f2e54b958bba937b3adc1278251048a3b324dcc2491d7526ce22b856126d525de1a9835512ed263e254976c9273026404b9374926712442f148ff893e149c2634089811223fc499967f1271241e79a8f8e91ff0d8c48388fe923715342f9490786b60d8448d8f83120d23feb3f88fe92c30fbca3e952092af0fbcb1d49258b061534a2e48ff91fe02243338363124923fe47f89f49267262c33689329273255c49c80890cd626141ad89b892af0254b8f896092571534b0f48ffa9fe0222348c65117e1022606980c90112255c4c789f10d22278c4d981e311fe24344e7853313b626f40e6892a93b72434016801f027926f67d2812d125526ce4868099012a154c27c84fd0af51a464c7892b0aaa263c47f895713e2035c06980c9012600b400f8095039a078c3488a050b9a163c7a19075031e04dc7d34691931e59fc9d089f71402196c4fe86d10d2126a606b80d301320254c3c498fab7639ec58a965d12ed255e04480d70062263c2a498090831236e34c938e8d23026404b86908b4b1c5c38d864e89a74e4434640898b4a035406980c9012600b400f8097005e02544ab95bb0e7626cc1258e7b1352548cafd9365052a1d648ec82252bf204dc044950509a6268c4728fc11e723e5419f88db1f8a058418b8f6c93471cec8ff44d3812a419c7948f8102ce236a044c01f005a04dc06480d505e239ec04c8093011200bc04a823f06320c54317976f09a62394a8289bd13b63bf47c58f871f1a3e247b38479076a06ac15289a293b726f419f89da937b025c7958f97137a3dba4edc0931e763e747ba89bd82c2236a4d4c9b32b76) (q (ReplayFast.packedGroup 6 0x1e6c3ce9237112e2124a2e8f030c963c6c78c82510dc619c4b2a894d28fb106c78a545d83e20a8c1218232a447488c03f52e1820a39d40838eff1e26039c067945d1e064b84a3e823ea5c3039c0828e75020e3bfca2e8f03019e4b847879497047d4b860838eff020a39d40b0819f011e019478980e701a203349fa84ef2b3e139478b87930f3a1e5c43f884927720a9c7858f1b26e21ddc37092e10b9d525e07381051cea041c77f803702c2067c068841909ca567c3c987c1029d51f66e7847108e611d47888f0f1e2e3b048a8545d82c20a8c95c4f2b8586071408494351e55513e2888f16a59711d4965543983861ddc34289350ba150d60828f0714623c64124940f9f3a3c0a518c1031dfe3c4c0828f07083e3c6478a86e902c6176c51b8a310df61d942f953e980da041407253bb83420a7c43f53b9811e0a943d74ee38176030c239847108ea11dc7878f111e2e3c6c04c9151313e3b8c78353959e124e4e18c8f02a7230ef4a51538f86323bea9c2c405293218bc31a8f1b1e06021cc28538381f6210c749937b8dd23c629bbc19b033e067477d8efd0a02046c0ac534ba5463c5297bc1c102b14b6631a8f18a58b0104868527d88ee3c6a938c1f91e02497404352539e0a3c04783828f04de494a92ec20504023c1410681051e0e0a3c137841d1e3218a44a69253849e2e228d7d1ab2e99419e0da95f88cdf0e8c784404d876211cc044866f219e184c78380fb0dd23e9c31a8f03057e0134201906709123c44749944f12a9419e081806d262e039477d81b72e990136309804d076220ac410895520ce3c428bec251049e39d48678f06a0cf20cc3ce8831112e434473a866f219e122478386e920ce19c2868c0f500fd419e3188f1b0c6a3c0c15f807110661e74416808908e601ac07d93fd20ce39d408180e5033606d43d7829f1e153e9e7d38404a19f3c248648f1508423c349858f01009a19bc0368089313e3c5c1d8847300d60e8cafc81b103663bf477d808d022213bc201882b1042006c4aa81f1219b3c44865c6851e0919be8648f1508423c341d88f1b1d9a18c4a4c86e31e0e20c49858897129a19bc3a492971e1143261fe8523217f108c02a919ca0ef03ec3748498a0d33c542108f0ca0cf0244788808f1e0a3b343428f1aa04709bc12082d69fcf06ac7e2cefb1f830c647844fa7ae8e19c27cfc71d0e2a373c31786312fb63c3a7cec3151e113e5e1da83b31e1e10747864f8f80d21ed4958883b003210da7c5c08f281d3e1e1248f189f0303ec15582472c053dbe0db8f169edb03dc0d18ed69ed311cc7894f679ece3c149c292409ecf122c0e1806d05720d140818eff033e4fb477d4f458c66092492087ef10364dec7a1c4771e253b5e372863304920a747a180111dad3d0e14e80692a353ac631989631d613cee303958e9e573bec794c3171e11228e77f8109034246ac78546419e2618bc14e8963011201d41618dcf0f5611cc23b84751e1e3c6c78b80731dc63bfc08491ab1e16228c77d81c10c81258e001801112c53b8e31781b7091601cc3258f031e320a7412480890daa039478981031cea3bb47718f109ddb024423887aa9dc73c640818e750c963c0c124862f1dda3c2c7718f0d2c52488c9fe46418822105c04482490c8218bc0399629246e1e4c03f803b02b23bc608f958e9ddb105c081848b0eee53ac2168ee39b9e26cca1c4ee19df653043f64edd8ed2173a76bc6b7270608ca76acecd1e313b46a7d8f049d9b0a8407d847300d63b34768949704a609241278e751e123c0c780930d062a3bfc78581a11daa526400987b510364fa276ac2a1106221cc9f44ed19da2094c124824f1cea3c247818f01261a0c5477f8ed387323c2a768cecd05421b9c07d95d29d9b0a843fd883527d1230e90d88c29d973c64122930b1e01124e15684770ed606bc2ea86bb113a20d4437883f0b42124c2aa8449088e3842764c6bb29be21bc44e4ec58dc63c4a761ca11142e14c450f47fd849e1ff26dac5350a6e352a629cc0d06ae0d7462945039b6a549a27cc50309f21c7a760c5090a1e480275fd0190baa407275ec16502d605b47b44eab81e24972752c25724e255aa72dc9f51531395e28a871e9c9b43c4a324e3f82ae2bae3a3851a9483290471f8aeb025e2b8a71fc12b025a2fea520ca41141204c451e4c0d86b60d841aa8c0c9c7b531c7f34e119c223fc42278f129c2311442258f109a5b03d49a58e92969f05840a7498181f2058c2ed849910861f1491d42dd85c6260473b872105c60ce470887630e461c94171869f1bea4c2c71082dd1caa10849878eb71c7e3964729846d0c2611446968a83025e320a16ece111bea0b7470b806d169e0c24272964d05ba385c38587111c160cbc27584e9036a394472b848b1d5538465a78e10939b0ec4a4c42dd939a0b8c4c082e505ba1a7c7528023047e377635f86f2967f123459f4b4b8e464c4a59fd8b10c9600dc20c49cd93020b8c73b8b4b038a2d3c17282e30d3e226c59f87630e420ce49858cbd1caa17cc4e68e20967f07143b192a31c7a4c3c2108cbd1c7e395c2f78ddd1ca611b40c984510bb22cfa71ec721067138660cf84eb029d384639291569bc311ccb0a4b4b8e161c44198872105c60ce24c0c72105c60ce44c04b158b6a4eea4c0cb1504fe024c5a58b4f0e4a) (ReplayFast.packedGroup 6 0x62c43178f0f2563053c926c7cb10663e7a0e4cf15244e39d40268eff02c63bec78493931e2a489c73a804d1dfe058c77d81b91dfa0234066919b00a63c0402a819b055207bc78c894d048a493495881c915b25ef456d524da44e39d40668f152336014c780804d1dfe058c77d81b91dfa0aa478c824500d2023401285d70b16066c07080d901a618bc31a8f0f08323c4c2f8851501f2462c96589db1e0e1b84ad285ca892703340e08f1703663bfc0df8f0b1e3205b473a80e101be466c011802500aa3c3478986e3092618bc319823f1e05489e78a94c102da06cc77f42059e323c247a192271e0608149c752278c66092c155819b244e3bec0d98eff01e23ac2913c2ab0336058477f81b1036e06d477e8f171e16023411b92450fd61fbc0798815103646469138f06840b058477f8f0902865304033820501ea3c4a7cfc4ef081108160da8f0b055a06dc78b848303623bf4046819b0f6a206c1028f1889f3505c7824205836a3c2c15681b71e2e1dac24180cd01be081435d86e10dca4644783420581c2037c6e7862f0c6208fc18895891e1e081427c8f9ea42f004c782840b0c5e53ea4adcf1912ab39d4078895b1e36485c4aa82511e0253d4a93862f1e1e549478b81bd1dfa4b343e591b710661e64957800911423c4a4aac95b1e3639d4078819b249a3c0402092e900f63bf43c98795037a1f044108f17169e052427284ef09d2005c7878f150c96106c8a88f0d1e222554789524d92b63c6c73a80f12a4e3c3ca9292bb1e2e1e4c0de87c1247f4b3477e521792b63c6c73a80f11e16066c07080df1e0e0a7c1cc8253242e49343b488171006500499782d9067609b437091890dbe3c14325833f1e1e3bf4a9281bd1e2d256e73a80f11e16066ca86951b1dfa06f478b876b12b6485c783495b9cea03c4a8d8efd037a3c5c241950d0336036406980651b9e256c1288f011e1207e4a9294f506360c4478786450e3e048c9c88f0d255a53e4c35879292b73c2c78b876b09061a9c078819b249a205c43992270c5e1dfca7a895b247e3c0290bc0f10732094c90b8372aa4f037c32594ecaa4b03c4277847f27ea3c4aa8dd50d1cea3d0ca88c111011a066c921550d81c2033406c8e7501720a9c15682a11e0a3c2c7839543037e06ec77f8efb1dfa0584a7f8f010082094497454ff8716533a7a2c0730112039415c82bd05663c147818f451e0d52fe155824b08de122c24286bb1e2e3c4c78880f51dda165424c53d581ea25ca970c56b297d49668cd8e74a35f080478281f91e0200bc01492e10c9649648d78f0ea5c3080478281f91e02139401b802f00524e1478784ef09d63c5c78a848f23561ddc97094eb0211494e1008f0503f23c042728037005e00a41538f1b24a646ac78b84ef1e1e192c9c2c48d0831494e1538f1b05363c1c92c92e0a2fb3e747854785849618d43c25131890e3c5a557c1ab2771260608282b1047e466c3a28efb009a3bfc9bb8f190076014c02a894d2f7a3c2418a8f0b1e1a3c64789804d1dfe03e403381050562260420f8f0f08e60ec49c2882b105a20849dc83d71e0a561470849819e263bfc78c808900e23c5421185db02c6192c20a8aaf1e3603942f884770dc606f44c08efca0d3041c98b4ec980e20c8c38f83bd023e45b425d4a1b88e20ecc2194871876a1012026c871009a41a47874871809a3c3c78c930d1e0245f4789404d9d4a3c640268f09261a3c0420f824f1e0e0e8c18d91d9067101360268fc11d49013678c8ea500da040c0268f17036e022424580e5057e3c6c9738f070dca2484782930d1e020a3c13786f91719013677d91311d9218bc7528f9d1e163c6c3b581ab009a3c542748a1b10e2433a50dcea529f63c148988f1b09063e74785876b1e3221cc78986e3143544c6752927131613b2678d84831d4a3e74785876b055a3bec0d58f19009a3c542748f130dc63b22867d4df1e2543263748e929d4b3c0c78c81031d4a3c6c8648f072616466c7808055048a25347629130a19343247878f190dca0924986841d1e0225348984ea59e063c647528f070492432478793d51e0a4c3420e8f01129a0a3c789826f24a61ba4316869b1719432678c824920d301348648f14809b3c649868f13083e3c040268f0e9d4b3c647528f13083e433c7874ea5856a3c0c78c808902063a941d183a106565d9c8344ea59e2a01b478c8089313e3c5c15a810323b609b478990cf1e1e12349ea94d727d24c5c7828f0b03623bec0f98efd09d23a92834c06d065606cc8ce801f0042627cc228158809b01348649068a7ab1234081806d012e550c15d8f0b01ca4c5c15481b703623bec78b94a727aa1f2490d94ff03de08c41228f18a7ab4f54a83c41f1e2953fe9868f00a94706ac03387c70f5e496c930801504711f1e00780110f8d51763739696a6ef067ca515259811e192c787806b1e32039c06880cd019e0324a2e8e7502064fa47898eff1e0e11cc374829b04de093c92c82d70346201478b884926ee378478a545d9e32039c020825100fe1e4c3f9945d29363c1aa2ecf1328ba11cc23b8f0f0c963c6aa2ec1071dfe3c4c07387c1105218bc047945d1e1e228400b94ff01820a9478583251df605840a45505823a616aa7fc065247e21fca51cefb0342525e1928f0aa8bb041c77f8f1300824344317820d0f26))))) (q (q (q (ReplayFast.packedGroup 6 0x119c2014087802a0a6415093e91e0d00567898205010e3c0c00a84751e2e02fc73a923d101d02fe2498f0f2a0e3c4c00a84751e2e070c78581c11df606dc77f81bd294e124c78784711e220f0423b8f1b040a176c0b193e324be1f2c75288490dc2126c224851f0d7e16f49c240159e2608144798eff0f5639d400a8f0b037e06ec0e18efb1dfa529c78b80bf03923c540c6936283931eac73a8493083e3c3a05fc4931e1e058ca8340159e26081410187ab1cea02fc4798eff09263c3c0438f0300d2066c15480c70fbe005477d81c11e2e176496586e11d4a076c20f81c89d4b033406f839507320bc478341c99e2a07040e48f16802b021c78180691e26081405f819b05521ebc93084931e1e08e400a841f2492256e0b18f14817f3c4c10284931e1e021c781808d017e3bf40dc81bb037a3bec7858f17294613a4a8347ab91e63bfc78982050f560234001800f1dfa06e40dd8efb1e160584b1393e28f5723cc77f8f13040a080c0438f0303363c64125880f0f563c5c1548f0b037e06ec8658efb1dfa529c95d8799031a3a9a479cf13040a080c0438f0303363a940d881b51cea3bf4785808d055248f43d5420581ea03e410242038c5e124c7878f13010e3c0c1018e75009a3bfc20e841f1e323c3478a86330bb63c6c86684931e1e3c4c0438f0300d2066c479915109ca256c063887f10de20fc24a84490a3e15542de859f1e2d256e0438fa71e0523ce7898f111c220ecc117cdd70929080e47980871e060aa41178f0b21963dbc10148f3810e3c0c4ad8f15244e3c6412588f300063ac24adc4931e1e021c781819b08363c64786824b12b6010c78d8973219b023c04890cc89273c4c0438f0308e648ec77d81bf03663c2c77f82a901f2124c73a92d9247d13e634284f8a47f560c91ec24b1e31124e789847324763bec0dc8efd011a066c0438f0300d206cc77f80f9037e3c2c15480c710de1ebc41681c11e2e038406f92cb0dc249c478a84e729be1024a7387690c5e1b7c78d41c98392124c78d523b9e2611cc0438f0300d2066c91d8f15247a3bfc07c923f09de3c5c0e181bd1e163bf4a5382a9011a1ebc924882d02c239d4938c4211e324d1c786523f9e2648f477f80f908e6021c7818069033648fc78581bb1dfa023493892c724e23c4c91e8eff247e3c2c0e18f170bb211cc07c93f51cea48ec78a80871e060aac1518f1b1e0a10842048f0d105a210c24a86851c2149c604392d91e0548fe789923d1dfe11cc07c80871e060aa496c94a2a47b3c4c23980871e063a940d881b7036a39d477e8f171e1603d427788c4a4773c4c23980871e0613ac91d8eff1d4a06c40da8e751dfa3c2c07a88c4a4773c4c0cd80f90bb6058c70c91af8f8a1f74850835f03b538660b18e18a19706d40df8eff02c23bea479c0871e06092c4078f1725761e4c3cb87c129c63c2c0df81bb1df63bf427494a711e53e9e15190ca9d63489c0438f0300d2066c91e808d1dfa06e4770495b84960aac758480f810e3c0c0cd81c1038606dc77d880f1e1525563428f10901f58b477f47c381ee03cc102ceff009a39d2101c1b5037e06ec77f923f1df5021e7e082030f863c6c4aa80cd1e3208147878631010e3e9a102cf190f863c6c77d806701be49c411f89810e8a191478386e51e123c6c150804d1dfe03dc4aa819b01c2373c18a83111e160f0c38f839923621fec407942106e63c443b4876b1e2e1424970856b0cfe171c28f841d03d5080e3e18f1b1df639d4102895b04053dbe8db879925751f0e77d8955019a037c7b7823f256262c43178f0f1f4e39d40b08eff1e1206c40db81b51dfa529c78b8f0b0f8623b27d3cf192336260402980551e0e3c344a683b11e261ba42398fa69edf0334011919b1cea48ec77f91af1edd48ee4ad8efaa35f07e4780804104023c14047895503363bfc0da8f0b054a3c4c07a847512e51f0e3e187cb24a220cc8d781ed03f208047808f0504ae09b413794e91e0d46be11f98b10c5e3c3c8c8c47f1f3d080e77f81b51e1606dc78b81b11dfa255406f8203047e4ac43178f1b2476120c15687c92a22205c43980f32321080e77f81b51e1606c477e895504060804a7c8f0492b739d44aa80f102c24cbc78d92b103f23c04020807b0f261f044ad819b037646bca53814aa65f39d40b080f103363d0c9978003000a01049248f0105420a9c4ad8f0729fe3c12997c16112aa03c40cd932f00f6003ca7b532f840a01944aa819b01e24ba491e8efd055a06ec7854087819a021a4aacfc501be4cbc73a8955040a058478d8eff272606c40db81f929da529c78b98b10c5e3c3c47684ef08fe546e3e58833081154360de877ca65f4cbc066823b02863c644c08f07049e4d24780532f819a037c043823e92ab3c6473a80cd01be09441298f011e123c1ca768319062a3bec4aa8eff074653a4178827d1e594ac606f823f1e3262c4787862f03360334997950d2a363c5c23f8fc11df613bc958551b8382070c0db8efb12aa3bfaa86cf192336108402997bd129a28ca997d8b11e1e037c11f8f191e2a18bc066950d265e3c5c0e081b71df63bfc4aa84eb1c32466c3e580551066588c786532fb1623c3c23f84e7265e28b40ab8efaaa1b3c540df81c31df6146478b84e9145953e61a8985ea7273c041288f18a65f13a40cd80df047e) (q (ReplayFast.packedGroup 6 0x3c0c1a882bb1e0a008406782b51e0e232e978824724b10d460bc80791e360afc781811b1dfa0b0478582bb1e0a0cfc0f98435249901e60bc8f451e0e0abc1588f051e06395c3f380790c5e4904765923d1ce901e672b87e702f23d1478382b11e0601a408d8efd05663c2c1578f05067e07cc08e83511196023421a923b0f5a33fc787863b2afa3b2c73a807914d933fe0bc8f451e0e0ac4781811b1dfa0acc78582af1e0a0cfc08e83510d4e038c01a8419238e509478b8f190ed618cc67f4e5782363bf40bc8f451e0e0acc78582af1e0a0cfc1588f0303e610d472b4f45a72a3d0c46587c31dae3c62465c17901c6033c08d8efd086a009c01680b7035206740d38f171dfe3c2c8d5804d29ae0af478d8e751e0e3c0c12388cb2c063c3a465c0150f633d1478c417982f23e9a35ec46f091a123c2448f0f1e2e1ec478841799f823c0c034811b1dfa023421a81a70d7a433c0bc846f091a123c24487b51e1e3c5c788883b0f63155c46541798d7a433c08d8efd034e3f04781808d023e047421a802d002a373c0bc862f279e3c3c78c893524be3c143d886851e2e3c4423f85571f1d497e21a81f3067e4904926c7e71caf494412d4935802a09241258f0727d239d23d8c6830d0a1b4438f8743126a49320bcc6bd219e046c77e8fc11e06047c08e80351cae05e49638f1082f300d435e817924be3c3c867811b1dfa023421a81a71f823c0c034811d023e395c3da883b076a01a400a8dcf086e1554926871f0d061ec2926c7730a2617420bcc6bd219e046c77e808d086a069c7e08f0300d200d408e811f1cae1ed441d924d0fa6042c6e78f1725963c442ab8179067e3c14341871f086e0ed4787851527094b2e77e92c780d21a143d8c7b11e09395e6e792c71e2e11fc23d8f0f1e224e143408e56a58f497c958cf691e1d497e2889384a49b1af4867811b1dfa069c7e08f0300d2023408f811d086a373c06392271e2e3c4c23984711e1e3c4428893cf22a1489e23a8f128d7b1af4867c2051e251af678d811b1dfa069c7e08f0300d2023421a92272476031c3d7886f105a1af427290cf29ce3c3a867c4e502363bf40d385110a0a3c5c78a876b219d1af608d8efd011a10d40d38fc11e0601a491d87b310e6493478b86bd24af18cc78c46bd8ed610d435e524da47600d49d98f0f1e123f04781863b00d2046c77e808d086a069c3d9921b023e04740108dcf063a558c11c92450e3e3c140f78f871e023c1c30098cf299d48ee08e811b0906120423e8f171e1e3c448e39150a44f1d1408f811d1b9e181c38f464d8c8a193438f4435a44e3c6c91d8f0f086a031408580151b9e0c0492b862f0c861b44369894530ae047c25c8efb0ba23c5c92688eca4af10d414c923f806608fa913c2ad244e3c2a91dc43522fa0c0421a80351b9e0ab41528f1b1e0a192c34198572709489e7ce8434a19705448dc8900936f502477d497d847e25163219888886b3c0c1518f0505523c2c4be8345006a00b40138021060625141558f1b006600546e78683086a3c5c4db84b52d52144c09249b78eee50e425c85d0886b3c0c1518f0505563c6c3428f1105523c2c4be83451dfa0cec14e8f07002a00b414c894527d239d401394d71dfe3c4c062810b0aae05e43e887d70f2e20ec21b843500120ed4a638f0f0836119c78a497d9e060a747838015005a0a644a293e91cea0aa4785802729ae3bfc0728f1305463c141558f1b018a02e401a80331b9e474c34182e128a20c04c2b877721961b4478b811f270a3bec4db8f0e928b3c0c78982a31e0a0a7478382a91e160aac78d80b90532042c00a8dcf091e3c5c913894512fa0e4c1808eff072a0e7434185d930ba0ca492b8efa928b0aac78d84891e22123478783b5091e3c5c1518f0505523c2c062810b06760d1477e8557128a05e2913c2ab0dae3c6a865c7752f2540860d681af1df63e9e7948f0a9da700540ac4ed18972563a758c1591df5375e23b8f111c221eac1d98dd69d4f068c9654ea58c660aac12582330fde212440d94be914306ac033820502c23a9475387930f2e20a43e08b4f029213940078017129a3c6c59f8f0f08e622849dc862f1da13a9e10292ae9d4b06ac033820500060024002804102923c043e587c529ea20cc31788a11e1e192c78d894d88ee0ab43d748f3848e0bd2451cf0f114618c478c48a39e1e0ec42398405105a210c92586e31e3119be7868f0f076211cc0358099040a005424388a31e3619bc77f842700da04149f492e725de0acc7818f051e1618ec0d098a7277119be00a804d020e10942f4866f03d1228e2438015056a22569f484268ce320cc7868205002a373c3388f0f08e63784491938b0dce3bec2728f1b0d020564784880f8602047cc4346718bb619c478b8475100341dc78c46718782176c29182051b9e3c6421686e920ee126c23b84491e361a0428f86710ad63c0440093850c8e46cc919480180a601cc6e7987c8f5708147888e1108e21252338c1c500e60b0c78c80890ce2228c3d546719e32093c044820d00e61074786894d0ce23c2c79591aa8ce31ba42ed8205073246c43ff8801100a22543ef88490ce2408424d862f1df6636470847ab838a0b0c73a8109049a05b48d58ed30105124e2468015056a4fa40448f1888cf03c4101c16d255d07261538258817f) (ReplayFast.packedGroup 6 0x3bfc785804d0bd23b2c73a8f1b03ce3c4c7c08f0729a60e84abb41e78bd2033c07194eb070a079a114c0bb1e1e139435e8f0304523c6c86692d900f23bec21a80670f5e498441686bd1e0602ec7a28f0e845308a435e8f0301763c3c03c8efb00ce10d431d8f8f01763c3c35e8f030c761a9c1938f1709f23bf4013802d002a023c04889271e0a3c44243856f01ca601c34396d884531af478183271e2e13e477e80bb1e1e00540718229011e02447828f11057615bc78d85d10d0e18ecb6c8926845308a478380cf0d7a3c0c03c8efb00ce10d401087af24c208dc78d82bb11963c1211bc0bb1e1e10d431d8f87046d08a635e8f0301763c3c03c8efb00ce10d415a82af1e363c1431d808f0452558a35ec3271e2e1f1c15b8f05011e10d41588f070f8601e477d8067057a3c2c0d587b5107625f43d9881701c6042c00a86bd1dfe0e6492d81ab09ca17443b4837292fb13e477e80bb1e1e15542b796511e211af63e382b71e0a023c21a82b11e0e1f0c03c8efb00ce0af478581ab0f6a20ec07183271e2e13e477e80bb1e1e1af427284eb1e2a17a45c391a31e221554b2846bd8f8e0ac478387c300f23bec15e8f0b03560adc782808f086a1af23e3c7c701763c3c03c8efb021648fc3178409105e46dcab0917c8f8f3c4c1938f1709f23bf405d8f0f00f23bec21a803309ca13ac78a87c7028e25f478d89811cea058477f85e9170e3c4476e92a892fb13e477e8123024200cc6e7897c8f8f3c4c86780791df610d408587c71cea013477f819f13023c6c8669248930302ec787807900663c644c08ecd1e0d1f1e03c8efb09ca3c4c867843502161f1c92181ab22f93b2e247877729d52e1e2438b868f8f0c9c78b84f91dfa00d400a809100063c4495784870ade111c3ce85c90892212497143278f8e3c0c76580791df606b405d8f0f09de13e477e8123024210d40858dcf219e496c04780911e0a3c4434383270e3d3b76317823e9d973c2c05d8f0f021601e477d88ed0f9620cc3e287c71e0606b42778067086a433c92d93b9242d1f1e05d8f0f1d963c6c31d80791df606b427784350216433c3e3925a9d9701e477d81ad01763c3c27784350216433c866925a918b49c478a46bd8216496a205d423223e102a27cc4f9238e3c6c03c8efb034a023405d8f0f086a042c013802d002a0ad486786bd01ca4fa40838e751dfe3c4c0b0847324911af68e38f1b00f23bec0d2808d01763c3c033843508de122424787b51e223c5c41983b509de100a27cc0bb1e1e3da478386bd1e161f0c8e38f1b09f23c0c03c8efb034a023405d8f0f00ce10d40858027005a1ed492d883309ca13bc2758f171e2a123c8d5877729d649c408446bda4761f0c8e38f1b09f23c0c03c8efb034a023405d8f0f00ce10d4013802d002a3b743d687b3118a3b2c41b881709ca13bc2758f051e2e3c5435e80e50d0a3c441da84370aaa601c2e487690bd20dcc1cc8efea4771f0c8e38f1b01763c3c16082bb1e163c147b48ecaa38f02ec787848109f23c0c31d80791df606940468067086a433c7c7c7b30f6a486c4198f45a6fa08e227cc03309f23d143e195f31e0d3d1676e8f45056e0af41588f051e163b2c7834f4589f248fa76ec0bb256113e67ce84f89da31ddcc034ecb81763c3c03c8efb011a0694085843524b613ac78a84ef1e2e019c3d98817067e4d14798839526523bfa27ccf0b01763c3c7b48079017605bc76590cf0c8618bc77d81a5011a3c3c0338435021600d40108027005a00546e787b30f6a031c40b8833236e23b4ab58f1709ca123c20283b51e2213e43b48ed10ba13b2ec4885a50c9e1c6409246718086081469684971e221124ab24637868a3c121a8c1611dfd02ee03c8efb00ce10d408580bb08de122c242848d1e2e3c447898f1b035a024410287b524b621242748f1508363c3478c86e31d2502ee03c8637236e1e643388e7501763c0c1a88f070f56530420d8a6d82f23c323d5c7c32b463c621a8c03306a20ac453640bb8ce239d431b91b70f321f2490d843519fe3b2c78380bb06a119c631b87cb109200b4026841d083e3bfc7898f0d1e2a176c3d586711e0e0d44249927c9d9710d491e8e578c9a01fa67fc24711e6193600382308c6f01e477d8035002a373c67f8f0b0c6e02dc06181ad033e06941a88f171dfe3bf4783804d0242048c73a864d1e06091c76584191cae4f3ca5d87b18f623c6a765c0791df6042c27284fd2982053272bc3511e0e10d401a80151b9e106431793cf046e3c6c3f786e71092206c24c86bb0ba63b72326c2bd0c9918de67f8f0b00f23bec21a810b006a009c0a8814909ca18dc20c8e750c5e058477f8f091e263c641028ee312b60c547814cff80f23bec21a810b006a009c0d595610292139420c862f0c6e39d4a60816108363bfc7868f131e323b8c021820506a2256c7838f030dd2094c32589730df225424adc24b12c6491231bc04d083e256c77f435180f23bec0338435021600d431b82b105660abc7818f0b1e0a06ac0478351219e1eba31bc0791df610d40858027005a005407293e901ce041c73a8eff02c2067c0a49249236e000c31b464d80f23bec0198dcf035a067c0d28f171dfe3bf4a0581210c9a08fa536cf431e36192c11f43518f8a49840a893552ac505e69fe8f1880f305e403c8f1b057e))) (q (ReplayFast.packedGroup 6 0x9bc12784733005096e78c80871e36124c78383751e261ba423e8f01049e013412d8efe88fb19bc78c80871e36124c78383751e261ba4067804d1dfe53b4781824904b7096c423880308f9096e3378f19010e3c6c2498f0706ea3c4c37487c3009a3bfc12d93851462492c3f3d44f1df519be78c80871e36124c7838f130dd21f0c044806d00f218bc3258f03053a092433787ff100a4984424823303da07bc78080530072096e1dc83c104b63c32337c0871e36124c7838f190c963c0c12483751e261ba40268eff23623cac785447da3623b2c78594351df50dd60438f1b091a3c64044806d002a03940268eff010e3c6c1608f0b05763c142498f071e320afc78182491e261ba48d887ff24c24bc2043cf19011201b403c80870c6618c47818f0f1e26081423b86e306ea3c0402981f900720ebc1dc83c11e1a376478843759e32021c3188f0f0c663c0c3178375019e497411f43759e32021c31786311e1e3c4c3718477040a18cc78194fb1e0a0a9c044804d1dfe005420e841f1e1a3c542ed84991bae211c242880325ce3c1c127826f05ad021e0438f1284730a843d74087810e3c5411c8f0f1e323b3478386e3040a013477f84211e1a2314451882d1e2e210c337825a810f0dd449382391e1e3c643718205090201ac044804d1dfe37844218849105a101420483b509ce13ac7888f171df6260424380870f690dd611c8f0f1e323b3478381050dc6081424086a70112013477f80150ca64b9c1ba8f0d08423c546f08843105a101420483b509ce44c4788437584723c3c35386531e32022400a8ecd1e0e041497386e3040a013477f88c5114620b478b8843090e096e7498f10847308e420a82391e323c4c371804d1dfe122c78b85d904b6367c20f85f084b71a9c11c8f13009a3bfc2458f170bb2096cb94869f187e0d945b1425bb1aa17ba11ccf19011201b403c825b04723c1c124824f1e063c0402981f900720ee41e2923284733c640448087009a3bfc0368015020a4bbc9f492e71e0a0acc781808f03e63c2c03481a11e2608e410292611299096e78c8089002a096c78183751e0e0414973437584b63c0c0268eff1f3a3c2c0d083991e2611dc78c86e505861a9c78986f912a2253c909425b9e320224043804d1dfe096c78b81a308fa3c2c3f38f070f861b941ba91b08fcf096c78b804d1dfe068c2418f190112021c0368015020a4bbc78290cf1f1511f62418f190112013477f80151eda3c1c15993e884b73c640448087009a3bfc12d80c3034206747858efd1d8a3d9a12dcf1904b63c1c3e18f431dad0dd60348f19011201b403c87ff0ff64984a1082332afe3c440f68f010782014c01c425b9e320224043806d002a041497793e91e0a0acc78592410fd620543f3883700f200543f4825b24c611f41ba425ba4821f9c92881f306d2096a3f4c079002a1fa41b7847d9dfa0cec90385550ade3c4423e8f97086d1f1e3e381809da711cc0ed97f920ed3b2e0268eff23623e9a760c29d08e618d483b8843105a49849bf48cb88e6067c0b184eb1196004c50248cb82c6232a72bc489056a4fa24c6c0791da5260677f81a3033a3c5c47c8efc92fb013477f80790bb2176c9a58f169197067c27580be918b11cc99148c3809a3bfc239848f1e2e176440041e79e1e3c0c14e820508de3b5478d8489091e3c4478b81e725b244aa0f3c1a3035a3bfc77d804d03ce39d448088311066486c3ce8e568ffb3c1c37487c3047e07e41008f010ffa3c123d5c0311e2e11d410294f51e0201043d5848d090a3c6c7888f1904a21b8c03f8d2d0f3a3c3442484990baa51f23d5c641002a5542018c015091600c415886412aa100c6018848b1b9e3c1c461841909ca14447608efb29821eac3c987c1047e0af40a781ab1e15230e1028037075e0ee41e08f0d1e2211c4c288f1b0dce3762018c48b083613f4786841922a2010c0188f111e32228478382530dd234b2450c0150c824b9a3e3c33b28011af60b08fc48c83041c77f85079e2613e67848319062a3bec4508f0a886b0104073846700fe3bfc12681071e0d0c9e14e879724c233fa157c2470f86190478c42379df606ac770422982b213ec28398528177068405d41e780f200549c3415180f200540ac84e50a223c5c3b592cf118e498c19d8555240e3bf205dc39903b501e605d8f0f1ed23c4c0a880791dfd054605d8f0f0d7a3c0c016802702a23c6c1938f17313e3c1c0f3804d1cea4b644c641e782a23c6c35e8f03064e3c5c013802d00f23bfc026989f1cea091c783407982a23c6c86690cf03ce1af478180bb1e1e01e477d8067086a042c0cf93f5248e1ebc73a8163105a23120a8d0cf03ce02ec78780791df600841148f071e26054477f93f5238a39d20a8c15104523c1c0f380791df61af478190cf086a02ec787863b29463c2c1d0810705e2539c3709106845302ec78786bd1e0618ec86781e700f23bec21a8f870816067c77f804d1cea3e04789415183ce1af478180bb1e1e01e477d843502a208a478d863b29463c2c1598f071daa3c4a0a8c1e70d7a3c0c05d8f0f00f23bec08580b70f863c1c15a82af02a23c6c78288c30f9108a60f380791df610d408582c105763c2c78281ab25f9079e86780bb1e1e01e477d84eb1e2a139435e8f03064e3c5c27c8efd004e00b4114819f0356) (q (ReplayFast.packedGroup 6 0x39d400a84f91df606ac0d281ad033e3c2c77e8f171dfe0ae404a91ab1e0a3c6c373823729824a442f492fe846f0d44787804d1cea021c1378f03048e11f427c8efb03563c2c00a81a51dfa025403981ad1e2e46ac78d8f130dce0ae47828237053a1f0c24987930f3648dc401924105ae408c317826d1e02482c20c44f9846e2632249c04d1cea021c1378f03048e1f0c95d423789263c2c23e83511e1e01cc00a82371df606940d68efd1e2e02548d587b0846f3c4c11b83511e1e09bc7818087009a39d428285111e2a3c5c2ea832710862002249c47d06a23c3c0d581af0fcd11f62498f05012e08dc1a88f0f00e6021c1378f03053a013473a82470f86019400a847d0f5e0244788848501ca0aec78d84f90c5e258a27cc26f1e06495c4934493846e021c1378f03053a013473a87c300ca023c3d7847d809a39d4043826f064e3c0a205c04321a10abe1898f08846f3c4c9138f17010e09bc781829d0f86013473a824708fa0abc11b8f0b06a23c3c039847708e23c6c788809923550abe20583511e1e13f4789804d1cea030c1a88f0f010e09bc78184711e220abc8a8447d86a23c3c03c801502b21444205d2271e2d051e03c801509ca051c758439ba5b2102a1a8cf13010e09bc781829d009a39d412387c308e64b64ac142b780ca1ebc4b992610c9909be13782bf1e36021c78982b71e0a023c15e8f0b053203543e1804d1cea11f4780835108ee1f0c0268e75073607e4038804d1cea01e401d804300723c341f0822486a3013473a8351010d11f6020824d00fe1e4c3f9949a87373f9c4b9426f84de3c4a1a8c2531e3109be03880870586005478c808901ca1ff478c826f082a3c3a137c0871d9a1b4c78d40879e0e021c78c425b808634b211ac4f91dfd08162ea93a921a1021e0268e750112021c317826f040a3c0c45094f5219e3c0402082351e1e18c478d807f0912123c3c98f111e2e20a44808f0909de4e3a11ac2b1009a11f473a4205810e022400a86330c6a3c6c7878151856a4c12043c04d1cea021c0388f030496252c0268e75010e01cc0388f03049601bc4a9874502a20cc20f3c2350082488a0a8c06f1df6013473a801504b62372043c089009a39d403c80151b9e021c125825104de3c0c7808f0925ce07e418d846f0622433c9c88f0d082a3c3c9fb86bd2c4a3bfa043c0871e3602240268e75002a0d441028f030ca60aac0f392ef01ca3c1486782b324823c2c3f5881510de054477d81ab1e86256a102c351010e022400a92e7082a3c3c2d28f13009a39d404480791b9e08141cd8f0103f21d149c88f0d118a010c419879d21a10d46044804d1cea0d4478188a1056253d478090cf07363c3c23ec7ab1e250f1e900823e8737013473a804108de504403f8f110f26121c4148f171f3e3f121a8c0871e3602240268e75002a0aac0f392ef01ca3c1486782b324823c2c3f59237102a21bc3c983511e1e1204ac14351809a39d495d807f00860544786841b2981079e155804d1cea11bc86795831e1e122c2428f131e2e3c443718eed1d4a06a40d781f31dfa3c2c7828345299e07bc78040878112013473a8015056a3c4c072820508de12342448f0f1e224b54418921b03ce09bca0880411e0253d40438f0284df013473a824b04a23c0ca7a8f0083cf00540448f13009a39d42448f11091a3c3c96a88330f3a20c490d848f1e2e11bc10280871e0619240f38fc1255e3bec784825bac4a0d420f3c04d1cea01e46e78005008601047868f0103f24e4419189b6810f01343c28e74809b09bc317804d010e11f478340879e260134137862f04b63c3c0438f1b1e320224036801508e61ba40f382bf01ca12244618f1110860ed4c53404d84de18bc12d8f0f010e3c6c78c808900da01e46e781051e0e3c4c23984931e061924026824f1e023c2402981f9062200e44a29391075e0f1c78684051e2220b49c1404d89263c0c78c81051e0e3c4c374825b1e1e11cc0268eff07363bec4be9077108e200c8d894968737124c7818f19020a3c1c78986e904b63c3c23980e704de18bc035804d1dfe01b403c819f073641dc4218847107e20b44018405118a10248d88013076a3c34785887f1e2201549299264873709bc0438f1b09263c0c3218f13020a3c1c07380d10c5e096c7878f19009a3bfc00a8dcf0ba6176478b839b053e3c2c3bb9621063e51542e7439b833e11cc035839b105221fc009840487371ba43fd839b05b1124e12d8f0f1e323c4c23981051e0e039c06880cf04de18bc044804d1dfe24d414e866f1d8109be12d8f0f1e3202240268eff04de3c0c31a8493019e03440738105126a3c1c7898ec1053a11cc337c97d1d1244aa249c25b1e1e3c641378f030c6a021c78d8089009a3bfc03680150926079c78382b51cae3c4c0728f1108e6123c1da8f17080a463492541e79e06096c78c808900da0054124866f01ca079c789466f9e32092412d8f0f0c6a021c78d804d1dfe0aec1608f051e1649048de91b08927096c7878f1904de3c0c31a847d1e0e1ba4789447d84b63c3c0438f1b1e3202240268eff00da005415a8e571e260394788820508e6123c1da8f17080a17644168843092a531c1bac055233509be0438f1b009a3bfc15f94fb30a253b49bb8f0500463c048cd808f04b63c3c0358f1901ce04147838f130536) (ReplayFast.packedGroup 6 0x1ca465a872911870d8c5af48a3882e562a450c35b195520ee1c193ae90630d7c99048058e5a1cac3688d871aca16c4aa297071a2e0d4c6784801806a57da3fec12d025e2c223fdc7fb025a04bc58747fb969a04ac64b47ef8fde2d140958c8e8fdf04b40978b068fcf35443f385350a6e34f23f6cbdd19891fa604c848729a11f9e6a88d711aa214cc6a147c78b1a36023e1cd891ace364a3d8c1b1318119c63388ab5152e149455247ab837a5f823c2c1bd240d1af682086bd1ee605ac74d46bd82ca057c74546718cde5dc4547466f8a6259b2326c35514c919068dd85ce8c6f1c5438e832e8b4b1834be545a380e20b5a283c3e920d513e625297fc89271eec09a447d885e1a9ca2b44358d2a09a4a8e93a287371a64c6882910d4e4ef21c9d30b0df50d460e185ce864f1a64132868e863711049d342af8e361c4c196423988ea06bc43f42378582535211ac13b1d5d08c608a8182840303dc11c4179a006062c78f414788ea03bc226855702ea1f5c3e9883b0f4a10c400480a0817b155c698408781f24ec203cc05b24c9013636f84890d1d00562778ff480231a5c9fd400f801e0054781400f846e3bec0268e7500223bfc0b0808701ce051c7808041001e0aa478582a31e0a02f403c92e929b63bf20a3c00f05523c2c14e8f0705463c1404380bd046e3bec0268e7500223bfc0b080e7299e0d1477e92bb244a4b3205ec08701a2033c064801502f23c0a018c27d05d500560088eff001e013473a8f9d1e160a7c2838f068023021c0838f07001e0a7c785829d281d003e00780c3046e3bec04380e701a2033c064804d1cea00447818015020e3bfc0b081790fd9005600780111e063c4c23a8f171ed23c3c06182371df6021c07380cb009a39d47838109048e3b8c3f684fd298100467898f691e1e013473a847508ee3c5c78d864b0061003e0088f031f3a003a008c20100223c040f793b700223c040268e75008208041a84011840208dc77d80870196013473a8079002a058477f94bb00221e4c2058f0d017a1fbc9308833028e023c0488f05194e3c420a3c04d1cea021c11b8efb02c23bfca5d840b1e1a530407380650f5e051c20d8f0f26ce434205ec201010e08dc77d804d1cea00540b08eff297600443c98231009a39d400390d08023003c0268e75046e3bec100808701ce019403c9237002221fc0d292f11dfa536c7824011802208c200ac201001e08dc77d808701ce013473a82af1e0e00541ca82350f321e6c05e87df10063bfc16a819f06ca3aaa11ac201063502f61cf8f08802b0abc7838201001e08dc77d8087019e013473a8015017a08d40d281ad033e3bf478b8eff29760c6c3c9879d246e21241938f0f1f023c6c3bb839325e218da193c087046e3bec0cf8eff297606b478b81a51dfa080406880cb0192013473a80791b9e502c1938f0d26f619c2193c061077200e40f691b30466143c31793568637021c073804d257639d211ac201046a021a05ec2371df6021c073804d1cea02f43f642af840208dc77d808701ce013473a81071dfe067c3f6423581ce013473a80652565080604380d1019e03240bcc9351e31003e78582af1e060c6c0bc8f0d1e2601e40478f05040202447888087019626ac780808d1dfa003c00182371df606ac073804d1cea08d47838109064e53041cd87930f825584272841b1e1e23b478b84078bd22e1a1cdc04d1cea09341a8c08701ce01fa193c149244a4c520bcc31b001e000c11b8efb0356021c073804d1cea05e478381071dfe0584a7b92ae82f30c6c0468efd001e08dc77d81ab010e013473a8079002a05e4a5d8eff02c205243e488170f8d05e6161808701ce013473a810902f21e6c3ce880310923c6412986e920ee0b642e9839503c905e602681791ce90c6e11b8efb0356021c073804d1cea019443f87931e2608d418d8a6d1e0d0c6e11b8efb0356013473a808701ce032c06480791b9e08d47838f0906220c6c16b8f01008209344b942d783f24e4211ac087009a39d40838234855f08dc77d8f0b0356021c073804d1cea0abc91e8eac856f1e6495642af846e3bec78581ab010e039c0268e7502c23bfc0838f07048e0adc0018011276e23ca137c54b067108de04380e7009a39d4032898d09ca09bc0838eff055e20a416b823702da1af47848f151e060c5c2828f0b1e1e0684154963285af3c4c4c6847308ea513c78742379f823c0c0268e75247a3f0478182af246e021c13781071dfe3c4c073804d1cea019411b88df25e21e5c7828f291e160684154894d10fe3c6c2388954857317642d142af810e013473a826f055e190478142af8f26013473a923d046f021c13781071dfe3c4c4c684e501ce013473a82af1e2a14142808f0f1e2e11cc0d1823705523e9a157c16d257509be4c6826f1e1e144478b85051e2a013473a8f071f823c0c19388431e2611d42ea880084df3c1c7e08f03053a013473a8247131a13941378793105248dc96c82330032101a137c04d1cea3c1c7e08f03048e2634272808701ce032c06480791b9e1d1c1378f170a16140478a843500fe3c0402182af23664e44786426f853a013473a8247010e11fc11b81a31dfe52ec8688cff00124f043f74237810e039c1cd408786a23c3c23e80870916408478b408788fa3c4c1a88f0f00e609bc7818087009a)))) (q (q (ReplayFast.packedGroup 6 0xd0c4dc49b581e6094c4da93fc997f32fc2cc8c9ea4375dd46ce5217a5ee0cd25bacb7515be197456d4b758cbe19ac5ba4ae586c60d84572521380aa0fea900c4b10a3547b66548527193523a608181b500da05bc0f181e123da0dfc47480e4a3db110c8f641318ff628740988a5ea24f11dca2e5113a2263d841389126a3db15f42d48576a3d31decc4f877c80f700fc078816700f54736047829b0f5d425e35190971b1654728e3c3d12e2620123eac7d52c1a27dc26e51bd89ce13a4823518d8e2e1c6c328517d88d257bc2315131891255c2895c7410b561df288fc44100210c4e1dc8312a21b06f40c2510789221bba871c3eb1e15437e29891e2a1a7150c09d50cf8da24fea866c72b0cca1d3a863c66d0cca2d94bf78b629c7f122422345b38b6638fa73fc1631cfd0a3e11f94fb05620a3a84bd0970c49396e4fa8e5b16a204ac64d50b782aa049284bd443043a18b2847cd8b2e19295e06a90f114ad3936046855708f6520a546c0f705aa56740ed4a578e8e48e472647ef8fde2a340988a569f2f423c7cb8a4ea11f04ac0968c56993312a4a404bcfa11e2f3c096812b1931423e54b8a1f026229827cecf9d18bd41067d48e8304a63e62811cfa91286407a810d02121261b9485b50218dd21b8c84b4fe78e360af27e2c71b06025c327e0c28f29f626927d3cda30a663582189c3130a392cae1b18b2a9f3f32dc58581cf18e53e761a98c729f2f3e5c58c812f14193e5e098812b14cd3e3e15482a521d92ace5598a79039e28727c5c35b19853e1eb39835506c62c92676cca106aa33b27b9cf731f0331641ac8b049ee70d8c1aa8b1a9b2b35a46ca49af833a26ba765c1af1d95234632d88d0924f0c044934959833a2562337c5370cdd3b061248ec0919703e44654b4f833e2d3a6f0c0f91bc13db63989744931f1c944c7443d887a49ba755c19f1d553da604798749ecf03ccad149d18d2627420b9c1a702e53d1612394e4937711e44dd4f438896286a798c47327151d2e2e9874a9e5709fcbd34f29850647a272bc0991cad314e1368c529e371a749df4f198c0e434a78bc0e925853c56171908e9e2700f4af3492982be24a247ec18911f9248603889209e23150ca314db98e9236e2787c69f30cd3c362bf94409e171a549d14f098e7e556a783c6932e5d3c16254982e830f06e40c34f0380da62b2780c30130b93bfe07b8f30810705b40414eb582be3ad26dcc7291b713bf62c298149df7029cb344ef98d121a3c24696449de703fca0c4eed81fe02ba3d5c56f0f553b8e02e91ec935f03ac4d74ee1826e04ec02f947a9dbb0694a784edb88f6112c2ec96073016493a76bc5850be53b5613895409d9b019c0d587b28b4b01bc04b81fb0226017401c91d3037e0d042d281589d970ab49534ec5808209448684eb18d921054b0d4ead87a214c4a374ea58a6e47348fd4e9b893a1c64beb84c49d135a8c3a94e758f1a25424f9c5912b351ce639c89f29baf1a941a396f5060527a611f94f50c0a189a47fc2e728ed1776363963889e749dcacc418da51a06347794077893e1cb4298875113d222e445b88c1109a214c43e88ff239213cc03b85dd0096067c0ad813301f21eec99f4dcf885a4d5c2154641836e19026d3c7412f120bf41c696ca9b2753143a74d8d8e86105cb724d898d5245ea6c3c4170e8612a428b4d818e7647626b8c3d12e0a5b6c30a4d6b8b0a17ba6b2c7430a39221616788849aa318046a4c3eb2b8d35166a28535154d23462fb96b911a256aa6a1c68f0d120aec36f4d3d8b0e136a698c10703d10af61978331057a0f1a696d08b205a05847674a9395261df268bc6950c59304e1aa8c129a2b11cc24b482780920f5441380a08edf17d437e876f0d151e2603587889a230abc3284cff8a565662678d33726e933ae7de90871e8e40a486f90e3089a1002662c50122b12ece1aa8bb2994f11cc9fa4c3f833e075a378c6f10ecd2f760b490a092b3059c4ac4b878e360c0417f951d2b8d2d361c398b9287d1b6e39e85b50db61de25a2c3eb2ec92ab6575953b02aa5322549c3a9074e627c3bd4a5d81de00f4ade92d493fb27f4549812d02622972549ca9302563252547c0ff016529b6360963887b3094430980812b860f62532c169214248849ad4a3188f652d24f8d0d108e656fa4e6c26531d25be24e5c69f127d26de08a81b10305263607f898180ae02ba4becb3d03ca42624b1c68f052a1224ab9495b9ad2369a4aac6971395234e01b826b057657fa3c4c9cd09021e22442c6690d522214b1b45e18e625d14c06948f11a6056c2f049538d32099414a495189221baa4a7c883100e551c30b494d8d2650bc03093a29297252c88690eb04863be24a5c9f11db6094486349358d821dea493d71f29260ddc08d94fb066923b6349972f1e5a147cac248dd8d7e0ffa450c69f28611b163629388900b0f4430a43f587ea579230cc74b0c322014b1c88a11a291d2e30c88050e5a1c9c96d877b071a0e0c67583531a21186640287291b1a2ab43948cb511ba363c3968d6b0e021bf447685230e9614d45f08d49042a12a4a2d9481024e0f34186951f0c3123b63948cb511ba363c3958d910e5a35ac20b854717c219ac10a981131525af246ec7290e5636442ff872d1ad61c9c20b864e900b201446e48df862208ecc2b939091bb) (q (ReplayFast.packedGroup 6 0x211440b87df06e607640ed95191a8d21c680790152036405c80e8fff053e01ac75f84e71c991f2602981f9095f0fbc112414980a6466c06794ed03f221c4029919b019e53b420e8421029a01b40fc8089117a1d145ec81250f92050c5a582d702164c3c986864f0e3e61247b084af024612e492c88ad065e3b4450b88df0291285e0a1819f311606b483a41498842014c8cd8ed10be21d74987862f261610740a48a1712ba446c8909409225125763f38ec28293241c0a4895c942f1ba4210875d0c461a9c029919b0be22d5c5b38b4715ae285c5b28535218e23fc8bc897c96af10842f886e90eba188c1c98b5716ba35fc2c6913c915b10840a680532336033c03681f9011222f4a7687451696107416b87c917b2193cc24871f024612e49a080532336033ca768315261a4c3c7978bdc829322b40a44bdd8d7e1b44c0385f1213e2d9c56b866d16c92f66029919b019e53b43a28089169607e403682d7143b60f4438c5ff04491f26036805303f2053404488bd2336033ca76874516960b5c3e4983d0bfe50523e4c06d00a607e45a5841d029a02248cd80cf29da1d1445e8367077a444cac282d7021610840a18637035618bc987930b261a04945ec8e190e32048c25c864f0d7e1b44c0385f10f9225744388bdd143a610c374911c97bb056c0af90a690e3003c7c48fe9028e3fb23e4c1ab0f920cec8c4826d10e2003c0458bdc90e322b479a88711eba50247b14871a80e41cc857814721711f260d5814300ce1f240458bdd115a3cd443886e91dfe2d5c27790b897bb06ac03381492cc2462c7e94149829213ac0b18bdc9c3302245a58f3a97bb432c7d047c98356003c3e48f41115b057c0a447c98356056c45681490f923d4440b940097b3014c8cd80cf29da049488981ab261e4c34210841d2476237e23884731fd23d648a690a303262f7494188ac917b0c0492e4871a06e41ec88d9121117a44a20a4d257029119be293853117b1192637490010dd240e47b8900f1e3a40cc304c189028d05ce0fc961b04490496304814d0112108420e8053169601b4986930b23364c3c3a280e71c323b243248125200a05cc456815b1e661f143ee81d50c6e284c33791450732448a337c87109d60e6488c46378e8a359476c88df0c6d05ce802810d20e242c485290931e7e42740c784eb02e6432c84895852159049620e8421029a182470c8053261a4c2c98780891d921924086919b01ce1d145a5806d062a0c7c3ae82d7024a1c6425784b50c9e3d8433790712162429485681a524b519be0cf88ad02b61f143ee8f332272287c33781d68c9307e4803905b206a3c8c80c819d02d219241cc904b062a40fa764c0530e8a2d2c0fc806d06460b5c08f925e9c334c3498781f900a601b47c68fa3001e062c70c8f7706323f6270cc19d1fd63fcc0a1811109d6058c8658a131fe2359425a926490e3412c27591428c1310740298b4b03f201b48cd80cf29da18243218f5b04491826b0d9258829b0534304905d063244ea324c189008a4cec9c0460980a607e41128609057e07e4c2886430c5e19249858fef083a49bc0a68e1908e6014c5a5806d07c2188c1f58ef1012e3f14a8e9849247e3d6c7648f7d20b240ec805887101f620ac3d090511e4e0a0cc195051808a063ca5b4ef19de2014c818c0c923353bc631183e10c1207e4c28864326163fbc20e814d1c32014c5a5806d1f8a5474778951d07c26144321862f057e11cc0359059207640c4c24923f1eb6024443880fb0536402c41687af0336418c0d3848f0ba21ddc8284fef9ec218260fc80530c1253ec19b82249ec30eec029806d03f2499404c8b4b21e248f41f592589c33415418c913294d711dc3738498829b49bc210841d00a62d2c0fc806d029a3fdc8af914f02be13ac53582250f96188c1f588331202456c04c92651f8a48ec91e8336829b07e4029814d22ee08fa0a6ce19084201b4317823d1ec211cc0a687cb106645748c8840909d642ec8b181030fd1053670c926f08424c347d490bb021a057c275814c9ec3386420e930d21553d6e1f080952a3a048cac74e19a4de108420e819f1ec2444ca7d862f0c12386445687cb0f8a20cc3ee8fef22a62f740c98f5b05061e2a7f7c62f0d0a457270ccffd1fde11cc70c925789d6546a889d30b24ce014c92c86232226466a8aec47322b9444e07e82928c131d149378421083a014cb0d92570c9e4c443b286a50e32182426e83fa9ec310748a7842122be13ac9378ff72bd21f2c419890122b6014c985919b261e033c7b094ed280e1d14ac29112a4df49bc08c830103f2014c8cd80cf24be53b2937c05324de466a8aec40910e213ac8ae526f80a607e403680c924b9497ea4f8224a4bb54741125257a4ae496292dc4eb219549660299312a4af586c20e953e85df041c1d082eea4a717cc0db85eca49b52ccc20862aa4930c9c24494329b4701641124b2bae1e0d6c5954b1186b20d545884d7fa2de368c6bf85251ac141b66cc8d750b2236c27b7c1651ede052a802d005034a067c0d5906ca00b40140ce81a7202540168028ffea48f01fc789803f001d491613292b6a487149cc12523f80e200e411f84b9293d48f624498512ae212e44a2523ba9f61d14ac250c981f6432291ccf3128264f72913c0972c8d489604692f2a44713a476e52218376) (ReplayFast.packedGroup 6 0x7477c4ed9803a423a769c01d1f892a4e00e8a929baf00746eb4435803a10d25c3c01d170d1fa600e87e89d930074b044ead803a6002556c01d15591b1600e86c4940b00745024079803a01e24d5c01d135508de00e82369a7b0074ac74cf1803a63aa655c01d288526f600e89bc981f0074ad249fb803a5eca4f3c01d31550e1e00e838693bf0074c5149b1803a50fa4d6c01d313d269e00e9264933f0074c3e4379803a0de24cdc01d21e10c0e00e830293070074bd1496d803a54724b4c01d2a85257e00e92ee928f0074a694937803a535a498c01d25d924b600e941e923b00748d54917803a4752488c01d2359039600e80e48073007401c4909803a45b2482d159065d088e3a082228dff4f6c2bb46fd8e06201230ac3d11d5a1bf437f952b0c29240ebad965a91c714d447148ef803a2c54b6f48e780665f7a471d75b2d791a3639e9556814f0074817817f28761104349834519e21a348d580a72b9d23661329773064d1f8e3f18345205d1f8e34b844106361a3430393708f4f50ec38c858108820c6ca0285768caf179438f4305860a04da2f2c01d266d0f8e2d585ec84af1b441ff42238b561de20fbc581077d0516349950082735e4438a857d13f5037600e80932faa00e48b683e31a79036e1a2818481b3011c13a81f1013e1e9c12b40cb8742419a05ec23b303101c6089815880df54140ac401dab6632ac00e406d87620f5200ec01d12620d8c4814063ac8625442c597c28053112c2ac401d803a00a403188e300de239a00ec02900c601bc00e896d06b2242200ec02900c6051400e806f13ce25a448b89ad06aa267c93c87290e5626c44d3838320c900764f3802913be0074036406f922e01c403782fd06ee0cd2039c52b239d009e1208dc4803b032c06c81e30b1607dcad885230cae260c0398027003a04e448e88ef039a5682039c07100de51240398909125a509c48883672b2501ce1b191fb11c501b6039806f2e3100ae34c868a8053245c06d88a1003a00a4015821f2c5d00ae013806d0b0a160cad985470bca15f43f180d9306a007401583fb0052088c013813901ba111c039806f1306251c7b58fb51f663ee47db8f7f001e3eec22880bc80db036c039806d0056009c00e8029043e04dcad984270a9a260ca948947311e37bc9cc40db920a24dc46c807100da00a400e821f01b6032c17689a4926f245c06c8027306a5c7c4af48d9922e2364038806f00da24dc34c87670e221c2c19a839d134925e60b0815b1b79257e4888908926f007401493ff2b6d236649b890511b2303c4af493781b6032c038806d003a00a4176821f1dbd241676489051336245c76c801d004e04dc037806d12f224dc7698f6b1d0a0e8c0b08f9292f325e46f8c7250b0651d249bc01d004e04dc065807100da24dc77f80af0d4a1d9c6de82431be13bfe00e8027026e24dc34c891700e201bc3b382971de31c443859292926f245c06c80cb00e201b4013801d0eca60d42c280af052e003c1d18f39048624da76cc01d122e009c48280d900524ffc11286a30ece60d4b8f835906c625b24cdc91700e201bc19583771336257c4828c0f805200749ff806f00da009c09b82251d5e1af435193d692bf303c0368071122e01bc013801d06560e841bb81371d5e266a482c90506ca257a769c07100da3eac74282471f593b261b188e29d7f14a48e44e4d8afa51e270cc57f28d535fe2a5906e91e748dc3c988f29a73044469c4d4788e6100a69cc55502e913ce29584f299f7068c0eb4cbf89ae6102655c54b0aa20512607c07100da3b7a601c5f72f892f762c185ec97b3255438c943a96bb17dc32d86149237160c48d4b5b95e65d046014b57895645c25aad3ed023606e4aaa4af795ee0d8c6034b4d8e3e0d1ca5e46a187d61a8250ec7130e2a153c8e54a178c0a07e43134a05969a0e1c9f3493b889a227a365c6cb127524be497818f03163e8a497c00f03123cfa46fcb5b16aa16645b448bd8ec21bca456c0952cf521c6bd68cbf195520462be858309751f3e7ab819321351f261aa8c0e8d770274007467188a201241d888c531ba0f5a05fca05002602fa324c56b090e6192240c4810811191623b82a10dce1aea321c7470a3a3b6438e837282f319940bc4637978e34e43348d328c1311c4226849524fe028a25bc69f0df50dcebe5989285af1f9c338417999f60d546644173834e505c19f88110f9e05da0a6c71f029312e425b8038824b014c8cd80cf29da04940fc81490c8648ca0a4c14900a6466c067817329d90526029919b019e53b409281f90c8a48ca0a3c6a503d504960298b4b03f201b40a680892336033ca768745117a0b5c50e814900a6466c06794ed0e8a05340448b4b00da07e445e841d05ae042c1de930f261a0494764837326260cbc310961b1eb648fcc248f611da24044801903d1e3e410c0bc819d028d0dce0a6808900a6466c06794ed1d9204940a48745169601b40fc88bd083a4c2c16b80e701a20334987930d08420c5431b87c91fde0dcc0b98945097224bc2e84373862a0dcc8278f752026411c82690491e4246f4022819331ad0dce2f8831502162d2c0b98945024612e4802864910e218241b9890720123c9482b814720bd182678e9039206640043048f7086e7176c1cc83731ef6414c0b48ed286e70e6414f924b108e))) (q (ReplayFast.packedGroup 6 0x5efa5e6cb6b0d36050c37986a7252a1bec0448b8712c2379417491db30e248ac0828ddd0c0258bcc2a8d49283a1e3c905844722a22f342be8523278a17bc0ac90090b161e445314de596d6050c871869b0de623fc361869b252a022407281dd2c5e615490584470afa35362d685ee906320c42624d458e464e625aad63b0a8615fc5aa851a989f1c8c3009848979b02246e7842b01a237925dbc08912da32ac3124ad5a0aa607a4becbb906b62e7a483cb7f181a5ed23c7c7470e4602243008f0b30923b6438f83f330aa4a6486284890d1513ee62783611999050e5b58143081b0fbc785414382861d245b5869b0f1e034448384fb0aa6607c206905489f702245c3869b0e8e13ec19c904302aa3bfcc3886fa89f70344209981f0e8e2284a0e920b179a13ec6a6490781a22dac34d87490c5a35141f983e12336241c2a990550855241e07080d10112104c48896a48f1f050c3a48b6b21c62edc2a9904911fe3bacb8d8e9122b25c7c45091590e92154c4be813b283a05640d989070f1e1994503cb2306aa2c323c7cad515ae2b4c566878f140d3a460a18749176e154c82488a102861d245db855320923bac5b5897d0d36482c5e687132b8e0fcc1c9904f2532524c5bf813b0cca27f4748824b1f9141264be874920953baeb178b6a9d3708fcc289758976f050c3a48b6b01122e1c34d8747176e0ce482181551dfe5c726a6c723011246cc781896d084d351634d80890c5a60b44b64bb791422dac0a1962f11fe1d1c044920b179a055c0f18917176e03924bec7ed0cca35144be85371455351629897fe979b02245c3869b2092410c1ce947696ab070cbec4aa98c0a08fc157493184fa24c49bc817b2ae120c69448831302d2726158829092fb35343328bcc82872dac34d953f0e8a5ee482b83f30bfe62d40448b870e461d2409d8143067207946a28f630aa60b5c11d897d1dd605342e38aa92279050e5b5869b2a7e0fcc75897b90e8a62d43a490e301122e1c47f89c907022d0c10f8143142e228c16b4b438d7e50b20a1c69b2a7e527c47f9419316a04ec1f997b90e8a087c94c8a172926562cc69841708362d548cf8907028628845a88b1316b21e3c5b441438e8a562c20b98b523de22e458f884d02863a6c5a15057883a0494ac55055a70a1bca829d15108c9133e267871ea0a32e8c1b18adaa09b5c6c149504981124124ae380611336413c19a50498d361c6c8264fdb8e364122775ceeb1fb6059c84c504f8d36285cc28942d043d4136302833530a253d437a504b8672079409d8fdb213227f433289daa0935f4c31350438662410c197504785625622821ca1730c135162ff87450e460224a4f98490b463514bd44f258e820e447925007824a10a277cc35b2ec53b8677094709bcb454477c4bbb8afa1d9a5bac38d0e8224d25b6c08920852dae8038b6d16ea2eec6f2866506be2daa6f2d00716ea2db46f24b75a00e2db45ba4de59bca2eea821c69f12621bea5bac7490cba19ac5ba835f17792eee692866517752db68038b6d11422d6c3a4865d0cd62dd41b18ba29b0b486c6c2503f8fda199432e8db5146527260448917139203925dbc37f07552dfe5db835506c22dfa5dbcb9306ae2df25d4cbb706aa2ea281ec0cd01a2173281dc0cd2fa140e63a2832d065e08f40a99552a06f1c94255871ea0670fc4819842ca06b1c944848d3c89c70fc4216805109c540ce02884dea05f04942134ddd8d26377280ec5730ec61c7a80dc17d0695352ec028d4aa02f2f2c2958bcca02b0d4c62b5013871e0392808d1a91d3e610a1c5c057052d0e261c4838b01c9403e3b086faa017105c3039702a00f2db435f9006a013109cc208eae97870d6c5cd4a9997520d6c5e14a63954e2a6453191fd1441401ea298b6ca00b2c6c2cc8b1c920b0bf448250038522368c14950018b2230d27ffc7190a12193a7f8c2dd24553fbebf284dc9a8b1c64286977e919f233c529852f1919233e293853514a9214e6a285270a5e2a620a1d1ef116e214c8ba8729119e3db42c883670d4e46340a1865289eb13d46b98537154d13d629597fa82870ff4c69814309e93ab61ef803896db2db4333866b0e923ab456e4f219e4203927f6c1bf00dd3fa6aa2848f2c713f4e24782b501c93f1617e83772d965c7a03bc59100ed190e0aa86429f6f169cb9c4fb587ba118a1f1c57d07c53ece1bb83a899f3331c1aa8cf89a231d146884fad8e4a1534a388ee10c0e60f2688c2b3056a3442482c90506953eae17e834b22b20cd27d0c23b2efd3e263038d3c933b1644a8b884d13393dee14f82389eeb0d7c1b18c729df73bec4cd4f7182260cc27b1cf0130c53d862c8852b0f213ab61b1949096db1d24a48836316da19b456c4c9989663ab22a0c54119313d762d392009eb71b4c36a80e49eb31b4caba848527f53d061be87412a8a3d04b1c4f5185ce1bda7a0d79529253cee06880e103c13ce60c788b49e6b170c0724f2f8dba0392793c2b507553c962db877c9e471df4bcf877a9e130a4414a8cff82020bc209cc1390e825c7caa289270b6e060a502cf0914091e3eac3878f19fd3c860ef85f2827316ac09c401d803a489a456c01d1159190e00e86429e3f0074c50414d803a05320a4c01d02910dce00e83729dc700747714f1d803a47a277fc01d212d295e00e8a569df3) (q (ReplayFast.packedGroup 6 0x2b620a1cb6b081a050a49ec11325ed225606f9796899f1c8c31084ce90971cb43958ca290634e149d987788d9b0cdc9bc86d7088d19bea7d88308c53401cac5431d815211a20a1c143063a0e0c366838d10950c76775862902861d045b587230e92022444a893d063a3c943be85b50b561dec33286a31b163b4cc28832d06721d9c4f385e707551996a0e920b043e12ec8d9431d9dd62254366866f127a18a40a18b6b0e9225843518d8b176e19946c580890d463b4c3a087231fd258e4c28855315260cd40a9831d13ce18841d5930d0859258644a86cd0c523bac337893d02860224a0e920b043e266c0fc86650e82485caa2493d8c52050c3a0802500c2014c3be93b3084d241e4f3989c912b1a340a1484b909622541a98b930cda318a44acb950cda31da425c35b19b51b360a18b6b0d361bcc36698bd0c5225844258061112a241c39187410c4202245c3871f0d9e62f43be893d023e4bda49ed4ed066922560448b870d361bcc36698bd209e24f2425c14316d61a6c37986cd0d9e0224c5e86290e821c8c3a495c70e361814bed8e9b127a212c1c888950df5212e42595c692c3050c367808916d662f434d874931021c6c3028e9b2f8224f4425890787220e345b68906927b1b3c3a088ff0706551407281c10669212e19c8aa88f1f00e465597ca8cdf5e9451a462996d6022431483f307c20fac4cd86950f1d19961ad866f0cda1994693481186c62dca367c38f0d9e55b2281c36115ed08d649e8d4f0a6e2a520a1cb6b046a050c266c583124a0fbc2a6842d250217ca262c6953165050e0a18b6b098a19b433285031ab633246db8a370e5219943368cc916d62afc29a812f0c0213323c7c78f2c5d140e5b58695028613145b585ff0cda18941e68503192e33444c889608a072dac77385ff0c4a01840a184c50cda08d4391808907c22644281835519ce34f468687672e3e048c4084503b03a18941e6884b0a0604bc26645038a062654563499181123b9c2ff862500c20f844cd96cd0f1d25864ca8ca4898b2dac30084c48ea31d4445c884d100e2326b62830c898b050c2628a3513222584097853516d623246dc8695099b1d4445c884d0c4a0f3426648c996d61a545b5862907d623243c7862693232f443308bd291932dac04482ff05fa264476944c596d61a547758b6b0bfe1d1411a8143011254fc03083e11336232476c84c50a4628bc20b84b502aa1472517c84b179614bc515484b8a4e14d428144c59dd62daca9f80610e4602241f0899b0bfe08d43a4884b0672232476c83cd1a7a1274091971f175247bc45c884d098a2e641aa8bae919354fc1f080610bfe1d14391941d043e285c05e958b082e106c9e78811097661542b585ec909702245b5953f07c23bac030899b0e8a415c2ff81430e462b544b6884b0a4634f4531983d023e1af451585270a05212e3a28eeb16d654fc030872301120f844cd85ff15aa05344b6905716d654fc425808907c2266c1e685ff0e8a08d40a187231a7a298cc1e811f27ae1af42158a3b145628bc28183fd0e5216648eb484b96d60f841e6808913362dac2ff874502861c8c69e8a63307a047c1978eaf06ce28ec5158a2f0a064a242cc88c910952b56044953f07c201844cd96cd0bfe1d143918a17065a0cc43c78fec94c717fc3a287230112105c1b9823b2b1528de3518c4a946b2e8c3308ba4926300dc498466f8cde2efa516c6a31db108d65b5840d0469272606f80cd05d90c7618e815300dd258651a8661146d19be3308bbc846b3bac0a1823516d6022434a8f0b079a0fcc1f083eb13361e3c337866d0cca36dc6ad89951af519be5b58143046a3c2c1f58eeb0d2a0224300896113923b6421a866f30aa4d7434549c9b1d25072337c08916d63c2c1f083f313361a543008ed9086a19ba4b0c9610cc22ec24c8c6a316fd25865d98ba4926300d4012920b0d462eda418c9c9047d1e462a98dce82f305e42b2866120a119be1a48b7e82f319b40bc4565974a0d8c56e423596d6103411a4503954619b451642358e8a2dac314823520ae58ba11acb6b0e46050c2ff8503011218a41f983e1133619bc3a4855308561e443a286510d2a3d8c69e8339072a15946c58ed9029a042c9e8811f02460cd41cf82348acb2dac2ff87230e92154c04483f307c21a5421584150aca34f23c8cb6b0a061d242a9842b167e5b343a285ff0e4618a41f9808907c2266c11d814d0a3e515a337d16f0cda19bc80b4565ad9a615422385650ecd18a67858b6a8a0717fc3a28089082e562c11d8503189e25b2281d02f0c5108d62e39011217241fc7fd905f1dea0624942414396d61a6c0a186f301122f3477f8035046a313c9c280211a8a1bec17288a1170e25843a4919b0672109c09d850316da054cb17904312626242281c14316d61a6c4b08bcd01123bfc01086fb05ca466c3a488a1067204ec6a280af0de600d411a8c4f270a109c1e68ad50a4636e494a89e91b161a9c2478f3b0bde15f4570879122f247bc1b388b90656213408d89910a0640144188355160508d65b5869b02861bec5e682e51142022477f86f30d4e2e1c4b087492a7e1d14bdc8eb120ae2db46f28153067240e41b38237038617c411a852322f2298a570cae116ee19946c88d5f2d2a2b0a5bbcbd714765a545f04ae195c219945bb4de58a8e) (ReplayFast.packedGroup 6 0x12d4bec5097a086007215ec1550579182607786089dcb0d4c6344da78d4e3b9262bc38d18ae369a5b1c36316c51e0634486490f0108ee11d83349fcf1c647f34ae5a9265c7ca7d8ae4a1230bf4a4994fb2c7e3b663a38ed896af160c1bb971f075607745ab961f1fde5bc2847d83d24992b96b64832a94c72b945315087836e24b283fd83b25ee0caa83dc5bb2a8941d61c196391fd23c944838bb49323264464b4453917e1e3445c883d08a541ce29a8a5e941b0d8c1aa8b1d24f2283266ec35519b9419e29a8a0b949e0d64505506597fe0d945834ad786c62b5a831c6c1066d2c261b28b08a0bf077c362505d992e478c658505ba0b214d45d7cbaf2e91416682c836306c2282282cca3d06ca282a828c44112aa16041938d43091e038437f496384ca258a546c29f07322a324a9cc5300b6254a827c44112aa3d548be445388a611f44a84ab78a622ada826d4fb2f8d28865a885351441412e2c78ea4928b14b4b3a41538e82054a27bc77b0efa13dc4a24fed8e82583c7f6833496f319a45bc5049acfe2ed20a9c39102a60cd2149d30f26160a4a821c0cd228d3b0e02a919d0be535662a9981e9a032b7c5e3809d171d33de21d80e4976b1b6436b80e48dbb2f546ac86691ac10bce02c82f2870b0e1436e4aa99d8614dc55445618e7a1a643688561219d2a4e5da8d010cd233da2b0c5610ecd277e54989dea0535e6c9f44ec7a10e40a40b08ec6a05f40a40b28ec6a0470b3c6c9501789625b0a808d8271b9d2b065608ac4a0131b341dd93789d3b565c74e5007879a5482802cd590a66366a7ffc98d0be53fee0da877c8eff61bc90381bd0efd3fb628583170ef93f960c281bb2a193f26629805712a53e9e1de95da9efb17d4a224ed99db20d2a7bcc6c50d1515862b087788397074c0e54b3b921a2cea690c48f1a852d9e34b917e8397072c5784a7b9a4229ec0e98b669677179481b4a7b94f6348459d49dd87d22772797c05f00ae3d425d9cbb3304538f67978a1e928738f44a18e949593161c1df4ac195821aa45644f75aaee53aa469c60d11a63bfa7aac0cf01a21b7a15dc697274e0aec3444f518d2e07aa690c1cd0396348279dc65b15893cd63f68ac09e5f2ad40e78a7a9b1f4a2c6c74eff887e4e9a55bc535156d3be628f84229b2b3e9c5624d8388864fba6abc6ed1aad35a68b3895b9ad2256c6ca858d1b053bde28683309deb1a5c0264eeb887e4de2606cffd181a3bda71ed02302ce05847be4c99ad4e326401c4e119c2238f47f2498f8c0e263a4a1c9431d453b668ac832a95572a94555859915913b5687f816520593b269ea897301d23d52319cec90c6618d489a4ec9a1f218c48824eb1a27644bc2288f56809b013434542bb857609aa74dd0bb1dee05848304e9181d648b213ad0c11e9609d48764da5819e037c0f14d6783c6037c1764bbf807e00f400747c781e2076a3e1c7c71ade36942cc87c28f8f359c3e387c295271b6c2f99253073e2efa4efc73d0db62a4c4ef85f29bcb6184198488d911a1d3a6ecc38d225536e6a508ec91a7929c653885370a6a342a102c4750409364638184ca8dfb1bf41854d878922254449996430dde42a415081a3245d361629389029af7025c0498294966331bc1b18b3099a70d546694ba9975232342958c909ac7160c4ab4a139422149c5094a7194e214c453a4a5986be5c5a529ca530a6229626adc35b1921306e0e68c1a9a9f072c50c4d4d86be5cca6a0c35b1a81352eb508b2c9a8b0d7c5664d4186be282a54ad72b139e084c5fb413182621fec54a45c58b8a3cd2693d69b18e52d966368363165d286659c81d316c9218e50c96b310c6346a563c57d158d344634e8f509a1b0ac468847438e863ffa30ac5310c2929ae07d8a6a99e303a476a42b988ea0ae2625c0f91895307e07c8c1e994f03c465340bd8c1602f206dc1bb01b50bbe15982ee887b160421e44d589aa04ea670c3452f29258e4b1868a99b711c46ec43d980820f6266cc48f2871081607a8204993f0a8489349e9856227a221ac097086929762268a5c81ef03dc9dd40878346021a15cc1a30571079e12181e698af5e846784c538d32639a625c4732719307e0d19884982b1a54c2a49fbaf4227ea59ac1b11259286659a8a1903a62d82534c35f2cee2c22533ca670a4e14d45344a6794ce14bc67043fb80be0fea606c15d20c12fd629185f305ad2f861ab836118c52f5e986976a97032e04bd54387a7ce170c1c347c98f922fec1ab8c568f930d843e44bd39df2307cbb14bd186a6557a5e6ca7706b6296a5dec54717790bce14382f29797150c6c34bbf83be3cba5dec4b10b4e5cc25d9d2431a8214d45514a6394c62b8c1ab8afc97630d8c5694baf86c65c825d4c5310a4e327a4cad6c713292dfe652852f14bd2dde3a494908bc707342f14b73adaa0d8cb884b6d9eea5ccc59a4b6b8a8651825a3c18b11692cfe6b18d8496070d541ad8cd895ef197454f45218a36106c2904ae1ae46352a561cd5f0a6a2b0a56cd73f19292b2e56c8acb06c22b3256cc36306ca2df256acf7918292b466068c532b5a2fda563c1dd1a992aa629a8b4694c70d941ac8bf491471d0c4514a3ba09a0a4251bc0ff052528d635293ca945f04ec0074991a51232c2281caf70a060d94587496186c62b420bdc14902f6506a206cba106c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5fd25bdc2cb08a926a62c089a9014d2da63528581088207dc387870d0ae6506c4aa81bd063a1b1222ac45516250636652852b03192d8640e92be88d702ac1f6846a96af61346d39538814f110419388d90e32029a5aad06506c65d748324b53961e32c464b8cbb0a622d4686f8c79031251ca59ac95528761a9cc234b219a460d7c5b44b0d8b222d4a57dcda10c2a357a574c1dd20bd237646e962f1a9a049cb1788dd1a4d2b8e7928741176a1de4ab685b52025275e2a08f7d2a91272e1e884ca91df1d0479286c1274223ba46ec1271656049cb8e96570d3257d413289cb05862cb41e8954f16e662fcc6888dd2d061a9cb42872913ad2b3e5908a0a95932d841b18cb6944b246cbbe4a1d95f6597a4fac217013a3d1a4f9c01f01c905ee010817a82a70c040a949c78e4a45224cec725159124ce3068efe923f28748ff49158a5a2672477c69f11dd244e1809038920f12a45aa47e38192241a06ec05701b91e9e2be85f28d9f03e475345fb8766336a0bdc0d302f517e67a0971e814f029c3f187a68b271cc44f9430b85fe3b4a0e3c0951bad04a68238334824f050c0938129038e0c2c2c9837b0271164eaa2858b173e2b347528a24861758bc0e381272a8a58e47f4838302523c9441d85fb0bf204e436741c7824e58e4094859306f6071c10a835524d60d8c3688b22838f049c0e3963902520c2c1bd86a712262c7c48a87530a6e282a48ac8bf1cea2bba489d5450b1632ec58783859d4a297a185c593024e5514b1c8fe9070604a4792883b0bf21b3c10a835524d60d8c5918915070a0c2a367c6cf0e5a3e02367cf8115de36146f896628b27049c094962f0b260dec57d45fb8b2655147f4963907063c9457d85f99cf6524c483801c8b2755142c589851616296c7529075196d0e6e29880628617241c07241c78252049c78783832a8a3fa43679087286d06c61ac8acc82730d8c1aa8ace8253298cb178127217204e4aa2858b2c721d04a49971f19c21c940948e2d042e1b2cafe82151d4a288a094c129036228945cb88e3173106c6853905b2d7904e60938a632c721b4409c412998022fe430a8bfa824f050c094839b059604a40d881c70736049c4e58ae306c62d4430a8b68838f071c094839b05970d8c1aa8b28838f049c6f881b102520e6cb1781c706c6271c5a889f523ed071e09395f505c604a45bd839a836304a41cd962f2d6d04a693a88c110fa22dc8ba88bf0f1a22e44418729073658bc0d8830b15d22bec1b18355163e3e1c489890f159e2c5c8838593123e085416582d30bf217ec30e894f00962c8409492350a6e071c49949cb84ca314c4a98fc90042009470c864d0e365bdca2c464d864e4924223430b83620e6c093962f0d3e0b8c78a8f0f13962bec1858b570c99272e12e83772e3e50dc8dd8b348617272c93a88b722ea0d8c1aa8b1f16122c720d8c39b024e58bc0d88ae91be20c2a37ec8830df90c2e57d830b0c9b0d541b18b16861749d445c888306c60d547c39665159e247c1e8830a83630e6c0938f151e1e06c45868cb91be21ca43268cdd0a6a04bc1aa8751042a2eb265ccb0d024e0e6c78a8f0f036237c45abd66511c62c861b1966a961b049c1cd8f151e1e06c4b178afb86aa0d8c59041b185c61a7c12e83772e3e50dc77681b103be24b401093f32d1e060c8aa85a90e1e15ca1cdc39b16260d646338ae986f6049a22ac35918cd0e6e57481272c5e1d241cd865d0cd65244a1686bf17450e6e0938ae916ae49d445f878d117220f434c839b15f60dec22a4afba4ea22fc3c687291602321c1ac8c552bea09941618afa88ab3e1c58f849112a2441cbc586a705860a5c04d8455085e4fec527cc6106b22c321cdc39b16ae272c17195f50d3249d445b9175163e293c5838b09ae4a6132527c2e32bea0d6462d858f1d4a293a1cdcb571f5a3b8493a88bf0f1a1ca4afa826505862c24afa82c304ca49d445f878d0e52419c6c9839b220e1aa465c50679976185464b4fad85c657d4770caef2cc6185458f4b579be20dec57787292cc6419c4814b09990e2bee1cd8d930d523212577cb0115db0d6462a4ae9824e58bc585837b06b2317a093c1271236049cbbe4ae386c62d0248dc36106c62bea093d0b915d2246c565821502860d8493a88b911061ca48c38a63129e18742fa836305fa5ddc09383cd15da386427c8aee92372ba485c891b15c6050c93a88b911061ca45658b0906ca084cb1b8a63230e2c3417e971f0bea1d1481b898f02de2c1ca148b0495c758bc85c8ae91236050c93a88b911061ca41b28acd2bfa54c48c383cd0e061504a908b050e3a12ac58385992d76298a48dc91b028649d4460887d1802298cb8f8a3d215e2b8c2a1817f1dc1246e0a1927514c60bf448d87451f5a41944c784f917f9246e2a68b5706ee42441d1891a95d342e4b17814324ea22e44418acb21520d841b18ae8a153050c93a88b92152429e44190a6a153050c3948bf921522fea85cd62f16b531166228667304131165c4866d1889412e10a8c0695c72b8c8258bfea15f2b8c4a28bfc8dfb0f4437e430b8e060c2a856c4170a8e3592855c3d10c3942a682d8902a14f54c41b28baf07a22c02574d5fd15d218724c9c99308052dc65b890a586c6331a851c3651481427e7168e390486373284eca4106ca57f284cc74702aa) (q (ReplayFast.packedGroup 6 0x24ac6a9460584422b7c5f58b8f174e27d45e3421784422fc430285c712b632e488590e7189a085c5c8863b11a119f6a49826905fa11a469b971f06ee1d1c19a96c929260bf422b94550cfa1d9a2b3c37705fa3b645fd446988ae524c13382fd31060decb8f83772b7630246148c470ec21c9439193fb1dd608843698f5b024e11a42b383aa88d33cac2344c4786f630a422b943d04420efc0934c299852181c3a282fd06f65c7c1bb8eeb188e45c438f4c47ab760dec6048df7182a524462382210e4a3d8e09d8725179e37ba623d781188d37de1bb971f06f63bac61486070e8a524c13482fd310656ec0c1823122e2008401a871f206a2f3c7014c098e8a524c13382fd31060decb8f83770cfe37dc7758f5901c92fbe6238bef2f0230226fbd493318a19fc614845706f6034406694930d0a5c7c1bb87670e1e5b246fb9807215a17326fbc72304421c9406682311bee38bc7158e231bde1dac72d4df78e461c94afe8dfb214637da6fdcb912149340639182210e4a2f3c6804c29b18a181c3a2949305fa0decb8f83772b7640dc0bf8c2908821a14b278571293e1c7c11088dd179e04ec680cdef1bee2e446234c2998521c3c22b837b2b761d9c1df86951ec530a6b8f817d0e8a0bf4303903708ae524c133988306f60ddcadd8573293e1c7c3b0822127f661fc7ad813b0ace0eac795846911ba2f3c6f78dfb1bfa003c623844d1851159e09d8761020e24b4081846911ba2f3c6f78df31b7a003c1268d0088af159c3b1837b08ae07dcadd8f638442237457c45678ec60dec22b85f92e3e15a40bf85670eca0ddc17e8601293e515c6a18f552f3654524a5cac1129628e222bc3772e3e0dec77587630eca524c13382fd310656ec2fc818322e2008401a8f89124e1c4c3a38f6305da5e6c0828d430832111c4ce858508ae154c2124f6386ee5c7c1bd8eeb03061d8c17e988322e2008401a8f89292609a469b941d075646744d28aca9dd72724b484d178ac6171a623cbeb17de311a57ccaf929f9258eae791a720791e3e391878e92a71804b408723014e0994a1983271dd627ec181935d28b25bf48b88f8886371a8c30082651a2e258c18d89529e8f0bf48268faa9e8319b4811423b8e3a1c5411d4bad8b062eb2799c265272d3b4e04c869b2dae3b4c2238f1581a23c3e07086c49e1b087410d80389dff1cec19c4eed977e4aba769ced31dd904a6389871b02526232776c69b0c02189c3008eed0d365b5cae380611142260c5314eed8d365b5cae380611306595a4cfc99f02b13b860a18bce9da715a4a944ebd8e3e46cc09089aa84830a7412095c8983b044c1de8ee2952b09143098beb2eca2f1a4e7ca95139e31cc1088c1c9a9f3ec40ad9024943328640e68d4e9b1f415ca9f4d4f9a9e347a616cc2d2e96324a63cce7b18f12cfe6c78b3f1af13ae682a842682cb058c0b28eb89d6b1604759c69720a2413a753d4590e360c9a2f0c5250b22127c2f04e9f8a9a141a74bc27d04413a0e228918f118939fe45c88b710ca45d45ab4e7581da47326ebc4710896493a1a1c343294928063e0882909de11fc50095d49b73010c95796e701e242326c7cb3f1b1d36ce06f8db290633a7c75e88311d6a05a474b48319d7a39fc74143c3878620c26d9c0cd05e136ae07192dc9b4f34c406f8d9a9b43559c2234d9b820e0bc26c9c2b323bd361e7d18eb302ba40626c2c06500d63ba26bbc801026e266c7b84b278e2a2c9a6b4d0f908fe44026afc14322f5354e0988e5b0d5227f2452d021216a42f437390948c0b22946d943f98c0a0fe4a904d4d8e263f9a315c3f307c218ac4b6492f925e41c44978f331f1934dea7d986106912c364cd83728c071c8c38c8603057924262c78b0c857b1d1c4cd82bd007118ae0aa8c5314ae08fa302c6a30c0a086c31543f98e320fe44844a37946e28ea690d47323ce478a629c7471a4122966d78d9b2df634cc6bb8dab092216444524a4b8602314a35dd1511e1917265258a8902762f3c05986bb143d0e4639187410d8224d4831877928ae0e441c69361090e15ac2e44d298c020132605c72f1815133e4cd84ce9a4f1894313806106e50fde11f88e7078d0f961f283f713352f065e0835f15bd32463a28c908d8b1a4c36286f296f32de456f4ae595ca1d147e24cb78e8a3cb48c489d8928b52248f38944842f085c8258b8c842f084c10b8ba4947b1c741808fef026e1372511ccb71446085451e4d218602625267bcfe90b925512632d83f2f61304e09b8e18964f1c6438e8f6296232c446328363164d0d5e6098c0906ae3192609c36118251c2624f87330e113376694835b1995082e10584da99b70bf41c689889973171c6b44afb8d3a3de43628afa996f085cbf14c91ae76044cc314c7985fa36e254ac61115290a26352828911b9314e25a90b6896712cc01c40ab81560fb40a34c45ac6a52ca600c71d06e52fee1bb963e97f352441b08c4497b3348434443dd94e20d6c52943cb887e0f7430683ca956f2adc6a94bad8e4a0efa5cfc9a91dc5294e52985350a6e324257dc68904ce33da4d4c0372d2520f6460887d117e1e3445c883d2856361a235cafb1a6d10f6110812687ff4614aa5431dae3a1a9c35483ff16e505ee2c58bd88023181c34b8581135211ac220843d00220c6c131803902f60c747ad4b978d82) (ReplayFast.packedGroup 6 0x1ec69690c11f860a0c2d249d5a1fa039c24a844d1e96040428a90ee930f43f48808475001a3d2c07e810101fe43bc28a8ecf00ca422c87e847501ce20fc4a0922502da34b483c958121fd25060328843107e1e5c0438003255d003687e910108ea039c045800d205a019c0d6887f0f6a20fc43a84950892114422690f721f6147c2aa859f09d2103e20d90fe801b43f4880847501ce034406780c9001a422c08190691d9e43bc01e840f00fe1e744248515a0ee440a207cecf1e8a43ba101c16b1f850216767803d00ca43bc04590fd08ea039c067844d0c121254abd826d04e220fc76f90ed244a08e4a669079068a43d2006c08b21fa440423a81c5010a1394101881d010e003420790fb089a10ca207c0651d9e454420f85f122061d740a189ec840743f40738793107e125422890f7083643fc20e8ecf007a080a042d1010346022c87e847501ce021443f9483107e155424a8449089a261a042c1c5019238d40328ecf020a107c20e80850be225044ea95af2fe6103c28a850d23660af24f9cfc313cb25ac87d49878a3e43ea4c1c193246262ba4b5c18b20f20454aee494b9d7624ae13888f98d0a43b246cd0790216593a468c071205922ee34290fa916734b40b38501127a3f0a44ec8f921f5206e051827129b643b240cc0711f85204e280902c8f2357347e140f3907e1f6407985db03b60b44b2a46d39c061d9a361c14323e11ae601c83ed08c91a1e0db8d308cff059c95c467d95a62e640958a2a8cf328645594641a0921b7a2b9d87714750d362b98cdc838f262413298b711b259244998717069a52742448c0f0b96071a302c69904ca62dc46c96492c8212247aa85cb1475172630d88511b2115ce05a8cfd06aa332a2b4c0f126bd158e2f687650df615cc2f6857d2e9e2f742b185690846147c361813b11ba0b0cb0e82e3085a01d49f8919b00460094c5888b3179e0ce470895f11fbe3f5454a8fc28ae717b42f885690d861d9437d82b5085a587417481dd13e6466a2b4c56901a21234c0f45698bda1d9437d974f0be23bcc5ee813b0ac6237415a961d303e0ee420e88b3179e15a4afc80e512be589445080892b5225aa2b4c1dd03660ce435e8faf1fbe3a2c1288a388ac717b42be8bdd2e9e17c42b1961d0ad20184898930b08560ee46e882b5091a22b40658983299e4de22b4c563261610b22b1c5ed0eca5d3c2f894772a16088451b8f2915d24914b2b455d9342317a22bc59125a63db21dfc56f13c90dde1d9844f14625fb405042af8e56300cb844269811e4e72133c6e3092d07de6a98bcf1cb604c40a1978c82fb123c2f740b5ae3e524c133826905fa620c1bd8377072a02d4370869314da0dc411081f7085e1a141df85730dee0b9c48b88ad02fa06e422b8143024e5de46b582af0d9657f46fd9275117615745aa42af827608842b182af2106353c82c4563889238bc844902b1f7e1d9c200845b1e91115e05a83bf29265c7c1bb869303ee1a1437b82fd3106245c0be8a6d0ae61a1c1bd837104421b8413495bb072a085c22b82af21d2158c9e4954912b5158e09d8bcf1f7d115e71190d50ece15a4b6483a32106158c9cc84568ac7436cc32851f088e519c4008d4f15550abe19d8563055d15cec4190f3122e1bda2b1c2ad09064b3c3b5986c855f0ab419d8e2b0ece15a4b64902703560dbc40c881b055e11dc87042af855a0bf435b82af0c5e454469b95ca877f524c0fb86850d0e0dec05a8371044229b434986e104d25c7c1bb82fd2b760e5406880e108de274424284870876110c8b88231024e2b94b648183042e0e8ca3380211a02466c2e4895b21d20efc86d4457a106436c86c85d918810efe19d82ad055e227440a836f1d96068484242af855a1ae435b876b0c5e437469b863b218507dea49826905fa02d47838d3706f60dc411086932e3e0ddcadd833b077e1c343898683055e1d9c19a8f472d9213942aa893f03ee158c09d8127042e2f3c7d88fbf1f764b3c4c388c6877f524c17e80b506f60dc4110869304ce620cb8f83772b761a2436183bf02fa245c1d5892d2b9e115a1dfc0b51e0e0dec1b882212b760efc2b9930f2336015423284568ae702d41bb86c32926099cb8f88ad05fa09a469b96c9066a1c2c1b8869306f656ec2b985c984424f249cc813b024e17245e782171ed63e4c0b08e848ae70ddca49826905fa34dcb8f96c9066a1d1c05a86c306e20decadd85732ef21e422b9c22108af049c57c43bf85ce4cd21b8c37b182a02d4a49868506f653bca94971f0ad20dc40688d11088d0dc605a95292e3e15a41bd94ef05fa620c1bb837101c2354422343718c022bec76940b588ae51a405a814308ae0dec110812706e238b41df4371816a0dec110812708ae0efc05a81270286524c13482fd08d234dc133988306f65c7c1bb870b1cba38e4775833505520dc440992612b92090484f90291c950dc60a183771cba1c34387971f06760e541b88b352d9102d6234837b2b7602d43918bf10acf0884716821797de36a205ac4570ece0ddc234949304d20bf469b85670cfa3d1c3a087152e3e456422b826731060decadd86950cf219fc34b8eeb016a085c2b986412f3a173a05ac22117e23bac05a85730b5203940ef83ab1e564fa4302894b17de3b1a05ac22117e2060c1188021016a18145f790eb1f7a))) (q (ReplayFast.packedGroup 6 0x3240688013019e027487c85a5032e422c4a390ef1d9e3d2c3ba8449002616947a590fd089a43ec22890f707760efc83c864901920344067809d21f2065c845894721de11cc035858b1086075424884ff29d605144fc959117b613cc5f944ff9c6a13fc280871f205a1a040d294b12209075687e809d21f211cc28a41979e963b3c01e90fd08e6039c0e286b50cea096c3d187d10fba20e4421819721ee075424a89af089211343c8d0790ee751b487d41d5a1fa039c2e990430aaa191422690fb0ade41e40c5819d03aa0d4c0bb464581ce0334ae680a1137627ca0cbc1972759169600980fd020203fc76790ef04b616947b391028b4b43f4009809d21f203f476780ff211619d408090ef08e6039c06887930f361e7441a88031092169424c85d3220627e48d890f506a21da43bb91050c66191233ac4e50a02329c81645a5820243bc50c90fc84b7422c4598ece813b004c87e841b09fa43dc881809d1e9603f40808ecf13f243bc9fe86e90f36096c44b90fb22a218bc06dc1430ce9027671a80d10026440c20d90f709fa43f40738451013a43bc08381051d9e036c13391050b4a4544bed90fb0ee63a4c37085ca84cf11dc13345a5a1ee43f4228809b0026039c71a93cf0b4a43ec23884950ba61b4481d40dba116210c42087970f42036c3c845a58ad619247a89042813b004c20d90f721fa114404d8e3501a2440c27e82c30dd2107c767810913f216542f491a304b611dc87d910522a215ac9e74013a1fa034406680cf220211d400985d92116040c49681071d9e3d2c877809d0b2b43f407391030b4a1ba4a56409d802601ec87c80cd019e034487e91010bb2422c4968f4b0baa43fc228841b21ed01ee06680cf01a243f488085d9211624b47a581031d9e00f408390ef00f643ec2ca84910ff24414150809d1e8a403204ec09d13f21be456e459580f643ec06680cf01a243f42ec908b125a3d2c04581031d9e019408390ef08ea206413890ed0d0a441415086e7193e4aac2ca9359108d206606680cf01a243f42ec908b125a3d2c0818ecf020e43bc1a2c89f0eea1e8a03dd0fd0bb2422c08390ef019a033c068892d1e96040c7678475076a113403d893b0f461e7c416881d12021634218407ba1fa11340738433107220743cb883f1e260b3c24b4013a1fa440423a807b21f2004c7a583452116040c0838ecf21de00f411790fb089a021430482c52af508be0818ecf020e43bc11790fd08ea039c3fc849510821e84495889e8ff3041c87781031d9e022c03590fd08ea039c06880cd019238d422484510d0a1a0487b90ed077655c414d88190fee49443fc87970f5a55a44fa81a9205a018483c811b133d2066138829b00d60964a4d81ed218226ac3ba8e75035206b483c811b20591dd63cb85a4868b022c03590fd08ea039c0d183450d9e1ebc35a8ecf020a28648774345845e43f423a82771d9e0414877829f053643d487687751086210441688370d0a43ec1da844d120228c421884ef20f215548168345030d1dd687e80e7092a113445d4277845e43f423a80e7007a1ad43d18843092a113487d868521da09dc0cb809e8d6b00f403a81c521fa033441687971e2e119c696816721fe3f0c089807109ca3cc415cccbf21ed08be87e847501ce0ae487d83b5089a08ba15cd1050eea43bc0828ecf020e422c03590fd019a28ac51d924b108620fc3cb8a3710d23c5c35a82b91a5a059c272881894771dd487781072116068c0828ecf21fa11d407380d10d5a1ac474190f7146e210c43684950b4211242aa9570946f033441687970902464478b84e5205a059c40c4a2ba116441404590fd0d9e206e37191028eeb022c03590fd08ea039c0688e3505860a843738a6b0d9e210c420883f21161e5c3d0887f0472489408189f5035a43d483c8ecf010a40b401e90fb0236206c224845122b243dc19490c5236626aa009c07b21f201ac88090fd020203fc877908b002643ec0488775220a0a8437386ce8eeb43ec07e8ecf21fa4404515877521ed28ae6eb8841106e3d0a3bad0fb012203fc845810121de01ac87e877521da0a6c3678a198dd2440a3bac05b21f603fc845810121de03f476790fd0eea27d41418c152c2127d67678edf258a43023bac3b5012201ac87e847501ce033471a87930f3a20a407b884925aa100c87a84990c5e139427786e11eaa40b43ba868300dd23e634291048027040487790fd08ea145407f908b01fa3b3c03590fd08ea039c421883f105a23e40438941244a004c69690790806261e272915880f744044c3807b21f627d47a588f9820223e24fad101130e01ec87d89f51d9e041447cc8f921dd27d603d90fb0182039c47c90ef020e422c4fa8fc302ce064c9b98f1691f30a8414d88f9220927d603d90fb018243f423a80e71c6a422c06d87930f321e7443487df1092125424c844908a2147c87b85550b3e168427286b122a2106c88293cf21fe15c447d818b20f1036e845803d00ea033406d8f1680f743f423a80cd13aa210c4208797106e1e8403d90ef0202041c0828f4b21163b3c22695cd007a3c5c7e180db88ce34b487f850500e101ee87e829f053643d4876807b1e96036c87b85a513db107476740dbac0e15542ab80db20f116967a28f1280f743b416190fd1c6a03f407f8ecf2116440c4fc8f671d8a) (q (ReplayFast.packedGroup 6 0x3d2c76f845109fd02fe27e85111da9002627290fd00120314061847308e243e487d841b0a2243fc816841d1d9e3b5488180050e361c5c38e90fd01ce034406680cf019238d476780bf211624b44a38f4b21de27e401e86e91ede4034088826d04e241e406dcb4d21d902fe76780130f261f044558edd11b1004e7678f17257a3d2c08089f88013139400290fd0012004c87f84fd0a0243e481680db08423b3c03e91b7017d036e21080051d9e05747e18117197d004e00480050a46004c76780db06423b52009c523000a1c5c38e8013083a147206dc009000a3b3c06d8191864240b206dd0fd01b6422c2ed80e7033e46bc079c0db211613945a740db89ca001406880cd019e24b47a58f170f261f04009902d017f3b74910907880270c84002400989ca001438d87170e3a43f406880cf019238d487a80031e9600248458103128e3b3c877829f002643fc04e81a7035641e4816851121f202ec78b87931052351c48083af21f60efc75e844903a902ee0b58fc305fa4f7a04ececf007a43bc04580e71e8a25ca009d0f50192034406780092116251c877829f00063d2c0818ecf007a019404584e5000a039c27e850121f240b40d580bf0f6a25cc0ae88331dbe3f0c48081fd022e26ac87d4009a1ea07140048ecf020a01541d280130107108487f401380123b3c08290ef07320a7c0d080031e96022c272800521fa03242ed801302c640b428890f9133601ac1d789928027022c4758e90801306840018f4b0116139400290fd01ce019401e801321fe176c0b684670f261e643e0887f0fbe3e3c4d794e120f240b41a393ec800743f407380fd020203fc76790ef21160e640d0801321fe020c004800301e5004e27e867521f100262ed816d25ca119a002d0fd002602ec0028e3508ee11cc238910521f243ec284850f2ab900160c88f4b013a43fc0048ecf01fe422c0b690fd0bb60404877800514322f92002c0bb09ca09ec87b81911e9603fc84580091d9e004c87e80c91c6a001401f80411f86430406d90f9194e40b4289850b1839036e05d84e503223d2c07f908b02020024767809d21fe004c0738511205a27e40cf8f6e817709ec87b809d21fe002476781911e9603fc845816d21fa176c08090ef00ca004c07380cd019238d406d90f908e602ec88282a10dce29ac4658be5107e40b4001803f008203dc43f8fc3218243d40ce8113065241e41de8ee30ada08c205dd0fd01b643e423981911e96027487f80091d9e03fc845816d020243bc00980bb08ce4af400180f306a243d2079c16d00ca068407b80f2817743f40c88f4b013a43fc0048ecf01fe422c0b685db020243bc00980e70f321f7c1a880bb21e90d4606887771da21e9c1a840db84f643dc04e90ff00123b3c0c88f4b01fe422c0b690fd020243bc00983b9276618bc88189f90dd23d9c3cd889701b509ee04e8009079a10b20c8c0091d9e027487f801321fa033413d90f703223b540b595ed1f8643e42888070832309ec87b81910192034400980cf0936422c4a390ef00123b3c87e8f171d761e4c3ce8271103a212487692df220a1a147a190fa84f7064406480d10026033c24d908b128e43bc0048ecf21fa09ec78b8ebb0f3a09c442490ed25be441434285950bcb11c487d427b832203240688013019e126c845894700123b3c04e90ff21fa033471a8ed502d63f0c03881130a26142c1de8ee303a9064606480d10026033c24d908b128e43bc0048ecf21fa1124226845121f643dc1dd936b077e41e42f2827b032222d22f2c0091d9e027487f80c91c6a3b540b58fc300be1a0408985e48d030334064805f0226267a322ce350ecd126e0048ecf007a027487f801321fa176c233816d0f2a1e643ce87a10fbe21244d79079093643dc3228449089a1dca322d0fd01ce0334ae680a1092a3f0c23889e489370024767809d21fe00f4233879d10921e543d090fd0bb6004c066845126de375cae689f283b325ac7e14009813a43fc00990fd01ce033407e81031e96422c2ed800921ee11440ec819303163f0c83c896b046243ec2aa847116c2581a0ecc0fd1e9643f400490f708a2027487f81032116176c08290ef01ce4dbc3d488491432126a004c009028b107487c400981fa3d2c045810321160414877809d21fe004c87e80e7019238d40a290f700aa0024224844d21f60eec324936b077e155483c818b033a07640ba810b0222195c816851325ed0766239806b0bb61f5c3e987cd1092031c3ec8de1059a0762004d0fd08e6040c84580fd1e96027487f8013019a312c4218841105a20dc3d095cd1f861694004840309ca13ac46845a581fa3d2c081908b2b9a3f0c07380cd014219140c585550a2b08c483c41458206422c07e8f4b21fa11440248c4b108620b4411892300da196481684bd23323f0a04ec01321fa039c04e90f900d611cc2d28f4b028a041408190ef2116145487b845100921a0487a91030dd234544218841105a20dc3d08f31118a191427286330aaa3b42340c10321160414877808b21fa039c14f81a114324b4228ac421028b16947a590fd013a43e4239801301a2033c0648ecf032e422c4a390ef028a165227fc0c901a2033c4a390ef0bd243f4073889f04da09c416790ed1a2a0794a668843318e20b4a7584f389ca3cc20ead0ef218227d49478460828b) (ReplayFast.packedGroup 6 0x3f0c08b97d4801b0014066812105fa0602003d0fd0006440423a800501ce001c7a5808b0026422c08181071d9e43bc032803d001a175403d90ff21f2020c042902d018e536483c8009018a027c87a8f7b0f3d031e01e806501161f443e987970f4a031c78982c5013d03169108004810b0474282964c8107000c8808005035a06bc100400d8026422c0838103000e3d2c001910101060304006808521f2027611790fa8107039c87e8003220211d40038f4b0026422c0818ecf020e43bc04180bb21ee00142cf80c5205a0c8487a829f0139020e01e886d10d621bc3cb87a1108a3c4c04f82cf0931004e0038f4b21fa000c8808475000a039c0e285d90346004c87a8321205a02ec87b80c50b3e21d43f081d71a5a058c04140c58006440427784e9081e43e205dc4512fe24dba009c0032202068c87e85d9038a001c7a5800501ce033400981d7183e0e6487781051d9e34b447d811d02b243fc282827721f1004e0019101034643f42ec808b08ea039c3ec87e110d221242d084950ed6113488290fb0d0a3e3c006887f00d643e2003d0fd0006440423a800501ce03f408080ff1d9e43bc84580650bb2068c003832121ea0e6414f8c1f0fb221a4912859f130e41e2003d0fd0006440407f908b0bb203f4073902d1a5a30fc3ee87970025000e00290fd01ce000c05d908b04f6001c87b80f31d9e036c6dc80430f261e543cc87cd0f421f7c062907901ee4dbc46b81d71e96174c080904321de15541cc817521ea04440c840f781ee3d2c05d908b018a41e40c48fc300ae470400240c5800e43dc05d80f301b63b3c6dc8793103a001487e80cd0242060cb2780c481ef001c87b80bb01e6036c7678db90f262074845800521fa03340c581d920f243ec09081830aaa581a079c0bb2116001406680fd1e9603cc0c5819320f23f0c4dc8051060903ce00390f721fa03f47a58451020a43bc00280030176422c13d936f0f3e1ea43e6884925564414079832124423b448168d3920f103ce00280030e2e41fa03cc41f21f1001e03c8ecf010601e476780fd1e96041487780050176422c13d90fd01ce03342ed80f30316076483c90fb001226e4238860906760d1c0008007250e43b2079c0f700f23b3c07e8f4b000a02ec845827b21fa42843f0884901e607541dc83bb21f243ec2268c4a81e743f407b80bb2116001413d90a10fb61e842ed80791d9e03f47a5810521de039c9f280a101e60c0e22683bb21f509ee0d0819f0403064487a41d581fa3d2c00287170e3a032471a8047008a43047e181171e0503de05d908b0006001438d8717019a38d40b1806f205901e605d908b000a1c5c87e80cd00ea036c0ea902d033e03dc87f85db0eb6004c3cc879d0fbe212499e820121f607647a5810100f211644fc81fd11ba28e20ecc19303b1080687e847113a901e600280d100f255cc08b81210aaa3f0c0cbc95920f103de05d908b03aa40b40cf807501b6019400290fd01ce106c87c8473032e0404877827b0f2e4734876820701ee024404690fb20f2048403c40f7800a01d405d908b083643e40cb810121de01940ea902d033e43f423980e701b609ec3cb91cd21da000c38e80f721ea08048828cd90242536a13dc075002503de03a80bb2116106c87c8197020243bc87e847301b6019407b8793002507560018005023a4bda06dc0bb0006001438d8717019a38d40378d2c8177000c002871b0e2e03440668e3502063b3c05d90f701b601bc8168ed502ba53ac2f48fc309ae56442a940db817643dc06480d1019e251c87780cd125a3d2c0818ecf000a1c5c38e90fd1c6a3c5c3c987f301b6112422690fb07760efc83c80f3116a063c7e1811700be00e477182072182526c87640f3800a033c064826d04f209c486090ed03fa0184181826a81b73c5c3ca87a1007a001438b871d01ce033c0648e351d761184050826d04e2002486090ed20f207f4030935104d6063c18183e72dc23f0a05dc0c901a2033c4a390ef019a24b47a581031d9e001438b871d21fa039c71a8451017641e406d93ad1d76063c13682791f86430408b805d1dc64d441d786112b89036e06680cf01a224b47a581031d9e03244a390ef0006001438d87171c6a01bc816815d1f86036c13c93432181036e87e8451068902ee06680cf01a224b47a590fd08a203244a390ef02063b3c00180050012227c75d879f017620742f490430f5603162aa827a817702ec87f4009800a1c6c38b871d019e38d4136827101b5000e00290fd09ca002487b8003018a3b3cb7387930f3a20a43e0881d10923cc487c84fd0a2243fc81680f31dba43d483c970102423f0c0ea908b136e15542b7827bac0e43ea0eac5db1bae593c87d40c58006002487b84e521fa039c08280fd020603148778f4b211643e4045845109fa144487f902d0bb6019c0cf8983193e3f0c882805103aa1e8c3e2885d1dba14e483c84bd2cdd0756002871721fa38d49b793dd031609c483c90ed19c25832001c0030206422c06290f909fa144487f81632059031600490f701fa3d2c02490fd08a21394798882b106e1e842d24003801243dc00290fd1d9e02fc87c8473018a140487f83212bda43d40018f4a818b139400490f721fa3b3c05f90f91e6220ac3d08043076227c400287170e3a034406680cf01921474696892d128e)))) (q (q (ReplayFast.packedGroup 6 0x2768778a19013902ee0898cbe813b027488140a384da182204ec001003243dc1ba90ef003243dc7a5808b0006422c0008ecf305600f4868809d0f3a4cac20d88491ad241dc2e981e3033606d4764829f21e902767678003211643fc76a842b02d608147e19101017e5562047c235232a3652043c2351b29020e0778e990141012601e957b0ba6078a00ccf4b08a20f34001908b0032012404380cb0105021e001908b000a3b3c032845101de022c71a80cb21ea021c13693dd0f521e84424924f0ba64bac0cd81b30f5a40b476a8f8f02ba0a047e184d50ecd021e001908b019643d40028ecf00ca1144077808b00025cd40438841107e212441b87a126de023c04e82ed053221fc11c81ab034e44047a1902d113a41e204ec1dd000a03bc0458e35122e027488282ad10fe08e40d581a7220240b483c85a92d9102764d686f10bd6158a047c003211638d406590f51d9e019404592eb3196066c0d989c920f21ed476a818f055a3f0c88284d50de1021e92784970ba61b846b34083a1ea025404b80992f4241e48768465067e2662024c0191d9e43bc7a5804908a21e8c41c8843113e4aac138910521da1a1450d90fa809343bc3ba8ece80333d2c228804900ea007c010805300a243047e191030c26020c87795af08c208643d18019094d020e22880490006422c0028083010e43e4411841f07b6130c87f408788a203bc001908b0f46210c9b78495031e174c3d8907881071144024800321160ff41d8867107ae18cc40f89ad1052440479884ef09ca01eeb26902c800b11dc23a9105135a4402001c00100063b3c002902d02b64b5c7e140758002466a009c451104d0016881800500063b3c03a801321f901d60018ecf000243fc0b4889b1f85004e07c915909ca06e4ac08421198a43e487b91011ad23cc42ec882d108641dc925849521de1b8c22591051cae43ea002c0031d9e00040028fc302d2004c87f405f8002004e9d2842121ee41e47e181892546440420f90fd1ad203e42ec80bb000f4c3c7a5400580063b3c000889a8007071403a816702da34b47e190ff0226096c8808003000a14140ac91591922038483c935722a243dc87d85571db643f2002c075038a05b487f81671f8634b408980f121f2001483c813b097a135c87b83b1026e015c7a5818b104e114487e400580ea07140b690ff04b635a400191010346059c7e18d2d022603c40328001012a06e48ac833309ca001c7a5808b000a0734b64818129b615541c490ed2906167c153886f220a211424490fd21f6113424a4007812a0504118838908722602002d0f922b213940898cbf21ee4e2c41587a126de43f2001c075038a05b487f825b2202068c0b38fc31a5a044c07880651c6a1c7438b871b000a3d2c045803d06420bf417f90f5197e43dc00990f91ad2001c00193ed20f1000e01e9101034603c40c58377000643ea003c0df053201bc3d784e5105a4e2a001c16f21ea00f488080650006017c8768f8f000d017e045826b0d0a09b4882809f055a1f92009c1131c6a14140ac915901a641e40c5837721f60f048a88ee30ca2430434280d921d9000e15c907921ea00f4045910100ca0ddc9c5800321f5001603a81c502ce00147e1400980ae46fa003c33f011a165c19f808d02ee05cc3e989d2800b015c8df8d2c800720b49dc87af21da0ab447c40018192001438b8009211600047a580fd1d9e000c0b38fc300ae35da001c0011e9603f47678065020243bc00191010012422c0d190fd0bb2001c23a800501ce033402f90ed002609b41418edf257a2a343c987990f3a43d43ef88490686076c9259079059a489202fc0650346176423a808f05363da48e686cf0fbe1e5c0ed82d12579004e0008f4b01fa3b3c032810121de000c88080092116068c87e85d908ea001438d87170e3a039c0678e35040e09ac5a6834120f243d404683992631000600191010012422c87e85d908ea039c0458013092a210441f88450f421f7c02f8c1f01420004023803d010e4304767930b21de0b1c052405f80be3f0c004908b000e03340c58514802743f4228801321ed017e87e80032202002484585d908ea039c0228193017643dc00997f10141004e00390fd01a21124226957121f500260019101000a034406680cf125a041c7a590ef00263f0c02f87d100f609b4138800921da41e40d4820704d6063c087935280f7017c3d180cd019e03444968f4b02063b3c01e800721fa039c9ee893b014643dc87d84492ae1017e0098fc3019a033c068892d1e96040c76780032202001441687971e2e05740b5902d21fe0474b26808509ca43e403d89010139004e0818107000e000c88089b720f206a44fc8005002607f406680cf01a224b47a5808b02063b3c01e810721de43f4001910108ea3c4c7648795053e0a8414d87a121ea4414876834104d61a14136893b21f5004e06680cf01a224b47a5808b02063b3c01e810721de43f4001910108ea3b7c8608f131d9209e43ca82a105361e8488290ed127622ea006d28f27b9001e00180050e3a43f42aa8007001a41e42ba87650b02004c7a5818b031e422c7e18103020e43bc041805d00be3b7c860829721ee09e42288b82810700142aa8007001a41e40098f4b031e3f0c08b800303ea04fa009c003000a155400681f520f2001c07f908b0312) (q (ReplayFast.packedGroup 6 0x3b3c063811520f2047487c803d21ee000c71a814b2dce11dc3c991050f824f442728edc818f05ac83c80c701ba3b3c028813681bb422c01e90f7018a43fc00c85d30006010c3cc87df135e4cb47a540c7807a43dc0628019000238d40639101036e179c87e809d25023b3c0b9814b1e9611dc9078981220a0a3400e97d504160372063c16b20f2031487f80190ba6000c00084e924461f2c8db88610f3214e425e80c700063c5c0bbd7d51e9505ae01e80c502d626dca3d813a82d705ac06285f1003105ae01e80c500324faca40813a8087010c233411d8002031401e83fd25ae109201ec03d018a0304215403d93da43f40b58f4b007a04741dc80190ba6000c78b879d109205cc224844d21f60264242851f02ee2f943708191103644120c8c5d30002440c83b90ef056a03940c0cac71b6505de000847508ee440488285a70b5a3d6c20c417380063c5c3ce88490f321f7c07480190ba6125423a847708e2440488290fb2c9e02644a5907921de26bc002908a82d7000c87e841d1d9e03d40b588430f2e567c95d90c124aa27e208ec0190ba6000408e8f4b1302012487e416ba1fa00044c080190ba603d40a0404980061074767910301ea0504421879725760124c15411d822640b408a9079034a0234033802d018a43fc00c85d30006000471a841d1d9e440c87e80e91e2e04743c9818b0f82422c9118edd220213940db848b27a203948828299273503160628018829700642e98003013a5b9c964924e8283112422c85e5092903de07480031e2e03dc3cc91010fbe33ea09fd0ed19e243ba08ec1a5007a03a400181191e2e112422687930f3a43ec3e6884929b21554ab8913108de4414371849881fb067c61f84eb01fa1f6208ccf1701d24eaa036cecf0006020478b806c822f123c07240fd90521f042018017029503de07c8003007a3c5c3ca87990f421f7c05094b9135e11243c840e7834603e40018843108a25043cb87df1e2e4aecacf87c71e960b24860925521dd01d676780030f2e01d204ec0010892027203acf17257601b67a589f9009349544ff40198276440c044806d21fe43f4001800100ea039c1f780f701fa10740248019082a045c2ed85d5211644040db81e930721cf478f411782862ad200cd10321fe000c6e7901100320384880807109d240b2024d1930eba012480886ba81fb440c03690ff21fa000c87c80fd14fe2a742488aa3232a577c00c40fd89ce13ac880893d205903de036807501ce440c87f84bd0002607c00094191e961394001841d1d9e3c5c3cc885f028614ea079ca831512197454240e7a1fe43f400190f7085a51ec211851f21f6112c54085db0baa422c88080db836e630203ac06d0b0e0fa4271800880db43f425e800109ae134487b854300ea112403680c7a5ae3b3a05bc0851aaa2af2042c65d1e7501b60018e3501ea010cb7387950f3a2084424806d07aa0f6c87c83af076643ec881809922a2099c309910521824f443238ee280eb01d426b90f721fa000c000854314fe2a7422884911e962a8c4c6805701625704539835b14a901d626b90f721fa12f400184e5010a43e41d880b701823b3c02180752dcd030600092d6816f135c87b8001013b11444c08f4a810b153c26b90f709a212f40018e35083e3b3c88180f500865b9c04487950f3a2084424808508a2112c7a590fb00ae0f047c49150810b000c54483db04ce19743339105150a1afc5434075ab721e52024c0030b8e610c880401995422bdc5524009827604dc08c84da800743f400c8003261e3b3a001c0090032000c84580010092078c2f5858521fe260410140498032000c84581b50366031c81681e502ba0e9c9e68fc28013002487c84730032000c84580011c6a01d42e980c703c202140248ecf016e02740008003211601d406381e1009202dc06083951c6a0064042826d0ece0a3414590ef1dbe4ad44fa40c780324c3c001908b036640b47678ed502ba3f0c062c54d0275012603a85d3001243e423980190006422c71a81dd010a3b3c07a8049013b49a454797551f861124010805b02ba125487b902d10860ec40ac882d09ca100a024ce350032021476780f5072a002487c847300d60a343b390c1050a0a2c0244085a7e2465c3c5407580324c3c001908b0002078c0d9902d003238d4767815d1f8626348cb9268809343bc76f921521d9002600c930f0032000c8458e351d9e012403a8fc3131a49a435280091daa5bcc9348057131a4c9c95240759d9e012487b80f50006422c0ae816b205a43fc282964d22b200d483c910300ea4ecc8a89385220243ec88285570896581cc05826680eb000c8458ecf02ba40b40b590ff0a0a0214b269103028638d459380190126000420a8913279e24dc88286f913f21b8ca3f8bf280930064001908b1c6a01247e1816b081d012622f898c8033006404e80032116032c1954019818a012400c8ece8093000c84581b302b2008403a4019803243e4001908b018a55647e18f4b22b241e40c7809d036605640168005008a00048818143009243ec06c86330ca60d343af93d918c901262268a5d0092198c04140198006422c06295591f86006487b841b21fe05ac4f640c5813a031406340d9856a122498b40c79f86000c84581b325d6540ca2d8bcf0286440a062c019298643da05fd50b173d) (ReplayFast.packedGroup 6 0x3f0c001803f255e1e4c3e08929205a005c3ce88490baa11d4215811d2205005e00c8fc3036606e40cb908a8027000c009801700c20154767804521de27e4b02826d027d011602a80dd04da3b3c009801700c200647e1808f021e41e404a810d205a002c08580f721fa03bc02280030002046478b8449089a1e5c87d83bb134e0efc0fd910121da11d40b5908b01b20bbc88290f5035e09a202ac013002e018400c8fc3011e0434816810f20f206e407b90fd008a0004881919d0842422c87f85db00aa1b8c374910521de395c15a90fb01460bb202ad0fd0026005c03080191f86107487c8473084243fc8ce908b008a06441818082802f03dc04d80012182005c136827504f260a48774017a1fa03bc00c8fc3008a027c3d1882d2206004c0508055011e043c83c8095002e000c000919d0842107484590ff21f2176c9f28473080a06840d1863321ea247488040a181ee028406ececf000622d2047c0191f8601140018013011e3b3c78b8795243e04d425e88b504da046422480f701420184750862101ba43bc09fc271253243b206ec69500026262050c26d013600040b9982904e9023e009841d21fa004c06e90ff027e00647e18045000643e40508449011e04d43db87bf0f9a21840a5910109ce175429c414b877600647e183bf26d641e42aa88fd2ade422c0d388e921e9023e87e80f701ba04fc00983bb0142112425e808f2206484c0a586e921de4c2cb17414ba1fa43e423980ef00323f0c02280030932210c9b68840811f12f487f85d30922023a050d0fd21f211cc06e90ff027e03bc00c8fc3008a000c00080a101061e8c3d4882d0f76212409a849518961754292908b220210243f491030dd218cc15a90ee827f037487e80ef00323f0c022800321f6113405087a30f7604d4009800300323f0c02290fd21fe43ec22681191d9e03bc05087a9109211c424a852531ae051206ec13f1d9e43f407780191f86011404d80031dda037445a413f8842004e87e90f726de1e8c3dd882d00064eb476780191f86011409f90ff002613040a5813300f24dbc3d18823105a1e7c228808b00d606041d88f31118a0f5c3c18733041e196c17c921c829700647e1810d021e40b483c958122b213cc87c4013a6de1e8c3dd80ef008a004c00b8134827f4dbc3d187bb01de130c9ad8017002503de87e80ef00323f0c0228003029643fc07b90f709864dbc00987a3002e124a07bc6e121fa00647e1804501ee43ec2268471010503de0e2814b21fe1b8487e80191f86011400180f72202175423a8be513d903de0e2814b21fe43f409f908b0bb603dc4f6413f838a0ee44f6809900323f0c02280031e2e0464224851f077e155409f9078838b052c87f86e121fa03bc00c8fc3008a026c00190f908e6020c224844d21f602641dd8191211607144d983bf0c924dac83c84dd0aaa0754767813f1dd907561dd88e91da6484a0e2d0fd21f211cc87f86e10006000488085d517ca0dd4767419188e600647e180450106113487d844901de000c2ed8de1108a1f7c0eb89af034641e41df9100830311cc0c8414b829601e437090fd00323f0c0228473030243dc0c8c45101050606210814b8dc243f407780191f8601140018ecf275a43dc78b81190f261e74224844d0f9a212487d809900fa106c87c84730932174c0a591010f564dac83c855511fa04fc845414b8006492c500908b205a593408d814a82ef00647e1800309ca1414b5f902c82e73b3c860800321de3b7cc09415188b20004a0c407d8776139404c80030002022c20d842121f23b3c6c290fd220603d478b847300ea1e4c42188290806102400b863300fa12248168501220205ac8458151262d05ae00c8fc30326176407b4151846e0a6411c90f480fb000c03e91b708e6026400c8fc30002329c76e97012baa422c83c90f522021fa41df891d05661124882930121dd04fe00c8fc3031e043c3c987950f9a1e840ba80191f86063c00081a9034e440487a848712d224dc09f414b88a243dc07780191f8641e40c7810f008a000c00083751d9e22d495780dd8f2a487c9da40c189ca13bc8ac902c807b00f420e803d21fa3b3c07a80191f8600fc2e980030002106c95791030f261e643ce80890f821f7c42480dd023a11bc23b80c126ad04760448001093241dc37190ef02a2441206ed0ff0ba600647e180c7220217c449481b32059031e00c8fc3000607040db81bd205a422c83c8189187d00f62e990fd00323f0c00190f7007a031c0cd841f1d9e5b9c07a87990fbe037423a91010bd206f484590790312075a06ed103000643f476796e70f3a21242e9809d21f603d4927849920ee112437090ef0302147a063c03d21ee174c87e80030002107c767809d21f60264242915101ca154488180c59a1a050c4fc8a38813b5b9c9648dd6807b00647e190f721fa000487f803d205a043404e908b0be2067c532819303123d2c83c81bd27e617ca04ec03d205a00647e190f721fe130c001809d036e44042748a8a81833d6c882409da1ee43fc00c8fc30986000c00088f12206465454b8f0b0d8a5fac548403d807a06cc981842c807b422c87b90ff00323f0c26180191f86000c8ac8a11031241e200cc019018a00f487b80c1205a044c87e809d018e4664767817302ed031e2c185412ab217ca060d0fd0182))) (q (ReplayFast.packedGroup 6 0x3d2c049891d220a005c767803f013a119c5f290f70f261e74373805b0fe62124877814101625374179826d21da43040f881c8802f004c87f90fd0002440402a8f4b0126247488280f9002e43e400290fb076a440c3719499105a210c6f040178002024c48e91050386001487d848b01ca0acc87786e70bf600f2009d101002e43e400290fb00323f0c022805f00261394280890100f640b202fc0191f86011487b804b000a43ec00b90f9076a11e400185d30aa243f407c844b092a210c4168823220623141eb862f0c22021478d80f2808b001487d801721f20ed423c806b00323f0c0018001084243f4767910301f200fc957808900ea1e4c3e88829080a18cc48e90f503424ee4876801d037a070483c902d03124ce41a993688027005c87b800521f643f422580f921f2440c0099079037a009468a8843108220b441b88c52c0e18cc2aa97ce804b022400086e90dc643bc7e991048027001487d90fd089603e400c8fc3009611e4001818900263d2c02280252182184cabc404583120674087804b108621143dd87df02660d6c90c4025800a43ec22580011a2a432413386e121de441415a828705d9005e00290fb0006106c87b83b321fa11c4225841f1d9e5b9c3c9881d0865001600c8fc3000a422c00b80451e95005e0598005211601f487b80191f86000c00090fd01f2005c070846f090a121c24490f92202017c88281a30bb2075c0c493f1015e41e476780212dce4fdc07381830f26492c2aa88690d52168200bd0fd000a422c03e90f7002e00647e18079004a139427e850121f240b4239938b00f746e4c57402580f20014845801700323f0c01290f90a3e55942aa841f20f225647674025804a4fc47674025a1fa11cc03e90f7076201ac03c858b000a422c07c80191f86012c21780032dce4fdc3c988290f9a3cc439980250ba61eac83c808d021e06740c487b902ea4ce43c19169094a0bdc2fe88b0804b000c87e807d21ee5b9c3cc87df08e601ac03c8005211603e404c80191f86000406380e5053201ec83c856f077e174401a802507922ed43bf9433016101ee046819d031215a203cc005211643f407c80191f86000c88081a30bb24c6c02fc07d21ee005c00187dd0f2e5b9c76780790fb2000c03e90f70fba1e5cb738ecf105a4404002908b002e006479880c11402001e02f902c800b01f487b80990006000487e80071d9e019407a96e70f2601ec87c8485000a03943f488ad036a440483c90f508ea489415688f91f1d00160008003013243f4045800700f643e424291512206020c816807d21ee3b3cb73879b10061e5c07a80650532001487789f90dd20b641ae89b4800b037c00080050566257c87a8aaf21d9020e98b952f018901ee001807d21ee001c76796e70f3a21243c988290f2e03d4032808b01063d2c00b8001118a01ec816964d009e06cc0109079011a023c0d481a7220243d424387e9071e53aa047c473013200043d7829901ca122488282690d5a0a848768d1521de1124a6e407b88e6005c045807b000601f487b80071d9e5b9c3c987c10f2e03d403280012baa44042f487ab0fd241e414c808d034a1eba03dc0191f86042c086807a811701f487b800301161e4cb7380071d9d022e272807d21ee005c41487c11e6243e427e81772201001e003808380fa43dc00c8fc301061394045808f21f243f400980ef08a23cc4239818f105a41e442192e30f61023e045841f002d022e041809b00fa43dc00b80031d9e03a404584fd220205dc8db82b681173b3c272807d21ee005c00c8fc3000643e4776879310521f049c580c31ad261a4409408380323f0c0478017009e40b42039101035a00647e1810d00ce022c03e90f70096000c00090fd01de020c23a90f9090a22b420f8299242201b2041c4732baa13bc3e58833271501f600b80191f86000c0a88f4b00fa106c87c90fd002603bc0c9818f211641e42108ecf1dda1e4c027902d1402101c880404f8236593201ec41d21ed005e06e80831e96005c02780a32202028483c90ff00323f0c0018001015e116483590fd21ee175426180d90a7214fc27284e90e9200f4816895d2342062484540d980323f0c087800310b6216490f87c126b624a40c480d881bb020c7a58017009e028c88090ff00323f0c00090f909ce02bc224845921fa43dc79898dd0cb1005e0519101085e005c87e40d9a05a482484540a38146020c7a580b388ba116c32240a381063d2c00080b300323f0c05190f7090e028483c80831e96000c000826d01b200940278059088e3b3c860855512b2422c3f4829904be43b40f882590fee1e5cb7390fc81b3020c7a58001015d028e0418f4b000238d4a7989b328e902860418f4b013200040509101090e15bc0de80e52c9e06140198021024202bc056898908ba097448e82b32a7a400a050d0fd01063d2c217801727e2116c3c586a50c89005e76780f5002d023e83c818f0025020e00c8fc30332004a02ac0191f8601160c98012802f43fc87d80191f863b3c01f8065000643f42ea8475255e2f943c9879910be011400b842c808b21a441484750baa43ec0018485091243e488284e70dc6120431c86a91a8e14f4356874f0b3a0edc912855e802f43fc87e85d51d9e11d400180191f8600fc957879d1092125422495710aaa3b3c87f90fd0032) (q (ReplayFast.packedGroup 6 0x1d4c45c8883318a522c664406da8ea301a02fc54116fd016e2a68f2f0a0d015e2c38725232e140a02ac0572de1013ea3b930b0d36571cbee83c51d71012e395888d0c7d01260178097003e026411386990d1d01160228d5b1a150116bf48c2b06f6338a012c025008a088419c90d6808b30844e7804505a22e02022c02505d60ce488b4043948a296c1088a32807b161446e402597f2308a00ecb7916dd00662a982d71cd9004e69f8a9f0a6635b2002c005114658bc00587570e46314c000967f007a00640a18931069a18d4012801d174e004c7a68e791ea64bc4021923700721e4c01d805d01023c44007812f17a9007600c800500021d5c4518143069a18d4b3f800b2c5e1c8c125801c80270014b17967f0016228c00c81430eae00041a686350e46004c00ec01d1dd1004e00c800500021d5c4518143069a18d4b17967f0e46004c887801d803a010e3a381fd1dee46ca00cc03d000a00040058eef003200947ab8013222100f600580052c5e59fc62987470e4601646558a2d2416087c4cd91b3007a0cc2012c005114658bcb3f81fb0039006600c800b0e8e58bc391802503fe07f48d9803db09e14342154025800a228cb3f801d8c563c2a00cc0050002002c777824713f2228cb17967f18a61d1c3ab88f706620cac5168b8705fe0c2c10f82eb0eca01741c1895703ee3f7a009d34d1e25001600584e5000a18bc20b8d850026025404b8093013202247ab8eef222244dc899907d01d24bd423c882f105a46dcab59045064a44b40d393b880271c8c00285ff2c5e07e4c24896d1e150016b1781f90eae53d4a7d94ed01aa0014009832302aa1e3c02c805d043a3c4400c8143174e2e3c5ea801d1471004eb1794ed01aa07e4315920d29ea1c8c6a694650c4a0bf435183a715a10016b1794ed01aa07e431594fb241a53d400286250d460e9cbb48ad0800b58bca7680d503f253eca7a87570c3e180c02c805d043a3c44009801902860d343318005199e2b14628801d825e003c7e582711f9d00667ef95371481004ec2886f4801758bc02990310026014c00588ff2335002e009800b020a51da005c0130016014c6558a2d00324e7ca3b4019b176004a00bc387263d004e785800b00a6466c0648cab019e049445183eb07c225b431181fd03f634a439190170d99002e02987231e1610742108007805a00cc32140059ac2198c5ea4003819e0ad45584001800e422c0018449000243dc87e8005008a43ea001c00300263b3c00c8fc3007e43f407a92af0f3a212400290fb08e2440c00590ff000e422c24a84970baa44040db8024800300647e180131d9e00fc000879500d9000600c8fc3001643fc261800300263b3c00290fb076600fc88183d92182000441083d50892113cb8d8f4a8017004c767800b000a43ec001841b21fa005c87b40138016107400e90ff21fa001487d80191f8643dc02583b30896130c1ea8013103d007620f800b8016001c845801d036600040f1803d09ca007471a8b27008501162268ef31e95010e00c961f21fe001c84581b3000a3f0c001800103c24564b8f91f320f215e45e78a13153605c4533403d89ca001c845801d0366001487d80191f86000c000964d009e047c99581e320f244042bd8557142a15343f7401da1f2001c8458001205a002c27784eb22024cac87f400b8016001487d90f91202001487d83b508f2374c4154017adce1e4c009c81d1e85002e87e8449000a43ec003908b089a112c7a58ef321ed001e00590fd0bb203e400290fb08f600647e18003000e43e400990f700960ecc225809d092a3b3c421841f1046132487f4013800e43e402a8f4b001643f42ec800100925062003c0551e96002c87e85d901f2001487d8001076a001c87b801721fe139c6a3882d0025001e00290fb076a002c87e85d901f211ec001844b013a12547678843000e20b46a3401780aa3d2c00590fd0bb203e4000842100ea004e421805a800f002c00c84e7018213bc00390fe8017001487d800b08e243f2005c03d220a005c87a81a1002643fc880800521f6024400c8fc30002002c767803f01e2119c02f87991f1e1f7c00e807b018d002e00c8fc3220200f48828001002e43d4021800b00f23e3c00e81bd20f2062408781c1205a068400990ff000643f42ed8a6501fa051487b400b802643fc00290fb00323f0c033800b00d640b487c90fd083a43dc261844b008901e6880803d220a123c00b90f50342004c87f800521f6024400c8fc30006000443f87d900aa3d2c0498079031241e40de80e5056a43bc1cc81db00f7176c87e40798342001487d809110fe1f6400190a121f900f601e80551e95017e032805e807b005c87a82ad0342004c87f800521f6024400c8fc3007a3b3c032803f01e2017e9088466807b00f487b801721ea0ab400990ff083a43e403590fd000a43ec048800101f2176caec884900b70504a0c403d802643fc00290fb00323f0c261803d00ce002c8168045089643f2022c00521f60ecc00c8fc30096000c1ea881f104a20743de8431026a15540c496c920f100f600990ff002e43d401e804381f243f201ec00521f602440d082ad007a3b3c1d980191f86130c02587af10460f54224844f27e23d2a01ec06501e248440214017802643fc880800521f600647e18003000243f402a80f90bb6) (ReplayFast.packedGroup 6 0x1d9c33d9324825312d40aa8035004200b40199849057a0e7409441fd82aa1d1c01984b50fea0c040fe91d9018d07f60aa830128ca1d5c19c41f7967a509c0edca7b1c7906d689d8eef208a426c65391328333218c334867882cb3a6c0b281da82675164b2b40c98e460f943108372800b00141c180c8800b0014064c13312ee23844b8835b0369001609980d701aa034c0649639000a19047c18141aa2658ba002c723114606640028311028104ce0998f0a83eb0c343e4812f159d07c61f983e113361c8c20b85ff02a23262099cd7f2c5e0fcc1f0899b0e8e1c8c31186211a4e1c7c0fc800506720e0c099419980165efa00bc1990e7e303c00b86d90b8907ae20989c1096614720f1cdf50ecd045e0db811683c307e46d141df83be197c3318aba83bf2ae43348abe8353139446f85910351077639087350785076e751816d203d07663728564815f201438189ca815b02b499880ae83af08541e8830d1012202c44385c883ab0d8452341cf86aa33ba0e5d30f26920a5a0e4c7850a31071e1b18355164507162968592837724dc78e41b591c2265a0d9c7412f120e34bc39707037a425c3bd41a98b1a2d7a0a2c5eb2dd102de05b8abf1572199c1a640cb8e823a7c2c293c7089203042e981b503521c4438d806f037606cc3be87792d0e17bc0a280cb061e0b045f8907d222e411489d914107ee03ec03384750002125414e9225107d06ce2c293c70b6a06cc76b8dcf261e040c1ba9053303d06ce0dd8585036a4f1c0d487110e3601bc2a885e917e206cc18791971e8e234ca9686971df62b8a0d9d197036506ee0d48711273106a60d48b6683670884822909b21ae3f7c0ad8042835306a42c281b3162a16d45f8877d0bde4a8472c41b38b0a1d8479b81a9036606d40dd8b97019e1d845f886d31cb20ce41c181df0236386c1d5822127d238b46e68167008506ee3b081bb01ca2fc472c83392a8a0e0cb1c85e91e4d06d62db8ffb314906ce2c293c71dae17b42da81b30ec206d46e741bb936203943bd82b30ded06d6987810306ea07aa0d9c5850bda16d476b93c7078642fc6e741a98e422d9a0d3c2b51b2506964d289430305068e0d18a09147e073c52141a38396306c573402b8c0200ac6948f550ae506767a780fb01da39f20ccc0d101ae1b5c00b41978c4a1c8cc2487471a4e00e438e83128327050c3a7419185a2441a0c7ccdb12a5063633e812d025e2b320c1c09d06aa289c1ad80b51451039eb3f80e68303057446a40078042001a0bbcd8f1dcd05d61f783f882e73e0c5b4416b8ac6638a0a8c60b1f41052e02b8cce828b06ec1a141418e7a13da09fc731122904d638a878082671c747f641218a82241a08ecdb52009046e06687e2823318a4bde407b85fa01ec4e6410f808223cc120410d86b62ee2085c1c70c0903ce07980ff94b231c207ec3891341013e3ab804f168903e639185f881ef0f84a9f40f3816a2c7a074c699127d039e03d831a81c704bc8e3404f87d65b3402740dd8b0e5ba206cc6a90cc25e3200acfeb002a3dda060c0c13135031e19c8de4818b03a4a5592468183031411185ab2e0e3c94060857d03c21bfc08380ff0d821a1433b92b70ece1c8c01240c58aa20f8a061cd4b15fd03062d595448167112446e40b18e6a5c9a051c20d11b9028642686932ebd027682c8a0b1a820dec528409b87de160c492854d00ba0022049c5ff1dce02343324091ae0e5514b2b408f943e0d8c530408db0e6189a045c72316ce51dc300869b0e46022c37995c71c9a44c2045d62f0d361804347827d18290216c3889d081072e445f68c490422331a040c2171c41010e511804280fb54d4b1e4079979e28ba02fc0e101a2038c06b95fb12220bc202bcf8700be32c402b8c97161e01f4668872900f101f666d80b5184101e6b4a8a5e80bf262c02f80792c5e3e1c281807b8c020c9c10d821d31d2111401c40798b02512c02f40758b024cca02fc05f194a015c64b85272b3222e44268a5f2a662c3a02fccc300ea3324b848057192e41cc661805f19762ddc02b8c9700ea33242fb88b911062014643858510ca21342a393e11962264425083cd0d2e118c21785590b1617b203acb7700be32ec02b8c97082e151c52f85350ea622e44268fb700f1017e02f96851986015c64b981b0c2a321c6649709118221f445c8865109a14c403a8cd120f601e652f87fb20b901d602b8c9700ea0f34098968c80eb015c2e991d116a5017eb428057192e14c466181430c2a1d4c643805f079a015c64b8697318a181c668806d23a232c2036c4a11cfd017e02b8c970a62330c0a18e8880af015c46e820d00be330c9359685199211a47c3405f8a06017c0368cb080bf140c5d2805f09da332486688c110fa22e44328b0f19760634300805711ba3c4403c807519a101e602f8143161e32ec2c7838480eb4d0c4e3406d8d4624fa02fc06d16fe017c4c7806d0a46160c51e405f80be358c5bf806c80bf33240368cc32a9e0f3402f406d899a330c0368cb100ea31dc03c8cd11bb22f4203cc14300da32c425580790bea17dc6648745206e0bf4c184079a00e5c5203ac0b51f0d01b62c1872500ea334403c8cc323de01ec5f0806c80f7050c45c888305fa275c27c8ca480f3160c39295b50a0501d6b4280570b061c9403a943d198501d646e820d0286))))) (q (q (q (ReplayFast.packedGroup 6 0x21f43a08062813732cc5ce8169013a049c106866d12fe4fe42c1854d193a277c2978caf07fe026c656416982d202720d9c8c110fa22fc3c6839a82d3323c6408cb3173a14d4659866d0ea6230443e88bf0f1a25fc3a0963900c61a9c07986191e8241d45ff4147828e05a4add8c6e82d30e54bab8cdb2ddd051e1ad81470aa247cc59841478eae56ec1aa81b319ad04ae4618cb4823b0c246fa40b7816e021c81f811d0cb60d32028cbd7261e0eb4170919b00a2008c1ba81eb028e56ec450826d02d204ac7d98ace82d33f7c7cd8faf1faa003c7ec8bf1048a184c9ee80eb08a218bc00086710f523f5c42498b104ce3f82095d30f075a0b848cd801f06ea07ac16d8147025611941d4838108764fa2095d5bb024e04ac86b8eb119120854699412bab7622840939491025600720a3d5bb114215949878169075a0b8498581eb06ea466c028949101120ea40fb8faf1faa003c7ec86130dc611447f08bc5123a051c6358be283ef060c09581f7024e2b7a0fbc6a513ba06320b4c1f70c5e060c136909b02d20b841d64169a61e3d5c1ba919b225e01447ef8169280644fc3d1841f105a44ec462913283ef060c987826d072a07dc84d8f57075a0b848cd802100a23f7c0b4815b0f9e500c89f90450f4a4a8c3ef913b183e45020fbd5bb11422fc41d681eb85c24c2c1ba958c8393197cb8541bd873e0792084c1c9021206f20edc0e7139907261ad81bc830f061c00381c8838708542b2402b84ca063c01541bd837a02d44b741bd92320d8c4ba41b58e763d1a0d2cf83019d0596a14816522d505fe1ad8c7e82cb05bc2178ea6825304a41368132826f0d6c68f4133816a298a094c26d2e39048629b809c822b37f46f986e71c0904261af890a819f025c04c80d501ae134a05fce9d1b0d02b694f8296806f00dc34c860f04c60152024c4e1044900e63b282251af500d60248035060204dc01c4049a40600d417e80490a8a47ccb2b4049806a0bf401c805d009100e601a82fd007212a41fa8b6b00c2237439c8b1080ab1a2c71f868e809323745884039806a0bfc1808699009235ec02a8038809300d417f871b0e4a0124586805587be2daa024d67f009100d62a180ad00aa51c401a96c9026500d602a84a928b602b40f294612a92183430787470e4a1474575841d006a0fc44188657019e238456740ad80aa5524300860f0a865184b4e80550a86518425486990e8e1c946bd80ad07e2195a02ac6990e4a569c05f8054818f03cc04e8a69039a2bfa05fc7472a92045406383810c0202fa063c1150e8e55243078601131e1a640848157017f1a642548725017e35ec32b83f100a2031c4f38413085104263a38108822b5524300860f131e1a643a381550252015408487470706048202ad5490c1a1d1c02a965682130cd4a0a866e80ab1a64254872531065164132811500aa3b8c14a40cf8e4a195c59d91b4818f1a64a9188011dc60e2c09b403582ca150c0948747096a055429080350b86152c2a3841b0a46033c056858b06020ce40f284e528ca06d41b3814303ee2f3c7cd4035806a0554010802d0252292c3a384b50a4206f406380e514ae02b41378164818f02b40b285470386150c98e854b0e8e05540948a4b096a14840de8035004200cc06386a5015206942dd833918ae0612063c0ad02ca151c0f281c30a864c742a5874702aa033c0948a4b096a14840bf810905d61a740d297ef018d0696b00896282ff05942a181c3263a0404b2980ad02ca152c0e1802482cb055405684b50fea059439080c682cb055425a81290e8e033c0568521005a008425a803502aa1fd401982bd02ca152419c416582aa12d452581bd0e8e0794418833920de5f640bf8ace819f107421089c0815b07acb178747096a0554290816503b610840f58129263a07f4525817f0b72151c0de8033015a06940ff823f18a502b60aa8301004200cc3a380cf06fe0cd4490823d056202b41478a62834b152c2a38155060200cc3a381ff047e0cd41ce839f266a2fc40d241ff949605fc83d8a63005a00420fec747096a05542908129149606f405a818483d7008401982010449076e0b2812914961d1c25a81550a4206f4010802d006627043fa81eb083a249c88689f71eba41ec2b781db06fe26f40fe81ff04031884391984883ff00cc98e8a030d4a02a4ae741fd86fe0554019823f18a60e741cf89a51062060a0edc12914961d1c25a81550a421fd4493910d0ade3d744e0841d060200840198335316208fca7d80cf1b4a0ac441886f90306070cb1a81df015a3f040218cea838700d4010802d00661c8cb178621161905960948a4b0e8e12d40aa8521037a1c94a2d854328e21f542fc9098825312d40aa8301004200b401987470a42434c4e087f503d6107409485b10b6615240b2813b0e4a0fa46b184d91ffe58d4790812706fe0cd4c58828f28f2085c5f890eb21ca40bc560416582aa434c0948549096a1fd4063c155060200cc3a380c71d0d04a60108033025212bc09d4129825205543a390d3096a1fd409d83e911ba05948ec81da82cb23743a3892723e62c42094c1550e8e434c4e0841d005a008401981eb096a1fd4290811502761c941f483ef09b223740fe984923e605543a389c1096a04a4180803303860cd4c5883c70df236945f888a502ca2b120e1c1c30706) (q (ReplayFast.packedGroup 6 0x51eb3f84ce828b003c74a8f91168e3ea209ac36310e1013e045891f009e162206cc363165102f630098e9145902460488d1306b6328a048cca306aa02d4677407785fa076a025c0fb08ea02f2004c6a90ed2196c2fb800900965b4c06c926b1abe22fc12088910f1a4984ad5978b08e603ec0a3406380c6022c1c8406392ca53bc36086011a9227aa02ac4c500aa17fcb1780630e8a01dc17e949f2416507425d8723182a10d4b9b407786aa299c00388b9100e083442681f5159e1c1cbb087c880ab050c3a286a302ee17fc07b962f04360484276806306aa0154b6687230e9259fc03d8f89145a05248d4880f159e299c6068943028a154a031c4c52d9a01dcc5e807701221d1402b98c5026a018c0a0cee518a904d636886950bfe0bf41c68135293d018e0798ba9000e230443e88bf0f1a050c03140778d2a02440798ba92c5e17fc3918745000e22e44268143028201dc02b808d1e0e3cb447689d912723b4c0fd831f029901de460887d116e45d445c884d030e49b4b4485912c860e5c63e8077032a52220c3cc7f2d8e114a048c091023b5c741b88a628123001c45c884d01221a8c08e8141116e45d44328187023a3274646800711721a8c426953f079a233c944418782a2265464741518b325e3c23e9168828332a48f68c9b2d8e472208ec57d2dd1024636d80c10e461d143468b670da21c8ca2b8f19063e3682003c11d03261cb400380090e56328cc628090823b002400381930e5a0d840a098c506b60d5408e414186c2002400381930e561cb461b8cdb039d047660b8cdb19a9024663697af06a6336c62c400982861d4c93a800710a6050c93a80070ea613d4003814324ea064c3968ca906c237c461c40078286064c3959275001200d400393f909f600240038f0527f200d4254814324ea42b40aa872518f22b52003c009006a050c93a8007040a001c004803502861d4c93a853702522932003c007001200d400292030879001e0028009006a001c3a480248013050c3a9800907ba04742d8809082430874b17411d828649d40048753023a14d469d411d828649d464d814324ea0024687411983e254fa004c00902861d4c3a48a5306c62aa2004c1430ea6148c0c9872b0e4e49d441d81211586105c08e80090bfe0464b1783f30282054431181968013050c93a81930e5620ec3a98ac3177a002420b81210a4602d4510813b1cb607fc0b88221010637bc0c38f7e823b050c93a81930e5620ec3a98ac3177a002420b872d016a07fc51081710a4604ec72d811d030e3e12090c83b03261cac0a1875324ea2b0c46d814324ea064c395883b0ea62b0c0a187530a46064c39386991eb2402c36a8121007a049ca3a8f211aba3bf2090c6072a120494bdf40078242001c0c981430ea649d43498ddd27921cac5614121800e050c1008752800f050c3a981930e5607f410180070bba081c29b812103261cac0a187530e923cd401a81d4840f2d8c0794007800e080e0fe81930e561cb40a1927514da02d46be8b43196d07f60fe820303262dd4349872b2fde2c0c425420382861d4c0fe927509e907f60fe8007840600d40a187530a46064c3959275000e13ea102c1291885001e25487251796105c3fa8151000e055c10280d7121a1732102c4a920663ab4bf9420382861d4c93a8ab683fb080c0fe81430ea6148c0c9872b040a0d6c56c42058d8e4814aa6841724e61d0c1928d6483fb00140a187530a46064c39381fc840700140a187530a46064c393820303fb12a401a81fd24062372101c14314e21d4a100c741162a022c29186c111de1a4c9d089350dee24dc110803d0be507fe6748535159d07f639291b32fee477426f41f78e46423a084c1091d99075e084878882d3042464f41478212538a00dc109003504ae08487b4821704243d640f582121eba05ec1090f65024e08e8e5480ab3c2c3a2875901260fcc0a8962f043e0f8402a808907e6266c3a287230bfe024c0a881432c5e415c0f8949f0c462edc08f983d02160fbc0478553028a3aba049c7452c5e415c1f0805501120fcc4cd949f028617fc391841b0eba042c4b68f0d0b4602f435f8357016a0bac4fc8bc080ab024c02a962e8127042409585ff0e461d143178411082e192c0008f0100d21a54b3f962f098a02340bb8f0d1a7a4a6489d8eef0126305488880f50ad615c4151956322824be483e412bac3602f420885ff2d9a1c8c34a967f28ae023469e81490a3d042e08f983d0d7a023a02ac5ff2efe049477781512d9a1c8c3a286952cfe3c2c7ac808d01ee0c2c69e896d029a047c091983d088e0154822907d1fbe305494d815d04da3ce47ab405b87a208540eb87050e0e186cb6d89ca801304ac004810b14da016a085c05b028e32c44f08361021630ea0a3ccb106aa33ca02dc05b2dda5baa02dcb751a3232c2004c12b00b6051cb588008828f05a4004814706c62c720f5c12f0ea105a6370837d2f42042a0a3c3550011042e1be82570215026e3008f0b0d4255c202dc12b00b60d84004405b8256016c60c800880b704ac00480b506aa0d846084009828e0024b5a8b06801332cc04d809d173a05a43a5858512f64f1c45c8c9d109a2c1ca998c8f07d23a7c2a6805b001105a633680f32a8a162c7528b06813732cc5ce866d1902027404d80f30a6e1d4c45f88c10f1a) (ReplayFast.packedGroup 6 0x2b405980d30072001c45f878d11721c343b09877009a03a47958de709ca02bc2e982c32d821bbc00b80a501de30145d1821301b903be01c80b309ca02b406980e9015e3964386876130ee013413e826518c20d4c63a83a31dfa049a052c0ef08ee0d841b186fd2fe2029200bc725192a0d8400b40af8e1a1c9401c876130ee013409480af192a005e6178265002d02be39280390e1a1d84c3b804d015e1fb43b187611d120f34795846c815f001c45c884d110604a4392803908d61ca407c8903061202ba07ccc85184a0d541328cde81d302cc39197831981034e39180ad01831c845f840b3815a1c8c3908bf10e1a00e4056876130ee0134b2c80b30d0a39cc06094fb1c721a14739863b1cc60aac06940dd81b638b2069ce690ec61d847958de701de036c71680d31b9a4fa420f841d1e7a11b477c40db8e463a5a069c1ef04864edc9e940c1890a121caf18e630c7638e418c8e5881671c8c3928039015a02cc395870d0ec21394161870b0e1e2f646a18e650d1211bc353848d1cd2398c28b83b50a4603043a6882b117222fc41b884d0f1a10dc7a192891aad02ce3868039015a1d84c3b804d09ca19740598e730dbe12342448e6908de398c73283b5018220ac41b8433089a3cac6f340c19202398a059c65d0bee1cac3868725007202b43b09877009a5964272876301825c2445c88830166034c3548b5d193634bc1e6836108da09fc61940d38e4a1c8432e814b06c230c413e80d31c5902ce8c3820d016503063b0870d0d4e1a2432e872b0ec61c8c39280c10892240c1e883091cbe1b4c1dd83fa8183030445c8006818319743b0870d0d4e1a24395803930ee0134161876311060304136827f04fa379c716804729f638e403482ab0c76398c24280d30d5227145ae960b079a066c23693e9213e2f22069c7210386052a060c8830e1a1cac01c87630e4203040a58361184e3acc61d92791491030601c87230d52020cb2540ad8e1a24e40608105015a1b12065c2171bdd02b606087630e421c943b080ad24f6078c7708e58815b0b740ab922b015a3bc2060c0c10e420b743b187230442375473b83390086273c06581071c2e033e0b0816d03a6382c72a86cb0a0217ba065c70d0ec261dc17440c18e1a0b9c060893914090306390872305ba088416f87250182023c10b8dc31c4253a470a8167027637ba060c2dd0e4608840a18e2d05ba1c8c39280830182032c2d7973c8197050c6e68143015a38e416e8723008614d41ca8243019638048bc81af0552584c3f58129102a23d45be40cb8d4e22f2060c1431b9a0b7439180430e4a30b429a872902860884056870b0e2203041ce833502ae427c39182dd087a25245d0891724f210e45ef40c182861c8c3858711065a0cc40008e5506ce1414121917b1ca218ec5f340ad85ba02b4a7a82b10e461c9411f8023006604f40608dc31b92010c18c94e91b7e25e46e040c185ba032c0a180c081970b743918721042e023c6ea8e211bde059c0ae83a30632381a060c2b10e463964716831929d2250c02140ada60e57ca054c12d128900ae067802a81330014b2b4097800a5c7203ad1d32312575a01cc00500725c72031c09701324e9a027c14106b6334a01cccdb2cad00662fb865f1ae1005e1aa8ce4800b04cc00b80052cfe41d2002c005002e04ccb748019007200d42c440398266005c30080052c5e0e0c3a080191e460eac13e900923490016aa283830e82005c099872300320374002805519ee3c8c44a80d307560fdc5a2827d02a624cc7864005800a005a017d7990ef9005e01786972c7202d400c87411fca0e0c7f480390796480cc5c813b1496298c00f801713ce02a4a4e80ad0d0a1ae201cc02f007202d45319545003233dc0e0874107063c8c224858b1fca050c3a48395146a0eac09d855305ae013c8308ffd217609fc2008f648073631401c402f800e22fc3c696390db21a9c45c8a6d318a3fa40a180b511ba018c017822080c723741068883143a522c7c38b1f038e2544642403981962eb409d402f87063c9408d80e5003f00bc00f80392a460a24a87404f8286452c83090812d5a44540888b1f159e0a94752929c803355142dd80c10e9204cc0a1804f0b0228d400c9196809f0e0c09995450b8216fc2dd804f01821d2446e89a92a16279c1d580db01d237442a9842c809f013c060874900c641ec2a94063809e04ec031807502863ff203ac04f00ea04c445080f914c501d60278063289a030403a8a4120b22ebc1b283610ffa2c04b15818c80eb013c031944d0e4603042b080e713fa2b3cb338b1f0cc25b4409780750e8206ca03ac09d160204b463e406381821d2483d82d6809f58bc433857f2dd2013caca9470809f013c1f78e18809f135c785402d8d361c8c3b3802d0d363f6c031947705ce01d4a179513122e013c5318379203501d6031947705ce035c78740638e7647642a59477005a1a6c03189e9142e54fcbdc83f3043d018e39d91d9005a1a6c7ed94772456018c391942f283a482c0ac8335295e616437980750c023c2c4a68147182a5cdc7d340958352237c4848b5880eb1a1460a402d8c021a8c313808d1b162284045872304da247c0c380750e7651fc8ec81f707260794a3b98e5029a025401680d3011223941148943028905363918b870299061e351804f26c9))) (q (ReplayFast.packedGroup 6 0x3732020c01d004e15940208e370dd238e2020c02f003a009c2b28043008218bc47998e08087389c3748e2c804f010c0138dc3048e3872013c24d004d010e00b8dc71c3e090c719402f803a005c391872117e237347258e691c72091c2b286e71ce6010c3428e65005e1c8c110929b04da379c789928f1275010e390872317e2005c7258247170a1d8c39287611c82010c9a7803f188a1b4a021c0171c9600be0878e2c803b005c39187210ec208ac00e8bf129f637347258e69005e010c7168291049a085c5c68b8b17121b9c1574043802e1c8c3b081f9008500be391826d044200ba00ec01d1b9a00740328051011e1c843918025044218bcba886a71cd2398c0598e2d08e600e4093824d0082020c224940d1ec255ea032c08f003a1c8c3258dcd1cd239cc03286e70aca093472c8e2d00f2078418a83191cbe379c72e809f1c1d014600e8dcd003a0144731409f88a206ac0b44051811e007431780170ec239a42138079052e38b46ef804100a2399497d92d4811f007400b8e4a810306ac07a401d8e421c8ca488143003901e60308b4a80e3050c6d740698e461c3438587210c9e2fc2028c24d05e900761b1801c809b005c12582491b8d011e39180c08087400c110402f9c8209cc7164017acb21c8400b9297009a00ba00bc047005e010c391870d0ec2005c72c987701ca020478a8be8802f011c01780430e42005c385871106720e740a18e1b00a2383c19a80d325ce2b3c0408f4680a31c8419c839d1cba005c3b187230ec20c640ac80711c720084b1a86d3055247147168dcd01e219fa023c725005e00e400b87630ec21c3c0348047009a0e740a180071c3622fc3f8813b0da601440dc81c11c2615d473881890bde0252028c2c30e161c44707833501a606041158255030501360a18e58808f038406f870b0e220132017c70b0e2200bc06f80e100d2011c026c3a3074241a419740478e421c8c392804705ba088410b8f62808f00bc02380690e42023c02180eb009a01441d481bf014901363928069002e0e74026813b0e461c8439286dd011e524409780171bda37a40b189791bfe4c248cd83750aa601e40558df91bfa1144074404d8e421c8c39286dd011e524409787630e161c3c18c81b903823eac2ba8a93027600746f5817119e9011e39087630e4a1d8409d8bcf0da500be3908043002e1d8c3918047042e0b7401780e505e201347f4808117e2037473880db0bde256a040c043002e1d8c3908725082a5d440be8d58809b0b74390808f002e1d8c391870b0e221c943b083a307423964a4886dd025e078caac832e808f1c8404780430ec61c8c3928761008e0b7401782f1009a0e8c72c8e2129221b74b1a809e809b00bc390808f002e1d8c392804d0a4617cc3f3404d808e0b74390808f0086005c391872501ca0204b1a9349296605640268bcf0159020600b87630e461c843928e2d1c522fc42a9841502fa5d42023c0430e42005c3b187230e4a088407580811baa0e8c48b8bf5117a05f42a98e2880871c8400b87630e461c9406680d1020a041c0808bf501de0b9c17080470086023c10b8e151b8602bc0b380711bdd010e39087630e461d84093846d01f2010c5fc87630ec2373470d8e6d02ce058436980bb1c1d03e60a18e2c81df041c08280cd0e42005c39183391cb203bc04781830cd62f32077c7210672385c73b8167014a01c465e401d8e461c8400e40eb8e461c34385872113925e6c17680b300062fc2074c7230e4218da06ec70d0ec20cf206dc70d0e161c4438784432039033e419812a808f1c8ca8589e70441005e02380170e1a5422057c7230e4a059c0b08de9188a3822052c0a51c15011e1158047072a13941618721015e0e741d18319019e397470d8e0f0342034c047809d0306053c00387c5117e1f743f8825506c63aaa069c7630ec205840ad8dcd23861b4a067c0af0632011c1d187230e42050c04780cf05ba088410b8e151c1205840ad8dc3238637ba067c721008e02bc0a183190746005c27287230e1a105cbdd95e3091e033c1109495042e38546e18e091c4e329c71240cf8e421c8c0a194910112011c38889e721e60d5454940af8ec61c8c39087250ec239640a1808105ba524436e808f025e04ec0f140818e461c841108080815b36f40b08dec813f52cc09781e2808f011c034cff11b65013639087251c1e3b846f440478e161c44390804705660ac4c1b4047808e0b74c3891db30f64fa439182210ec61c8419c8e771baa385c4e780cf0085011e6cd80170e461c840128cff2c3209b431784e50e421c9420b83391cee3adc70b8e531ca211cc91c8ca70812393c705882b02aa1e84c209403197900be386876130ed005e05687230e422fc40578e590746386c1ce8e5d03421c8400b834d015a1c343b080b304da0b6c01780e13172172c0268d431ce653ec79580db1c72379c71680690c76011c0758e630782027c35586b31b75027e15680e109ca4b04095844910ea111c2aa85bd118e39c2017c0af002e02cc16d826d1cb20e8c70d839d1cba068405696590ec61c3438587110ec2279c237802f009a26246c194fb1e56036c71c8de71c5a01a4154804701d606140858e130f42062c04f40b38e461c842b340af815a1c8c3908bf1097d02966e481611c2d005e05680b30e42005c408814a802f) (q (ReplayFast.packedGroup 6 0x2ec400388b9109a02ec35290df0095007e0328ace8013161421f8fb48003002400080bb007203fc00f96828023007407f800711722194008801f81660d9c4d09656802332a40b28020800300bc00480bb0c22007c0009656801302ec01380f3000a1a940d280b5000e02f402b84550012293c3038011003a01b44ce9666817b02ec01380f3000e22dc8ba86a505c605cc4ce801d161203cc00280071172213464d8e5b21bd00865898c671d1a32a2000c057000e22fc3c688b91106050c05d826505fa5da4b7f834f014e336c4998f3322e200840008ef50bea185c106933105865b0418e96828167001c45b91750286357c8fc969f0d4e02ca05dc1332e39012e025801c816f311446e40b382f60072057d7691e1102b61ad8b6481572f0c5b2401b803620aa052d809012100060008f88813f00045dd409580023932049c001101d01be000806e811f00049e1408780025cda041c0012f950206000945480f30004bed407180024552034c0012365019e000871e80cb3e5c58c812f15f90186000871918010176000876680a304d404a404d817a595a025c00123c1011eb3f80a701cd010e1b781d1102e0422020d4cb2fcd00ee2928592805f00049cc40278002460200ec02f004e0072017c3552db9009e0138b07016a5ac2013c36306be02d4637401d963a0d8c62d40178cc23622006c0010d4a1d9c2c28ac8800300742918001002e1d8c39187210e4a1d84387802f02761bdc00684e50fea0c245f886d2801b1d84006930f0ec6009c392813b08da000400b86f7003a1c8c3908bf51766040c08a81cb004a10f45e7402f8ec61c9409d8001002e1d8437a87230e4200bc5f88e731c9639a436986e7026100be006872502764c3c00080170ec21bd400e87230e1a1c2c39097bb0ca22ecc09281150632388414b909c804f00742918001001a005c3b187230e421c943b0841d0dea5d445f88e731c9639a43738ec3010d007600080170ec21bd40138001002e00747378e491cda1b940178027003a39b4000800d0e461c343858721024a1a4200ec00d0e461c343b08421007648cc00e8220807700342108001008200ec73940418002003420f80688077003400b8e4b1cd21b9c9148e2d1cbe39a400b8e4b0ec61d8423682971bce114413c8c26804f000400b87610dea009c3908e6d0e462fc40008e6f002e392473686e5001a1c343858651024a00be714824f0ac9009e0138001002e1c8c3908761005e1bd4ba8803b0ba617a45f88001002e39cc7078e4b1cd2398c70d8067033e0a8453580fb08e600fe424812a807700bc0009751001a009c00b87610dea108439087250aa6139401d8103036e07a40238e731c1e392c7348e631cbe396403382a101f611cc798839f105a020472e403b80025d4400b87610dea1c8c3908bf10002005c7398e0f1c9639a47318e5f1c360a8423b806701f63cc40cf80ce805f107c0064027804e00bc00080170ec21bdc00687230e42107c731975117e100be0138001002e1d8437b870b0ef21d8c38687110e1e39bc7248e0d0a3617b47358e671cc20a842418067035a012c37388730f8640748a8862f0d6d009e00083fd2bc65d440138e6f1c1a39ac73684ef0c620242013c3fd2bc61c843928553001a0ff40009751002e1d8437b87630e461c8439285ef02064c349408bf103961b4c84e8e2c8003003439187610002014c11093ff003b07ec1494001803a00043908725179d0076392813b0ec2005c013829700021c8c39080ca80030004006801d0206005c3b187230e421d840e5930f06ea0ce4236843c803b1c9401c86a7003a162c01781431c02396a017c725027600ba013d30f00190076754801d0ec61d8401387210e4a3b8462e80452cf203ca017c7630ec2009e0a186d2803b1d8c2f74001801a005c72180011cb2007420f900f1ca61ba472c80171c860034391870d0e161c845f885650caa093c0928e20803b395472c800d002e1c8c39087250e1e0b5c272809322ae044c3fa900f016d000672c80171c86394c00e85d3001a1c8c39086e9004e107c2108e511c9e3b0400081251c42184c0384027802e390c72986e90112007400687630be617b40818117057e00041248564801b003400ec017201d003600e8017005e18bc0068041004e371c71d8e33170a490491b8793002e1c8c39293d300fe387c01d803f2c6a04f46f9402780820034017862f003a005c3918761004e0884b1a826d2006008c0f68043170a014471b829d31be498491b87ff0f260b541ca804c80a3005c5c287610e46088480181ed004609b4b1a85650c5e1d8c39286e900a20e5402e807f007e04f4369405d8f261e6c91b880331be0b5414d8e3080a31c843b080170e46088480181ed004658d4317804d0f2648dcc6f833900010136392807f007e04f465e40438082010c2b24041803a013402e8040809b005c00e804c801b007400b800d00a20136719804d1c950146006801d00a2017612982471c710146006801d008337140268dcc801b010494d81fb27fe018402e803b0e460884136801d002e1594006819d0086014471b8de3053a01fc062879b10065742028c6e91cbe102c3ca87a127ba379a006c0171c8e371c6ed8e45001a102a020c017004e387c00e8e331b8e2e14017862f03cd009e00e80270aca0104021cdcb0dd2) (ReplayFast.packedGroup 6 0x2c7c165800f000e0d5445b917506c6002450397c91635008600b88dd041a0004007800d0d3200240118039005600840128007117e1e341aa8b1f01b20d8c2988729121e2c5c59281eb032220f2012c00d0d3200240008039005605e2010c00d0d32002400080390056599a00bc0010c0259fc007800d0d3200246a4899d07d6063c01c91d1003a005c0038355163e0364036858f19ca5b4c6734017abc20006000801196da02d450e400f801a000400388b91182213443e803900222c2c00b8057004223740128ca1006a1d1c64980b7005212c404a806901e6089429880591926320c585809d1692178c4f78451001d00a6006801100022c2c0128ca1006a324c0048cc10e560074b4a809c804b0004008800d002e015c5858039198e009400e8007118221f404a800101e63d84a2f86a7285a3e7a010c001198e26140108ca1004a007405381731f39009600388b910ca00042cc86c323ca0d9c0b8855c804300046638985006a2da4649802f004a007200bc0010072004466380091982003400b836713422872008c00d00121d24b3f8121002222841b8814b2c5e086c0108c4f00c23c341e5802915de001c45b9175117e1e340a18a4f2d721aa42c58951155a151c079402980220dc401c8b7a804300441b8803916f60084008800d0d3200e445083710052027c07980090e92052c00388c110fa22dc8ba8f730b225f242959643190900a600388b722ea22e4432801d16f605447b940218e92003400888a102960dc43008039000e22e443286990012267475a8027003a21c4079802100da5b4c64a4011801a0484b3f80390052022c6c58f0b2c5e595c03d804701920042014c039001a1a64004802b2cad009601980f2801b00045ad800d0a060094b8e967f11fe3c5460a8ed306f2298a012cd510a06003604b8025001a2894370800900025d0c5ad95e12da618040798eb5006d00960068a250dc200240008af306c20d8caf0860115ea2bc475a80372da50036370811d0019002600482fd0051002601e804900123774006c749087a0092004cddd133a00e434b8049001a181c3a28067000e22dc8ba88bf0f1a050c01e802300021d240288009009e1a9c025803f1d01013e30394a9223e239c25d811f0246013c03a403f8b1601442c285d3007a00e4000860700c60124006874500ce001c45f878d0286008c0258d5f06ce00fc6ba8599003a11048e8857707da05248ac823a807f357c0d78449000e22fc3c6814300025edc4b38c350dda1bac2cd82d3053e00fa028c03d00720004024800d000e22dc8ba88bf0f1a050c303802300a22554353804b1d0241b4bdb9001187901464ce803900920034303874500ce127400388b910ca00f40008749003a239c59f85590ab610bc0b782bb009f5c7c012404b98925f346d840498092013c30387450052019c924832700e66192024c699001a181c3a28067093a001c01e80010092012c01c8ae100aa0144039805d163d01ce1938265010d0176006803d000201742c88cec80bb00e401e800119f10146024803d000e181c3a28067093a003434c804b00720004570805500a215c4000945914390146460887d116e45d4000805080ab230443e88b722ea22e44328001003a2cfc2ac842f00a33c1c9fd86a71d02367469a96431b61012e303874500ce000481b84ad0c9a2872024c00d007a000446d86070e8a019c24e80070092029c50e4049800200e45b88699003a2cfcb5d8050801b0124025860701021d14033849d0019014601c88b722ea22e4432800116e22d5c58f400d8c0e1a5c00e8039000e22dc8ba88b910ca00f40008b7116ae0032027c6070e8a460c033404b807a00045ad40498c0e020404180490c9a00a601e80288093181c040874500ce00f43038749087a0094783808530c900f6b3f86950232015201bc58f003900a60008a1c804700a40118acb008e00a456580230c02492404d8326806714c48f788c110fa22e4432884d16a1008e09c802280530004206402383622e4a000c0bb000200f40118719095a12ac0198005000e22e40008865007a008c255801d095212b438c849d01761a643268df1163e39fc16580208047012c01480071172220c0a1803d000202ec308820d1352185c30e85f5079a008c112886700671934b2b40298176000401e8127009e050c00388b91106083430e83cd000a548405a80230c2e1c0c43280350c22012458f857f003a01447b9802900e5008e0118033182600da024c049024d013e027800100ba0d541b180b5162d0176000804f160202d4576404f809e000401e80bb006a01740bf8d0280bb02ec34c803d279202ec34c803d19b60bf44d0945906ce24fc0b7801d0ee250a4590403d8002050c00388b911060194051803d00ba02cc027c001009d02ce05d8699000e22dc8ba88b91106050c00089a104ca0d9c3b788a711b9017601c803d000202cc1af8b40807b02f403280071172050c00080b5007a2c5c1b18c54807b02d405d8699110618548558b1f041a00f402e40bd80ca001c45c88830286000405e80a3814642aa05ec00106aa0d64580403f807e1252059c03900ca050c0008d0911c629f2032d667016a2cb2025c8dd0003267405d80270002012c1aa835b1a9602d400f404b8002001c45c8143129e085456b8001000e22e40a1894f042a)))) (q (q (ReplayFast.packedGroup 6 0x1ce01f8a6e80e300fc53b406f807e283a036c03f14f101a601f8a7480bf00fc53e4059807e31d2029c03f18ed00f601f8b94807700fc639402f807e31ea00ac03f1a49004e01f82ea801b00fc5fb400b807e347a004c03f1a55001e01f8d228007011409d80011fee00240018007319a00b4024800d1d1e0944005400d800200fc0018ff70012001cc66804900a63f44c38922b005a022408292e71f8e0914005c2211f71001e01f80031fee0bac7e880531701000e000803f000e60240f2803f00023fdc0018fd100a6060c003980913c63e8a001c001001a001cc0487370076002c7fb8089000606ec7d1803f0332276a006c001000e60240064007807e00ec0048ff7000e01240298fd11b66000401f80150016004c272804d005e173a003c001007e00ec01e800b1fee022439a8cdb00b23f4400181a70376586402f800680b300fc7fb8053175500f600080150016002400984e51fee01340e080691fd6013c2e7873520de0c6418b8cc500de3f1c7f1877b1f1a18d401e86831fa23f340299262807b000401f81a72c3233fc7478da7125e092c56d40158016002400984e51fee013401e804900b2014c7fc8fd1000600540348feb0c6236dc3348dac80d3023c20c401580023fdc004803d0092014c7e880031fea004c7bb801509d23fcc2a8841f00d2017e05f81de807b000400984e5009a59c401e830f03ba005202cc00b00123fdc02485cb00a63f4201ec001062e59c2005c03f000200240098ff7009a36ac7e8805300160124247848d2ce20c5c00a403b8002603cc66800d801200fc0f28b3d1f45002601f800100261394022804d0ed2019424f8009005a013c77f91d90a46131c42688792f0a2c7c01d82fd0d3e01c437d86f305ca00f40da834906963eac006895f04c2345c0dc98b1002900f601f800100120114016804f0026013477f91d90a46019424f84c7109a21e4bc2803b0d3e1bec1728b1f1fee022418b8389007e004c25b869f00be1bcc2468014807708843658fb88013000401f804d001200be77f9726804300fc1ad8960801300fc022803b00263fdc0048ff50b2200847e8800315ae2b243348136804300fc00980091fea1644022803b1fee014c0864009807e1da40228065002613947fb802f20760bc47e880530aca1b94004897c802700043ab803f008a004c056803a802700043ab80011fee00f40298fd10006004c7fa80590162008432f8d7880b300fc0368b6500a63f4402c8fa303a635b46b98669319a35ba036ca9f154e19a4c668aa280b300fc3434013807e00040228059319a1d5c5b2801300e60122009c03f000201643ab8b65319a011403680130aa235cc039c35b0075004e0008ff700b21d5c016858b008a3fcc9a0816b0026197c048406d807e00042e9875703ca00fc8848fa280b3000401f858b1fee00f40298fd1000601642e980691f46175c7f9854b16ca074c54f8669154501a601f80531b4e3f4202cc03f0002016432f86690042367c6b78737082e152c21596cf22e6195202cc001007e01642a4854b1b32198c6cb8d8d2f7e0ad4b0c40599ada35d4331802080a70924129824f1f8e3a3c0928fb8807b00043ab803f0155008600085490149000e000802d0005002e16186f903b23fe2003c03f2c32366c05f8182800700fc000800b0bfe1cdc31786111fee022402682eb1b561a8cc618a2d000605dc07b808d00b249546cd8e8f1f9a2efc0038fc7062a27ec04980bf159d001e12581f3007a001a005c001007e002c7478ff7009a0bac6d587570d46373c4f487550aa23f1c6d3824b1f46060c74e831700422eaa005c03f020a0bac6d583750d46002c8d2862d0e361c4c02980792d3100ee0328001013a00ec09d80550a6601b40e291450a9601a2036c03f00aa027409d806700da2d940548afe80db00fc01a809d0a660db41b5806d00d2115c35386f30d3e5c72034c03f013a174c58281e500d101b604e8533288e21ec42a8879109a074c4e1803f0a66174c3b487310b22115c75f84f1079a0ff4213930f00da00bcb0c8073216a3cfc84980ed03ad01ce01f8f7480db00fc85991611ebe369c0eb80ed2249015e2a580008077013418b803f00020d9c09d80550ba60134032803b013a06f40348aff14d2015c2a58b0480d307340968fa280cf1d5c0004063800214cc3ab8c8c80c300fc000854b16c9017601f81e480b3000413e8031005a584202bd01900ae42c2018c03f0061015e0af81631f45015602780f280a35c9c000404fb01e0002026d47f0001012e01f9682809300fc54c4047807e2caa022c9a3000100feadd8000807b224c44c92370f3a08cc05c807e807304ec7d240378a5a14a402240359b020002019d341000100be06f91f4803b1c6451684b9003900ae258801c80531a54015400381be000a012c0d71e29008e73d80fc80433d1c48240178a5201f2001c0d50005002629284568003002400040058bfe1d140024009816a0022007c13b03ca218c5a48fa4801b1b24379400180022c42004c0011fb9001e0008672800b0bf403340018002003400b967f000a22840264005801a1a6400480012cfe00140ba80390056003c5bd96650e52027c5064005802e0004007800d0d3200240108035000e22e4432802301ce00ac00e800506b60d8c5998165165d008e7c38099001e) (q (ReplayFast.packedGroup 5 0x14cc00780671609003e42b815b2909001602281291481000e01f800500060264015801700022684014802106ce083400789bf0145003e5d08cc1115200ea002c003005600fc00b8001000a00a46634005800a174c0008049013219a400b802f03a601740214005802e0152001c0450002005c053801f007203cc0e9800300922e648f5853300622e6a001c0450002005c04c8039014e03cc0e9801f008619a400280032d9a324c663813f1942015c0074005808a03cc01b80628007026400f8017000200ac01f80a701e600e40e980430cd2007400284910005007602280771925001673d8c8b1906348400e80048087011409d8fa8807f005c000809100a203cc01c81d3006a015c01f8f8123d65a2a01fc045202900e600b809100a20004017804501e60194299813b00f6017405d80a900c23e92018c057007100ae00b800101220144033802b02520032015d77b008a03cc0e98baf23d6029200bc04f013201141aa809f06b601940158067010602fc3988591109e1ac4357948d002e0684021402b8002012a010c69904ca02ba00cc6a728a6008400c86a90d4e00fc19b86950c0258bc1a98209253600c40468c63248a087a010c6a90aca00ac32f8020805700643548f8a8043013c00c8a590d520064022835d0d4e00fc04e8c07192e074c299802118160d9c1b498b718c50086048858b0b22163c652805700564594010851a807f0d6c00cc6a90d4e002ca29856480171aa4353809100a20064049800b00da015c045808300ca02a403c401980a200b402280672fea024c03280830a4600fc02680190142561a00cc03b003201fa026c02d00ca1cbc038809d00e617dc32f91c7060e02f201fc07501e601a404085f70cbe038a010c3170099007e047805100b9004e0008e5b003e04b41b4803e8003025c0458001004202d4c66801300ba04ec09480b914823ea47cc80c1049e3e4a05accdb016903067d490411f3204941248f9481570d6c05540bf86b6020ca478064817b17dc041806900ca127c38488af07a25d7c34e807280df02741ad806e804300846a2803c81631a7c565403f807e030a007c03f001d00060588000815f00fc057402d805a000205dc03f018d02e601f81a2816f00fc6a540b5807e595a059c03f17a502b601f897c815700fcb5040a7b0120002052c03f2f5d028e01f8b72813f00fc599409b807e5aba04cc03f2d09025e8378000812b15440004093a3b20002048c73b0001023e39b80008117153c0004089807e3422043c03f1a39021601f8b36810700fc5b24081807e341203fc03f18d101f601f8d0680f700fc57f4079807e2ce203ac03f1a35) (ReplayFast.packedGroup 4 0x22244458851101a0c341ad87070e020bec26583cf07a6004c48d8007004e0222008c21500220722009c8cd111e00643b6863d0c7e11fc035822d0036100a008c8891116214440688c8801700140c1812f0122000cc6680490032019c0288045000a000cc668049017e02b2002c00f000a000c5d098cd0092002c5d18019009e01140028003319a01240338b9b173203cc2f081828017001400198cd0092019c5cd80a7006603cc0c180b100150016002800d800600b4008400580060114009800d00ce3774002804f013a03ccba4835d180a2ff400c85e080270034c668a24801b013c04e80f30d3e019c00280910126003400589c2801b011404880930a46019c6ee98cd193632a466685f70cbe35c4645965305ca00940118b7a8017011400281d30a461644baf85df109a21dc8ba8f6d0d4e5fd403297e7008d00160028ddd0005001601e800f0076001400680592c6e22048ba801300a66334033802f0106002c7b68054802700f402c8005001a003c01d8885000200ba002c001000a003e0168002800b00ec0178035008a019404a80570006027407980830d3e5d7c2f0884d0d4e5f9cbfa807e8007000c04e836300de000e0228005000604bc0324005808a003c1b3800300ca00144d08012801f01140008003009e03cc72d8065025a))) (q (ReplayFast.packedGroup 2 0x141b180848017000c0038ddd0029001e006804500ca001405580050016001c000865f042a253c2fb81c9110222244458851101a0c341ad870709960f3c1e9805f119a223c39780190eda18f40088013093e521a008c2fb09461e1a003c00500160724002800b0002004429485330cbe08544a7805b0bee) (q (ReplayFast.packedGroup 1 0x1a9c05b809b017e027a003c00701450006001804500ce020c005800d0002019400380110d3e377403e808700820022008cddd000e02ca006c0a7000e) (ReplayFast.packedGroup 0 0x3c002835b000a00040038003008a6334bfa8067014e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40446 : (runProg 6 (evenMask 217) (s40446,get4 s40446 0) p40446).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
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
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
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
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h76 h78 h84 h90 h91 h100 h104 h116 h117 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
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
  have good : Claims4 f s40446 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3548,Z7177,(R u1 Z3 1)⟩,⟨(R u65 Z849 65),Z4724,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1782,(R Z5201 u90 90),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6158,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z165 u36 36),Z3775,(R Z7393 u116 116),(R Z165 u36 36)⟩,⟨Z1106,(R Z4852 u76 76),Z1106,Z1106⟩,⟨(R u7 Z1996 7),(R Z5365 u90 90),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u117 Z2757 117),Z6732,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4046 u76 76),(R Z7594 u28 28),(R u71 Z363 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z4941 u78 78) u90 90),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2222,Z5584,Z2222,Z2222⟩,⟨(R u57 Z2941 57),Z6887,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4286 u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u91 Z1585 91),(R Z5060 u84 84),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u126 Z2382 126),Z5815,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨(R Z3263 u125 125),Z7055,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3633,Z7201,(R u65 Z21 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4750 u76 76) u78 78),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u100 Z1859 100),Z5244,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2596,(R Z6362 u28 28),Z2596,Z2596⟩⟩,⟨⟨Z269,Z3824,Z7458,Z269⟩,⟨(R u7 Z1139 7),(R Z4871 u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u57 Z2089 57),(R Z5384 u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z2815 126),Z6761,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4086 u78 78),Z7719,(R u65 Z430 65)⟩,⟨(R u91 Z1379 91),(R Z4973 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2241,Z5636,Z2241,Z2241⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6908,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4394,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,(R (R Z5082 u84 84) u90 90),Z1640,Z1640⟩,⟨Z2425,Z5846,Z2425,Z2425⟩,⟨Z3373,Z7076,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3690,(R Z7253 u28 28),(R u1 Z38 1)⟩,⟨Z971,(R Z4774 u76 76),Z971,Z971⟩,⟨(R u117 Z1905 117),Z5296,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2651,(R Z6486 u116 116),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z314 7),Z3863,(R Z7491 u28 28),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R Z4896 u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2145,(R Z5403 u90 90),Z2145,Z2145⟩,⟨(R u117 Z2853 117),(R Z6796 u28 28),(R u117 Z2853 117),(R u117 Z2853 117)⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R Z4161 u84 84),(R (R Z7766 u28 28) u116 116),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1484,(R Z5011 u78 78),Z1484,Z1484⟩,⟨Z2269,Z5758,Z2269,Z2269⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6942,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4466,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),(R Z5125 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2443,Z5970,Z2443,Z2443⟩,⟨Z3422,Z7095,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3732,(R Z7288 u116 116),(R u65 Z71 65)⟩,⟨Z1054,(R (R Z4797 u76 76) u90 90),Z1054,Z1054⟩,⟨Z1969,(R Z5335 u90 90),Z1969,Z1969⟩,⟨Z2671,Z6638,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z3980 u76 76) u84 84),(R Z7558 u104 104),(R u71 Z331 71)⟩,⟨Z1222,(R (R Z4920 u78 78) u84 84),Z1222,Z1222⟩,⟨Z2187,Z5542,Z2187,Z2187⟩,⟨Z2878,Z6830,Z2878,Z2878⟩⟩,⟨⟨Z551,(R Z4192 u90 90),(R (R Z7846 u104 104) u116 116),Z551⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5036 u78 78),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2323,Z5786,Z2323,Z2323⟩,⟨(R u126 Z3204 126),(R (R Z7029 u104 104) u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z805 u76 76) u78 78),Z4640,(R (R Z805 u76 76) u78 78),(R (R Z805 u76 76) u78 78)⟩,⟨(R u100 Z1741 100),(R Z5171 u84 84),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2479 u64 64),Z6078,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3475,(R Z7136 u28 28),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3568,Z7184,(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R Z4734 u76 76) u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1790 u36 36),(R Z5206 u90 90),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u121 Z2547 121),Z6178,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z194,Z3782,Z7410,Z194⟩,⟨Z1115,(R Z4857 u76 76),Z1115,Z1115⟩,⟨(R u71 Z2019 71),(R Z5371 u90 90),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u117 Z2766 117) u125 125),Z6737,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4058 u78 78) u90 90),Z7627,(R Z386 u104 104)⟩,⟨Z1296,(R (R Z4945 u78 78) u90 90),Z1296,Z1296⟩,⟨Z2226,Z5607,Z2226,Z2226⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6891 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z653,(R Z4295 u90 90),Z653,Z653⟩,⟨(R u91 Z1590 91),(R Z5067 u84 84),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2396 u78 78),Z5820,(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3326,Z7061,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3642,(R Z7213 u116 116),(R u65 Z26 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4755 u76 76) u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R u100 Z1868 100) u116 116),Z5266,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R Z2610 u116 116),Z6386,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z289,Z3829,Z7471,Z289⟩,⟨(R u7 Z1146 7),(R Z4876 u76 76),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2112 121),(R Z5389 u90 90),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2830,Z6772,Z2830,Z2830⟩⟩,⟨⟨Z443,(R Z4114 u78 78),Z7727,Z443⟩,⟨(R u91 Z1386 91),(R Z4978 u78 78),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2246,Z5645,Z2246,Z2246⟩,⟨(R u57 Z3019 57),Z6919,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4404,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5087 u84 84) u90 90),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2429,Z5854,Z2429,Z2429⟩,⟨Z3380,(R Z7080 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3696,Z7259,(R u1 Z42 1)⟩,⟨Z977,(R Z4781 u76 76),Z977,Z977⟩,⟨Z1924,Z5302,Z1924,Z1924⟩,⟨Z2657,Z6518,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z318 71),Z3880,Z7501,(R u71 Z318 71)⟩,⟨Z1187,(R Z4903 u76 76),Z1187,Z1187⟩,⟨(R Z2160 u58 58),(R Z5409 u90 90),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2857,Z6805,Z2857,Z2857⟩⟩,⟨⟨(R Z514 u27 27),(R Z4168 u84 84),Z7791,(R Z514 u27 27)⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5015 u78 78),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2274,Z5767,Z2274,Z2274⟩,⟨Z3071,Z6958,Z3071,Z3071⟩⟩,⟨⟨Z769,Z4568,Z769,Z769⟩,⟨(R u65 Z1704 65),(R Z5147 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2449,(R Z5990 u28 28),Z2449,Z2449⟩,⟨Z3428,Z7103,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3750,Z7295,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u117 Z1067 117),(R Z4817 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1974 u104 104),(R Z5341 u90 90),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2679,(R (R Z6682 u104 104) u116 116),Z2679,Z2679⟩⟩,⟨⟨(R u7 Z335 7),(R Z3996 u76 76),Z7565,(R u7 Z335 7)⟩,⟨(R Z1229 u84 84),(R Z4926 u78 78),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2196,Z5550,Z2196,Z2196⟩,⟨Z2897,(R Z6841 u28 28),Z2897,Z2897⟩⟩,⟨⟨Z559,Z4230,Z559,Z559⟩,⟨Z1557,(R Z5041 u78 78),Z1557,Z1557⟩,⟨Z2330,Z5794,Z2330,Z2330⟩,⟨Z3211,Z7038,Z3211,Z3211⟩⟩,⟨⟨(R Z809 u76 76),Z4654,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u100 Z1749 100),(R Z5180 u84 84),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2487,Z6102,Z2487,Z2487⟩,⟨Z3501,Z7152,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3608,(R Z7192 u28 28),(R u1 Z13 1)⟩,⟨Z875,(R (R Z4741 u76 76) u78 78),Z875,Z875⟩,⟨(R u100 Z1794 100),Z5227,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2560,(R Z6254 u28 28),Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3789,(R Z7429 u104 104),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1124 u94 94),(R Z4862 u76 76),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2044,(R Z5375 u90 90),Z2044,Z2044⟩,⟨(R (R u117 Z2771 117) u125 125),Z6744,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4066 u78 78),(R (R Z7650 u28 28) u116 116),(R u1 Z398 1)⟩,⟨(R u91 Z1369 91),(R (R Z4950 u78 78) u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2233,Z5617,Z2233,Z2233⟩,⟨(R u121 Z2953 121),Z6895,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u30 Z660 30),(R Z4310 u90 90),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u91 Z1598 91),(R Z5072 u84 84),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2407,Z5831,Z2407,Z2407⟩,⟨Z3341,(R Z7066 u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3649,(R Z7236 u116 116),(R u65 Z30 65)⟩,⟨(R Z938 u27 27),(R (R Z4761 u76 76) u84 84),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1893,Z5274,Z1893,Z1893⟩,⟨Z2619,Z6402,Z2619,Z2619⟩⟩,⟨⟨Z296,Z3837,(R Z7479 u104 104),Z296⟩,⟨(R u71 Z1161 71),(R Z4884 u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2121 121),(R Z5394 u90 90),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2834,Z6786,Z2834,Z2834⟩⟩,⟨⟨Z459,(R (R Z4126 u84 84) u90 90),(R Z7751 u28 28),Z459⟩,⟨(R u91 Z1391 91),(R Z4983 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2254,Z5717,Z2254,Z2254⟩,⟨(R u57 Z3030 57),Z6925,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z733 71),Z4418,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),(R Z5110 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2433,Z5861,Z2433,Z2433⟩,⟨Z3386,Z7086,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3713,(R Z7263 u116 116),(R u65 Z63 65)⟩,⟨Z986,(R (R Z4786 u76 76) u90 90),Z986,Z986⟩,⟨Z1937,Z5310,Z1937,Z1937⟩,⟨(R Z2661 u116 116),(R Z6542 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3884,Z7516,(R u71 Z322 71)⟩,⟨Z1200,(R (R Z4908 u78 78) u84 84),Z1200,Z1200⟩,⟨Z2166,(R Z5416 u90 90),Z2166,Z2166⟩,⟨(R u117 Z2862 117),Z6809,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4179 u84 84),Z7827,(R Z519 u27 27)⟩,⟨(R Z1499 u125 125),(R Z5020 u78 78),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u100 Z2285 100),Z5772,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6988,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z776,Z4586,Z776,Z776⟩,⟨Z1729,(R Z5152 u84 84),Z1729,Z1729⟩,⟨Z2453,Z6038,Z2453,Z2453⟩,⟨Z3445,(R Z7123 u104 104),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3755,(R Z7302 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R Z4828 u76 76),Z1079,Z1079⟩,⟨(R u7 Z1981 7),(R Z5345 u90 90),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R Z2689 u36 36),(R Z6702 u116 116),(R Z2689 u36 36),(R Z2689 u36 36)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4012 u76 76),Z7585,(R u7 Z339 7)⟩,⟨(R Z1233 u84 84),(R Z4930 u78 78),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2210,Z5561,Z2210,Z2210⟩,⟨Z2908,Z6849,Z2908,Z2908⟩⟩,⟨⟨Z609,(R Z4260 u90 90),Z609,Z609⟩,⟨(R Z1575 u27 27),(R Z5046 u78 78),(R Z1575 u27 27),(R Z1575 u27 27)⟩,⟨Z2339,Z5800,Z2339,Z2339⟩,⟨(R (R Z3234 u61 61) u64 64),Z7042,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z817 1),Z4668,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1753 100),(R Z5185 u84 84),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6118,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3512,(R Z7158 u104 104),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3612,(R Z7197 u104 104),(R u1 Z17 1)⟩,⟨Z887,(R (R Z4745 u76 76) u78 78),Z887,Z887⟩,⟨Z1817,Z5239,Z1817,Z1817⟩,⟨(R Z2584 u58 58),Z6318,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3800,(R Z7449 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R Z4867 u76 76),Z1129,Z1129⟩,⟨(R Z2055 u36 36),(R Z5380 u90 90),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6751,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4071 u78 78),(R Z7713 u104 104),(R u65 Z422 65)⟩,⟨(R u91 Z1375 91),(R Z4969 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2237,Z5629,Z2237,Z2237⟩,⟨(R u121 Z2961 121),(R Z6899 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u30 Z669 30),Z4380,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1614,(R (R Z5078 u84 84) u90 90),Z1614,Z1614⟩,⟨Z2413,Z5840,Z2413,Z2413⟩,⟨Z3355,Z7071,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3665,Z7245,(R u65 Z34 65)⟩,⟨(R Z943 u27 27),(R (R Z4766 u76 76) u84 84),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1899,Z5284,Z1899,Z1899⟩,⟨Z2630,(R Z6442 u116 116),Z2630,Z2630⟩⟩,⟨⟨(R u7 Z305 7),Z3859,Z7483,(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),(R Z4889 u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),(R Z5398 u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z2849 u53 53),(R Z6791 u116 116),(R Z2849 u53 53),(R Z2849 u53 53)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),(R Z4140 u84 84),(R (R Z7759 u28 28) u104 104),(R (R Z488 u76 76) u78 78)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z4988 u78 78),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2264 u36 36),Z5750,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u121 Z3047 121),(R Z6936 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4448,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),(R Z5120 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2438,Z5868,Z2438,Z2438⟩,⟨Z3413,(R Z7090 u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3725,(R Z7281 u116 116),(R u65 Z67 65)⟩,⟨(R Z1046 u53 53),(R (R Z4792 u76 76) u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1957,(R Z5331 u90 90),Z1957,Z1957⟩,⟨Z2665,(R (R Z6562 u28 28) u116 116),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z3974 u76 76) u78 78),(R Z7534 u104 104),(R u71 Z327 71)⟩,⟨Z1207,(R (R Z4915 u78 78) u84 84),Z1207,Z1207⟩,⟨Z2180,Z5516,Z2180,Z2180⟩,⟨(R u117 Z2866 117),(R Z6816 u116 116),(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4186 u84 84),(R Z7832 u116 116),(R Z541 u76 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5028 u78 78),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5777,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7016,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z782,Z4614,Z782,Z782⟩,⟨(R Z1736 u36 36),(R Z5158 u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2463,Z6054,Z2463,Z2463⟩,⟨Z3469,(R (R Z7132 u28 28) u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z158,Z3759,(R Z7322 u28 28),Z158⟩,⟨Z1088,(R Z4835 u76 76),Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R Z5350 u90 90),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u117 Z2749 117),(R Z6721 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4030 u76 76),(R Z7590 u28 28),(R u7 Z343 7)⟩,⟨(R u57 Z1244 57),(R Z4935 u78 78),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2217,Z5576,Z2217,Z2217⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z6883 u116 116),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z625,(R Z4274 u90 90),Z625,Z625⟩,⟨Z1581,(R Z5054 u78 78),Z1581,Z1581⟩,⟨(R Z2346 u125 125),Z5806,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7049,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z4692,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1758,(R Z5197 u90 90),Z1758,Z1758⟩,⟨(R u57 Z2515 57),Z6138,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3524,(R Z7166 u104 104),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,(R Z7178 u28 28),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z4730,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1787 u36 36),(R Z5202 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2541 121),(R Z6162 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z166 u36 36),Z3776,Z7402,(R Z166 u36 36)⟩,⟨Z1108,(R Z4853 u76 76),Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R Z5367 u90 90),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u117 Z2758 117),Z6733,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4050 u78 78) u84 84),(R (R Z7595 u28 28) u116 116),(R u71 Z365 71)⟩,⟨(R u121 Z1279 121),(R (R Z4942 u78 78) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,Z5599,Z2223,Z2223⟩,⟨(R u57 Z2945 57),Z6888,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4290 u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u91 Z1586 91),(R Z5062 u84 84),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u126 Z2386 126),Z5816,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3317,Z7056,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3635,Z7204,(R u65 Z22 65)⟩,⟨(R Z913 u84 84),(R (R Z4751 u76 76) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z5245,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨Z2605,Z6366,Z2605,Z2605⟩⟩,⟨⟨Z270,Z3825,Z7468,Z270⟩,⟨(R u7 Z1141 7),(R Z4873 u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2093 57),(R Z5385 u90 90),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z2816 126),(R Z6762 u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4090 u78 78),(R Z7723 u104 104),(R u65 Z431 65)⟩,⟨(R u91 Z1381 91),(R Z4974 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2242,Z5637,Z2242,Z2242⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6912 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4396,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1649,(R (R Z5083 u84 84) u90 90),Z1649,Z1649⟩,⟨Z2426,Z5850,Z2426,Z2426⟩,⟨Z3375,(R Z7077 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3691,(R Z7254 u28 28),(R u1 Z39 1)⟩,⟨Z973,(R Z4777 u76 76),Z973,Z973⟩,⟨(R u117 Z1911 117),Z5297,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2652,(R Z6494 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z315 7),Z3866,Z7498,(R u7 Z315 7)⟩,⟨Z1182,(R Z4897 u76 76),Z1182,Z1182⟩,⟨Z2151,(R Z5405 u90 90),Z2151,Z2151⟩,⟨(R u117 Z2854 117),Z6797,(R u117 Z2854 117),(R u117 Z2854 117)⟩⟩,⟨⟨Z493,(R Z4162 u84 84),(R Z7777 u104 104),Z493⟩,⟨Z1485,(R Z5012 u78 78),Z1485,Z1485⟩,⟨(R u100 Z2270 100),Z5759,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u121 Z3058 121),Z6943,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z751 71),Z4554,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),(R Z5126 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2444,Z5974,Z2444,Z2444⟩,⟨Z3424,(R Z7097 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R Z7290 u116 116),Z88⟩,⟨(R u117 Z1056 117),(R (R Z4798 u76 76) u90 90),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1971 u104 104),(R Z5337 u90 90),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2673,(R Z6646 u116 116),Z2673,Z2673⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z3986 u76 76) u90 90),(R (R Z7559 u104 104) u116 116),(R u71 Z332 71)⟩,⟨Z1223,(R (R Z4921 u78 78) u90 90),Z1223,Z1223⟩,⟨Z2188,Z5544,Z2188,Z2188⟩,⟨Z2884,Z6832,Z2884,Z2884⟩⟩,⟨⟨Z553,Z4200,(R Z7849 u116 116),Z553⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5037 u78 78),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2325,Z5790,Z2325,Z2325⟩,⟨(R u126 Z3205 126),Z7031,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z806 u76 76) u78 78),Z4644,(R (R Z806 u76 76) u78 78),(R (R Z806 u76 76) u78 78)⟩,⟨Z1743,(R Z5172 u84 84),Z1743,Z1743⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6082 u104 104),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3491,(R Z7140 u104 104),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3569,(R Z7186 u116 116),(R u1 Z9 1)⟩,⟨Z859,(R (R (R Z4735 u76 76) u78 78) u90 90),Z859,Z859⟩,⟨Z1791,(R Z5207 u90 90),Z1791,Z1791⟩,⟨(R u121 Z2548 121),(R Z6194 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3783,(R Z7413 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,(R Z4859 u76 76),Z1118,Z1118⟩,⟨(R u71 Z2021 71),(R Z5372 u90 90),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R u117 Z2767 117) u125 125),(R Z6738 u28 28),(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩⟩,⟨⟨Z387,(R (R Z4059 u78 78) u90 90),(R Z7630 u116 116),Z387⟩,⟨(R u30 Z1305 30),(R (R Z4946 u78 78) u90 90),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2228,Z5610,Z2228,Z2228⟩,⟨(R u121 Z2949 121),Z6892,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z654,(R Z4304 u90 90),Z654,Z654⟩,⟨(R u91 Z1591 91),(R Z5068 u84 84),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2401,Z5821,Z2401,Z2401⟩,⟨Z3328,Z7062,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3644,Z7214,(R u65 Z27 65)⟩,⟨Z917,(R (R Z4758 u76 76) u84 84),Z917,Z917⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z5270,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2611,Z6390,Z2611,Z2611⟩⟩,⟨⟨Z292,Z3830,(R Z7472 u116 116),Z292⟩,⟨(R u7 Z1148 7),(R Z4881 u76 76),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),(R Z5390 u90 90),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2831,Z6779,Z2831,Z2831⟩⟩,⟨⟨Z452,(R Z4116 u78 78),(R Z7732 u116 116),Z452⟩,⟨(R u91 Z1388 91),(R Z4980 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2248,Z5646,Z2248,Z2248⟩,⟨(R u57 Z3020 57),Z6920,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4410,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5102 u84 84),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2430,Z5855,Z2430,Z2430⟩,⟨Z3382,Z7082,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3707,(R Z7260 u104 104),(R u1 Z44 1)⟩,⟨Z980,(R Z4782 u76 76),Z980,Z980⟩,⟨Z1925,Z5304,Z1925,Z1925⟩,⟨Z2658,(R Z6526 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z319 71),Z3881,(R Z7512 u28 28),(R u71 Z319 71)⟩,⟨Z1189,(R (R Z4904 u78 78) u84 84),Z1189,Z1189⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5410 u90 90),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2858,Z6806,Z2858,Z2858⟩⟩,⟨⟨Z515,(R Z4170 u84 84),(R Z7792 u116 116),Z515⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5016 u78 78),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u100 Z2276 100),Z5768,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨Z3079,(R Z6961 u28 28),Z3079,Z3079⟩⟩,⟨⟨Z770,Z4570,Z770,Z770⟩,⟨Z1706,(R Z5148 u84 84),Z1706,Z1706⟩,⟨Z2450,(R Z6010 u104 104),Z2450,Z2450⟩,⟨Z3430,(R Z7108 u28 28),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3752,(R Z7297 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1070,(R Z4819 u76 76),Z1070,Z1070⟩,⟨Z1975,(R Z5342 u90 90),Z1975,Z1975⟩,⟨Z2681,Z6690,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z336 7),(R Z3997 u76 76),(R Z7566 u116 116),(R u7 Z336 7)⟩,⟨(R Z1230 u84 84),(R Z4927 u78 78),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2198,Z5551,Z2198,Z2198⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z6844 u28 28),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z561,Z4248,Z561,Z561⟩,⟨Z1562,(R Z5042 u78 78),Z1562,Z1562⟩,⟨Z2332,Z5795,Z2332,Z2332⟩,⟨Z3231,Z7039,Z3231,Z3231⟩⟩,⟨⟨(R (R Z810 u76 76) u78 78),Z4662,(R (R Z810 u76 76) u78 78),(R (R Z810 u76 76) u78 78)⟩,⟨(R u100 Z1750 100),(R Z5181 u84 84),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2493,Z6106,Z2493,Z2493⟩,⟨Z3503,(R Z7153 u104 104),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3609,Z7193,(R u1 Z14 1)⟩,⟨Z877,(R (R Z4742 u76 76) u78 78),Z877,Z877⟩,⟨(R u100 Z1796 100),Z5233,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2576,(R Z6286 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3793,(R Z7439 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1126 u94 94),(R Z4863 u76 76),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2051 u36 36),(R Z5376 u90 90),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z6745,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4067 u78 78),(R (R Z7680 u104 104) u116 116),(R u65 Z415 65)⟩,⟨(R u91 Z1370 91),(R (R Z4951 u78 78) u90 90),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2234,Z5620,Z2234,Z2234⟩,⟨(R u121 Z2955 121),(R Z6896 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z663,(R Z4312 u90 90),Z663,Z663⟩,⟨Z1603,(R (R Z5074 u84 84) u90 90),Z1603,Z1603⟩,⟨Z2409,Z5836,Z2409,Z2409⟩,⟨Z3351,Z7068,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3651,Z7242,(R u65 Z31 65)⟩,⟨Z940,(R (R Z4762 u76 76) u84 84),Z940,Z940⟩,⟨(R Z1894 u53 53),Z5276,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2620,Z6406,Z2620,Z2620⟩⟩,⟨⟨(R Z297 u78 78),Z3840,(R Z7480 u104 104),(R Z297 u78 78)⟩,⟨(R u71 Z1163 71),(R Z4886 u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2123 121),(R Z5395 u90 90),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2842,(R Z6788 u104 104),Z2842,Z2842⟩⟩,⟨⟨Z461,(R (R Z4128 u84 84) u90 90),(R (R Z7752 u28 28) u116 116),Z461⟩,⟨(R u91 Z1392 91),(R Z4984 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2255,Z5741,Z2255,Z2255⟩,⟨(R u57 Z3032 57),(R Z6927 u104 104),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4420,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),(R Z5112 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2434,Z5862,Z2434,Z2434⟩,⟨Z3388,Z7087,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3716,Z7275,(R u65 Z64 65)⟩,⟨Z989,(R (R Z4789 u76 76) u90 90),Z989,Z989⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5327 u90 90),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2662 u116 116),(R (R Z6550 u28 28) u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3885,(R Z7520 u116 116),(R u71 Z324 71)⟩,⟨Z1201,(R (R Z4911 u78 78) u84 84),Z1201,Z1201⟩,⟨Z2173,Z5510,Z2173,Z2173⟩,⟨(R u117 Z2863 117),Z6811,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4180 u84 84),(R Z7828 u116 116),(R u91 Z531 91)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5021 u78 78),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2291 u76 76),Z5773,(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z6994 u28 28),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z777,Z4590,Z777,Z777⟩,⟨Z1732,(R Z5154 u84 84),Z1732,Z1732⟩,⟨Z2454,Z6042,Z2454,Z2454⟩,⟨Z3446,Z7124,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,Z7303,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u30 Z1081 30),(R Z4829 u76 76),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1984 7),(R Z5346 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2690 u36 36),(R Z6710 u116 116),(R Z2690 u36 36),(R Z2690 u36 36)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4014 u76 76),(R Z7586 u116 116),(R u7 Z340 7)⟩,⟨(R Z1234 u84 84),(R Z4931 u78 78),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2212,Z5563,Z2212,Z2212⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),Z6866,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z620,(R Z4262 u90 90),Z620,Z620⟩,⟨(R Z1578 u27 27),(R Z5048 u78 78),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2342 u125 125),Z5801,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3254,(R Z7043 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R u1 Z823 1),Z4670,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1754 100),(R Z5190 u84 84),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6126,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3517,(R Z7163 u104 104),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3613,Z7198,(R u1 Z18 1)⟩,⟨Z897,(R (R Z4746 u76 76) u78 78),Z897,Z897⟩,⟨(R u100 Z1846 100),Z5240,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6342 u116 116),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z247,Z3818,(R (R Z7451 u28 28) u116 116),Z247⟩,⟨(R u7 Z1132 7),(R Z4868 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2056 u36 36),(R Z5381 u90 90),(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u126 Z2809 126),(R Z6754 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4072 u78 78),Z7714,(R u65 Z424 65)⟩,⟨(R u91 Z1376 91),(R Z4970 u78 78),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2238,Z5632,Z2238,Z2238⟩,⟨(R u121 Z2962 121),Z6900,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z705,Z4382,Z705,Z705⟩,⟨(R u30 Z1620 30),(R (R Z5079 u84 84) u90 90),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2418,Z5841,Z2418,Z2418⟩,⟨Z3357,(R Z7072 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3670,(R Z7246 u116 116),Z35⟩,⟨(R u91 Z958 91),(R (R Z4767 u76 76) u84 84),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u117 Z1900 117),Z5289,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2632,Z6450,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z306 7),Z3860,(R Z7484 u116 116),(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),(R Z4891 u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2131,(R Z5400 u90 90),Z2131,Z2131⟩,⟨Z2850,Z6793,Z2850,Z2850⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R Z4150 u84 84),(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1447,(R Z4989 u78 78),Z1447,Z1447⟩,⟨(R Z2266 u36 36),Z5753,(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6937,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z745 71),Z4450,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),(R Z5121 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2439,Z5872,Z2439,Z2439⟩,⟨Z3415,Z7092,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3726,(R Z7283 u104 104),(R u65 Z68 65)⟩,⟨(R Z1049 u53 53),(R (R Z4793 u76 76) u90 90),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1959,(R Z5332 u90 90),Z1959,Z1959⟩,⟨Z2667,(R Z6566 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z3976 u76 76) u78 78),Z7536,(R u71 Z328 71)⟩,⟨Z1210,(R (R Z4916 u78 78) u84 84),Z1210,Z1210⟩,⟨Z2183,Z5518,Z2183,Z2183⟩,⟨Z2868,Z6817,Z2868,Z2868⟩⟩,⟨⟨Z547,(R Z4187 u84 84),(R (R Z7835 u104 104) u116 116),Z547⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5029 u78 78),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5780,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R Z3120 u128 128),(R Z7020 u116 116),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z783,Z4616,Z783,Z783⟩,⟨(R Z1738 u36 36),(R Z5162 u84 84),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2472,Z6058,Z2472,Z2472⟩,⟨Z3470,(R Z7133 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z162,Z3760,Z7349,Z162⟩,⟨(R u30 Z1090 30),(R Z4836 u76 76),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u7 Z1992 7),(R Z5351 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u117 Z2751 117),Z6724,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4038 u76 76),(R Z7591 u28 28),(R u7 Z344 7)⟩,⟨(R u57 Z1245 57),(R Z4936 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2219,Z5578,Z2219,Z2219⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),Z6884,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩⟩,⟨⟨Z638,(R Z4276 u90 90),Z638,Z638⟩,⟨Z1582,(R Z5055 u78 78),Z1582,Z1582⟩,⟨(R Z2347 u125 125),Z5808,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7050,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),Z4702,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1763,(R Z5198 u90 90),Z1763,Z1763⟩,⟨(R u57 Z2516 57),Z6146,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3545,Z7167,Z3545,Z3545⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3551,Z7179,(R u1 Z5 1)⟩,⟨(R u65 Z853 65),Z4732,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1788 u36 36),(R Z5203 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2542 121),Z6166,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u100 Z180 100),Z3778,Z7408,(R u100 Z180 100)⟩,⟨Z1112,(R Z4854 u76 76),Z1112,Z1112⟩,⟨(R u71 Z2016 71),(R Z5368 u90 90),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2761 117),Z6734,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4054 u78 78),(R Z7596 u28 28),(R u71 Z366 71)⟩,⟨(R u121 Z1280 121),(R (R Z4943 u78 78) u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,Z5601,Z2224,Z2224⟩,⟨(R u57 Z2946 57),Z6889,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4292 u90 90),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1588,(R Z5063 u84 84),Z1588,Z1588⟩,⟨(R u126 Z2388 126),Z5817,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3318,(R Z7058 u28 28),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3637,Z7206,(R u65 Z23 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4752 u76 76) u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R u100 Z1866 100) u104 104),Z5263,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R Z2607 u116 116),Z6374,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨Z271,Z3826,(R Z7469 u104 104),Z271⟩,⟨(R u7 Z1143 7),(R Z4874 u76 76),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2095 57),(R Z5387 u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2818 126),Z6765,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z436,(R Z4100 u78 78),(R Z7724 u104 104),Z436⟩,⟨(R u91 Z1384 91),(R Z4976 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2243,Z5638,Z2243,Z2243⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6913,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4400,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1653 u94 94),(R (R Z5085 u84 84) u90 90),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2427,Z5851,Z2427,Z2427⟩,⟨Z3376,Z7078,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3692,(R (R Z7255 u28 28) u116 116),(R u1 Z40 1)⟩,⟨Z974,(R Z4778 u76 76),Z974,Z974⟩,⟨(R u117 Z1914 117),Z5300,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2655,Z6502,Z2655,Z2655⟩⟩,⟨⟨(R u7 Z316 7),Z3868,(R Z7499 u116 116),(R u7 Z316 7)⟩,⟨Z1183,(R Z4901 u76 76),Z1183,Z1183⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5406 u90 90),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u117 Z2855 117),Z6799,(R u117 Z2855 117),(R u117 Z2855 117)⟩⟩,⟨⟨Z497,(R Z4164 u84 84),(R Z7787 u104 104),Z497⟩,⟨Z1487,(R Z5013 u78 78),Z1487,Z1487⟩,⟨Z2271,Z5760,Z2271,Z2271⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6948,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z758,Z4562,Z758,Z758⟩,⟨(R u65 Z1701 65),(R Z5142 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2446,Z5978,Z2446,Z2446⟩,⟨Z3425,Z7098,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3735,(R Z7292 u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u117 Z1058 117),(R Z4815 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1972 u104 104),(R Z5338 u90 90),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2675,(R Z6666 u116 116),Z2675,Z2675⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z3988 u76 76) u90 90),(R Z7562 u116 116),(R u71 Z333 71)⟩,⟨Z1224,(R Z4923 u78 78),Z1224,Z1224⟩,⟨Z2189,Z5546,Z2189,Z2189⟩,⟨Z2885,Z6836,Z2885,Z2885⟩⟩,⟨⟨Z555,Z4226,(R Z7851 u116 116),Z555⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5039 u78 78),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2326,Z5791,Z2326,Z2326⟩,⟨(R u126 Z3207 126),(R Z7032 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z807 u76 76) u78 78),Z4646,(R (R Z807 u76 76) u78 78),(R (R Z807 u76 76) u78 78)⟩,⟨Z1744,(R Z5176 u84 84),Z1744,Z1744⟩,⟨Z2481,Z6090,Z2481,Z2481⟩,⟨Z3498,Z7146,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3570,Z7189,(R u1 Z11 1)⟩,⟨Z864,(R (R Z4737 u76 76) u78 78),Z864,Z864⟩,⟨(R u100 Z1792 100),Z5222,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6218,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3784,(R Z7418 u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1121,(R Z4860 u76 76),Z1121,Z1121⟩,⟨(R u71 Z2022 71),(R Z5373 u90 90),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6741,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4060 u78 78) u90 90),(R Z7632 u116 116),(R u1 Z389 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z4947 u78 78) u90 90),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2230,Z5614,Z2230,Z2230⟩,⟨(R u121 Z2951 121),Z6893,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4306 u90 90),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u91 Z1592 91),(R Z5070 u84 84),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2402,Z5822,Z2402,Z2402⟩,⟨Z3335,(R Z7063 u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3645,(R Z7217 u28 28),(R u65 Z28 65)⟩,⟨Z921,(R (R Z4759 u76 76) u84 84),Z921,Z921⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),Z5271,(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨(R Z2612 u116 116),(R Z6394 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R Z294 u78 78),Z3833,(R Z7474 u104 104),(R Z294 u78 78)⟩,⟨(R u7 Z1149 7),(R Z4882 u76 76),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),(R Z5391 u90 90),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2832,Z6780,Z2832,Z2832⟩⟩,⟨⟨Z453,(R Z4118 u78 78),(R (R Z7739 u28 28) u116 116),Z453⟩,⟨(R u91 Z1389 91),(R Z4981 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2249,Z5711,Z2249,Z2249⟩,⟨(R u57 Z3021 57),(R Z6922 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4414,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5104 u84 84),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2431,Z5856,Z2431,Z2431⟩,⟨Z3384,Z7084,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3708,Z7261,(R u1 Z45 1)⟩,⟨Z982,(R Z4783 u76 76),Z982,Z982⟩,⟨Z1928,Z5305,Z1928,Z1928⟩,⟨Z2659,(R Z6534 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z320 71),Z3882,Z7513,(R u71 Z320 71)⟩,⟨Z1191,(R (R (R Z4905 u78 78) u84 84) u90 90),Z1191,Z1191⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5411 u90 90),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2859,Z6807,Z2859,Z2859⟩⟩,⟨⟨(R Z517 u27 27),(R Z4172 u84 84),Z7819,(R Z517 u27 27)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5018 u78 78),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u100 Z2279 100),Z5769,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z6972 u28 28),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z771,Z4582,Z771,Z771⟩,⟨Z1712,(R Z5150 u84 84),Z1712,Z1712⟩,⟨Z2451,(R Z6022 u116 116),Z2451,Z2451⟩,⟨Z3441,(R Z7113 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3753,Z7298,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R Z4821 u76 76),Z1076,Z1076⟩,⟨(R Z1976 u104 104),(R Z5343 u90 90),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2684,(R Z6694 u116 116),Z2684,Z2684⟩⟩,⟨⟨(R u7 Z337 7),(R Z3998 u76 76),(R Z7568 u28 28),(R u7 Z337 7)⟩,⟨(R Z1231 u84 84),(R Z4928 u78 78),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2204,Z5553,Z2204,Z2204⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z6845 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z564,(R Z4258 u90 90),Z564,Z564⟩,⟨Z1563,(R Z5044 u78 78),Z1563,Z1563⟩,⟨Z2334,Z5796,Z2334,Z2334⟩,⟨(R (R Z3232 u61 61) u64 64),Z7040,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z811,Z4665,Z811,Z811⟩,⟨(R u100 Z1751 100),(R Z5182 u84 84),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R Z2501 u104 104) u128 128),Z6110,(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3505,Z7155,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3610,Z7195,(R u1 Z15 1)⟩,⟨Z879,(R (R Z4743 u76 76) u78 78),Z879,Z879⟩,⟨(R u100 Z1797 100),Z5234,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6294,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3795,(R Z7442 u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1127 u94 94),(R Z4865 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2052 u36 36),(R Z5377 u90 90),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 (R u117 Z2803 117) 126),(R Z6746 u116 116),(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4068 u78 78),(R Z7683 u116 116),(R u65 Z418 65)⟩,⟨(R u91 Z1372 91),(R Z4966 u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2235,Z5625,Z2235,Z2235⟩,⟨(R u121 Z2956 121),Z6897,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u30 Z664 30),Z4370,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1606,(R (R Z5075 u84 84) u90 90),Z1606,Z1606⟩,⟨Z2411,Z5837,Z2411,Z2411⟩,⟨Z3352,Z7069,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,(R Z7243 u104 104),(R u65 Z32 65)⟩,⟨(R Z941 u27 27),(R (R Z4763 u76 76) u84 84),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1895 u53 53),Z5279,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2623,(R Z6410 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R Z298 u78 78),Z3854,(R (R Z7481 u104 104) u116 116),(R Z298 u78 78)⟩,⟨(R u71 Z1165 71),(R Z4887 u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2125 121),(R Z5396 u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2843,Z6789,Z2843,Z2843⟩⟩,⟨⟨Z462,(R Z4136 u84 84),(R Z7753 u28 28),Z462⟩,⟨(R u91 Z1393 91),(R Z4985 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2258,Z5742,Z2258,Z2258⟩,⟨(R u121 Z3045 121),Z6928,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z739 71),Z4434,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),(R Z5113 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2435,Z5866,Z2435,Z2435⟩,⟨Z3390,Z7088,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3719,(R Z7276 u116 116),(R u65 Z65 65)⟩,⟨(R Z995 u28 28),(R (R Z4790 u76 76) u90 90),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5329 u90 90),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2663 u116 116),(R Z6554 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z325 71),Z3939,(R Z7522 u28 28),(R u71 Z325 71)⟩,⟨Z1203,(R (R Z4912 u78 78) u84 84),Z1203,Z1203⟩,⟨Z2175,Z5512,Z2175,Z2175⟩,⟨(R u117 Z2864 117),Z6812,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4182 u84 84),(R Z7830 u116 116),(R u91 Z535 91)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5022 u78 78),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2295,Z5774,Z2295,Z2295⟩,⟨Z3107,(R (R Z6996 u28 28) u104 104),Z3107,Z3107⟩⟩,⟨⟨Z779,Z4593,Z779,Z779⟩,⟨(R Z1734 u36 36),(R Z5155 u84 84),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2459,Z6046,Z2459,Z2459⟩,⟨Z3447,(R Z7129 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z141,Z3757,Z7304,Z141⟩,⟨Z1082,(R Z4831 u76 76),Z1082,Z1082⟩,⟨(R u7 Z1986 7),(R Z5347 u90 90),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2691 u36 36),Z6713,(R Z2691 u36 36),(R Z2691 u36 36)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4018 u76 76),(R Z7588 u28 28),(R u7 Z341 7)⟩,⟨Z1235,(R Z4932 u78 78),Z1235,Z1235⟩,⟨Z2214,Z5564,Z2214,Z2214⟩,⟨(R (R Z2926 u116 116) u128 128),Z6878,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z621,(R Z4263 u90 90),Z621,Z621⟩,⟨(R Z1579 u27 27),(R Z5049 u78 78),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R Z2344 u125 125),Z5804,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3255,Z7044,Z3255,Z3255⟩⟩,⟨⟨(R u1 Z825 1),Z4684,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1756,(R Z5194 u90 90),Z1756,Z1756⟩,⟨Z2507,(R Z6130 u28 28),Z2507,Z2507⟩,⟨Z3519,(R Z7164 u104 104),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7199,(R u65 Z19 65)⟩,⟨Z909,(R (R Z4748 u76 76) u78 78),Z909,Z909⟩,⟨(R u100 Z1848 100),Z5241,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z6350,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨Z267,Z3822,(R Z7456 u104 104),Z267⟩,⟨(R u7 Z1135 7),(R Z4869 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2083,(R Z5382 u90 90),Z2083,Z2083⟩,⟨(R u126 Z2812 126),(R Z6759 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4082 u78 78),Z7715,(R u65 Z427 65)⟩,⟨(R u91 Z1377 91),(R Z4971 u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2239,Z5633,Z2239,Z2239⟩,⟨(R u121 Z2963 121),Z6906,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z707 7),Z4386,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,(R (R Z5080 u84 84) u90 90),Z1637,Z1637⟩,⟨Z2422,Z5842,Z2422,Z2422⟩,⟨Z3359,Z7073,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3672,(R Z7251 u28 28),(R u1 Z36 1)⟩,⟨(R u91 Z961 91),(R (R Z4768 u76 76) u90 90),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1902,Z5292,Z1902,Z1902⟩,⟨Z2634,(R Z6454 u28 28),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z308 7),Z3861,(R Z7488 u116 116),(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),(R Z4892 u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,(R Z5401 u90 90),Z2136,Z2136⟩,⟨(R Z2851 u53 53),Z6794,(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4152 u84 84),(R Z7763 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨(R u30 Z1450 30),(R Z4990 u78 78),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R Z2267 u36 36),Z5754,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u121 Z3055 121),Z6939,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4452,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),(R Z5122 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2440,Z5958,Z2440,Z2440⟩,⟨Z3417,(R Z7093 u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3727,(R (R Z7285 u104 104) u116 116),(R u65 Z69 65)⟩,⟨Z1051,(R (R Z4794 u76 76) u90 90),Z1051,Z1051⟩,⟨Z1960,(R Z5333 u90 90),Z1960,Z1960⟩,⟨Z2668,(R Z6594 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z3978 u76 76) u84 84),Z7549,(R u71 Z329 71)⟩,⟨Z1212,(R (R Z4918 u78 78) u84 84),Z1212,Z1212⟩,⟨Z2185,Z5532,Z2185,Z2185⟩,⟨Z2869,Z6822,Z2869,Z2869⟩⟩,⟨⟨Z548,(R Z4188 u84 84),(R Z7838 u116 116),Z548⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5033 u78 78),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5781,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R Z3121 u116 116),Z7023,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z794,Z4618,Z794,Z794⟩,⟨(R u100 Z1739 100),(R Z5163 u84 84),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6062 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3471,(R Z7134 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3762,(R (R Z7360 u28 28) u116 116),(R Z163 u36 36)⟩,⟨Z1103,(R Z4837 u76 76),Z1103,Z1103⟩,⟨(R u7 Z1993 7),(R Z5363 u90 90),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u117 Z2752 117),(R Z6726 u104 104),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4042 u76 76),(R (R Z7592 u28 28) u104 104),(R u71 Z361 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4938 u78 78) u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2220,Z5579,Z2220,Z2220⟩,⟨(R u57 Z2939 57),Z6885,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z641,(R Z4278 u90 90),Z641,Z641⟩,⟨Z1583,(R (R Z5057 u84 84) u90 90),Z1583,Z1583⟩,⟨(R u126 Z2377 126),Z5810,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7051 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z845 65),Z4704,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,(R Z5199 u90 90),Z1765,Z1765⟩,⟨(R u57 Z2522 57),(R Z6150 u104 104),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3546,(R Z7168 u116 116),Z3546,Z3546⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3564,(R Z7183 u104 104),(R u1 Z6 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4733 u76 76) u78 78) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1789 u36 36),(R Z5205 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6174,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3780,(R Z7409 u116 116),(R (R Z188 u76 76) u84 84)⟩,⟨Z1114,(R Z4856 u76 76),Z1114,Z1114⟩,⟨(R u71 Z2018 71),(R Z5370 u90 90),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u117 Z2764 117),Z6735,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4056 u78 78),Z7615,(R u71 Z368 71)⟩,⟨(R u30 Z1294 30),(R (R Z4944 u78 78) u90 90),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2225,Z5603,Z2225,Z2225⟩,⟨(R u57 Z2947 57),Z6890,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z651,(R Z4294 u90 90),Z651,Z651⟩,⟨Z1589,(R Z5066 u84 84),Z1589,Z1589⟩,⟨(R u126 Z2391 126),Z5818,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3319,Z7059,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3641,Z7212,(R u65 Z25 65)⟩,⟨(R Z915 u90 90),(R (R Z4754 u76 76) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5265,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R Z2608 u116 116),(R Z6382 u104 104),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨Z286,Z3828,Z7470,Z286⟩,⟨(R u7 Z1145 7),(R Z4875 u76 76),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2099 57),(R Z5388 u90 90),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2825,Z6766,Z2825,Z2825⟩⟩,⟨⟨Z440,(R Z4103 u78 78),(R (R Z7725 u104 104) u116 116),Z440⟩,⟨(R u91 Z1385 91),(R Z4977 u78 78),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2245,Z5644,Z2245,Z2245⟩,⟨Z3018,(R Z6915 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z719 7),Z4402,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5086 u84 84) u90 90),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2428,Z5852,Z2428,Z2428⟩,⟨Z3378,Z7079,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3694,Z7258,(R u1 Z41 1)⟩,⟨Z976,(R Z4779 u76 76),Z976,Z976⟩,⟨Z1919,Z5301,Z1919,Z1919⟩,⟨Z2656,(R Z6514 u104 104),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z317 7),Z3875,Z7500,(R u7 Z317 7)⟩,⟨Z1184,(R Z4902 u76 76),Z1184,Z1184⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5407 u90 90),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2856,(R Z6804 u116 116),Z2856,Z2856⟩⟩,⟨⟨Z500,(R Z4166 u84 84),(R Z7788 u104 104),Z500⟩,⟨Z1490,(R Z5014 u78 78),Z1490,Z1490⟩,⟨(R u100 Z2273 100),Z5761,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u121 (R u91 Z3060 91) 121),(R Z6957 u116 116),(R u121 (R u91 Z3060 91) 121),(R u121 (R u91 Z3060 91) 121)⟩⟩,⟨⟨Z765,Z4566,Z765,Z765⟩,⟨(R u65 Z1703 65),(R Z5146 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2448,Z5986,Z2448,Z2448⟩,⟨Z3427,(R Z7102 u104 104),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3737,Z7294,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u117 Z1064 117),(R Z4816 u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1973 u104 104),(R Z5339 u90 90),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2677,(R Z6674 u104 104),Z2677,Z2677⟩⟩,⟨⟨Z334,(R Z3994 u76 76),(R Z7564 u116 116),Z334⟩,⟨Z1228,(R Z4924 u78 78),Z1228,Z1228⟩,⟨Z2194,Z5548,Z2194,Z2194⟩,⟨Z2888,(R Z6837 u116 116),Z2888,Z2888⟩⟩,⟨⟨Z557,Z4229,(R Z7852 u116 116),Z557⟩,⟨Z1553,(R Z5040 u78 78),Z1553,Z1553⟩,⟨Z2328,Z5793,Z2328,Z2328⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7037,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨(R Z808 u78 78),Z4650,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1746,(R Z5178 u84 84),Z1746,Z1746⟩,⟨Z2484,(R Z6094 u116 116),Z2484,Z2484⟩,⟨Z3500,(R Z7147 u104 104),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3606,Z7191,(R u1 Z12 1)⟩,⟨Z873,(R (R Z4738 u76 76) u78 78),Z873,Z873⟩,⟨(R u100 Z1793 100),Z5225,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6226 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3786,Z7420,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1123 u94 94),(R Z4861 u76 76),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2023 71),(R Z5374 u90 90),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R u117 Z2770 117) u125 125),(R Z6743 u104 104),(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4065 u78 78),(R Z7645 u28 28),(R u1 Z392 1)⟩,⟨(R u91 Z1368 91),(R (R Z4949 u78 78) u90 90),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2232,Z5616,Z2232,Z2232⟩,⟨(R u121 Z2952 121),Z6894,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z657,(R Z4308 u90 90),Z657,Z657⟩,⟨(R u91 Z1597 91),(R Z5071 u84 84),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2404,Z5827,Z2404,Z2404⟩,⟨Z3337,Z7064,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3647,Z7224,(R u65 Z29 65)⟩,⟨Z924,(R (R Z4760 u76 76) u84 84),Z924,Z924⟩,⟨Z1871,Z5272,Z1871,Z1871⟩,⟨Z2613,Z6398,Z2613,Z2613⟩⟩,⟨⟨(R Z295 u78 78),Z3835,Z7475,(R Z295 u78 78)⟩,⟨(R u71 Z1158 71),(R Z4883 u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),(R Z5392 u90 90),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2833,(R Z6783 u28 28),Z2833,Z2833⟩⟩,⟨⟨Z456,(R Z4124 u84 84),(R (R Z7746 u28 28) u116 116),Z456⟩,⟨(R u91 Z1390 91),(R Z4982 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2252,Z5716,Z2252,Z2252⟩,⟨(R u57 Z3029 57),Z6923,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4416,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,(R Z5105 u84 84),Z1659,Z1659⟩,⟨Z2432,Z5860,Z2432,Z2432⟩,⟨Z3385,(R Z7085 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3710,Z7262,(R u65 Z62 65)⟩,⟨Z983,(R (R Z4785 u76 76) u90 90),Z983,Z983⟩,⟨Z1931,Z5306,Z1931,Z1931⟩,⟨(R Z2660 u116 116),(R Z6538 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3883,Z7515,(R u71 Z321 71)⟩,⟨Z1195,(R (R Z4907 u78 78) u84 84),Z1195,Z1195⟩,⟨Z2164,(R Z5415 u90 90),Z2164,Z2164⟩,⟨Z2860,(R Z6808 u28 28),Z2860,Z2860⟩⟩,⟨⟨(R Z518 u27 27),(R Z4177 u84 84),(R (R Z7825 u104 104) u116 116),(R Z518 u27 27)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5019 u78 78),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u100 Z2282 100),Z5771,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z6987 u104 104),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z774,Z4584,Z774,Z774⟩,⟨Z1720,(R Z5151 u84 84),Z1720,Z1720⟩,⟨Z2452,Z6030,Z2452,Z2452⟩,⟨Z3443,(R Z7118 u28 28),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3754,Z7300,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R Z4827 u76 76),Z1077,Z1077⟩,⟨Z1977,(R Z5344 u90 90),Z1977,Z1977⟩,⟨(R Z2687 u36 36),Z6698,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4010 u76 76),(R Z7578 u28 28),(R u7 Z338 7)⟩,⟨Z1232,(R Z4929 u78 78),Z1232,Z1232⟩,⟨Z2207,Z5554,Z2207,Z2207⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z6846 u28 28) u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z599,(R Z4259 u90 90),Z599,Z599⟩,⟨(R Z1574 u27 27),(R Z5045 u78 78),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2336,Z5799,Z2336,Z2336⟩,⟨(R (R Z3233 u61 61) u64 64),Z7041,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z814 1),Z4666,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1752 100),(R Z5184 u84 84),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6114,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3506,(R Z7156 u116 116),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3611,Z7196,(R u1 Z16 1)⟩,⟨Z882,(R (R Z4744 u76 76) u78 78),Z882,Z882⟩,⟨(R u100 Z1799 100),Z5238,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6310 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3799,Z7443,(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1128 u94 94),(R Z4866 u76 76),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2053 u36 36),(R Z5379 u90 90),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z6749,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4070 u78 78),(R (R Z7695 u28 28) u116 116),(R u65 Z421 65)⟩,⟨(R u91 Z1373 91),(R Z4968 u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2236,Z5627,Z2236,Z2236⟩,⟨(R u121 Z2957 121),Z6898,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u30 Z666 30),Z4372,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u30 Z1609 30),(R (R Z5077 u84 84) u90 90),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2412,Z5838,Z2412,Z2412⟩,⟨Z3353,Z7070,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3663,Z7244,(R u65 Z33 65)⟩,⟨(R Z942 u27 27),(R (R Z4765 u76 76) u84 84),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R Z1897 u53 53),Z5280,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2625,(R Z6430 u104 104),Z2625,Z2625⟩⟩,⟨⟨(R u7 Z304 7),Z3858,(R Z7482 u104 104),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R Z4888 u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),(R Z5397 u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2848 u53 53),Z6790,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R Z4138 u84 84),(R (R Z7757 u28 28) u116 116),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R u91 Z1427 91),(R Z4986 u78 78),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2261,Z5746,Z2261,Z2261⟩,⟨(R u121 Z3046 121),Z6934,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z740 71),Z4442,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1674 1),(R Z5114 u84 84),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2437,Z5867,Z2437,Z2437⟩,⟨Z3412,Z7089,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3722,Z7279,(R u65 Z66 65)⟩,⟨Z1044,(R (R Z4791 u76 76) u90 90),Z1044,Z1044⟩,⟨Z1955,(R Z5330 u90 90),Z1955,Z1955⟩,⟨(R Z2664 u116 116),(R Z6558 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 Z326 71),Z3967,(R (R Z7529 u28 28) u116 116),(R u71 Z326 71)⟩,⟨Z1205,(R (R Z4914 u78 78) u84 84),Z1205,Z1205⟩,⟨Z2177,Z5513,Z2177,Z2177⟩,⟨(R u117 Z2865 117),Z6815,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4184 u84 84),Z7831,(R u91 Z538 91)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5026 u78 78),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2310,Z5776,Z2310,Z2310⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R Z6999 u28 28) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z780,Z4594,Z780,Z780⟩,⟨(R Z1735 u36 36),(R Z5156 u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2461,Z6050,Z2461,Z2461⟩,⟨Z3449,(R Z7130 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z155,Z3758,Z7309,Z155⟩,⟨(R u30 Z1084 30),(R Z4832 u76 76),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u7 Z1987 7),(R Z5349 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u117 Z2748 117),Z6718,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4022 u76 76),(R Z7589 u28 28),(R u7 Z342 7)⟩,⟨(R u57 Z1242 57),(R Z4934 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2216,Z5575,Z2216,Z2216⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6879 u116 116),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨Z623,(R Z4264 u90 90),Z623,Z623⟩,⟨(R u91 Z1580 91),(R Z5050 u78 78),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2345 u125 125),Z5805,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3257,(R Z7048 u104 104),Z3257,Z3257⟩⟩,⟨⟨(R u1 Z827 1),Z4688,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1757,(R Z5195 u90 90),Z1757,Z1757⟩,⟨(R u57 Z2509 57),Z6134,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3521,(R (R Z7165 u104 104) u116 116),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3632,(R Z7200 u116 116),(R u65 Z20 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4749 u76 76) u78 78),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u100 Z1853 100),Z5242,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2593,Z6358,Z2593,Z2593⟩⟩,⟨⟨Z268,Z3823,Z7457,Z268⟩,⟨(R u7 Z1137 7),(R Z4870 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2086 57),(R Z5383 u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z2813 126),Z6760,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4084 u78 78),(R Z7716 u116 116),(R u65 Z428 65)⟩,⟨(R u91 Z1378 91),(R Z4972 u78 78),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2240,Z5635,Z2240,Z2240⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z6907 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z710 7),Z4390,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,(R (R Z5081 u84 84) u90 90),Z1638,Z1638⟩,⟨Z2423,Z5844,Z2423,Z2423⟩,⟨Z3372,Z7075,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3689,(R (R Z7252 u28 28) u104 104),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R Z4771 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u117 Z1903 117),Z5293,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2635,(R Z6474 u104 104),Z2635,Z2635⟩⟩,⟨⟨(R u7 Z309 7),Z3862,Z7490,(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),(R Z4895 u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2140,(R Z5402 u90 90),Z2140,Z2140⟩,⟨(R u117 Z2852 117),Z6795,(R u117 Z2852 117),(R u117 Z2852 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4154 u84 84),(R (R Z7764 u28 28) u116 116),(R (R Z491 u78 78) u90 90)⟩,⟨Z1461,(R Z5005 u78 78),Z1461,Z1461⟩,⟨(R Z2268 u36 36),Z5755,(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u121 Z3056 121),(R Z6941 u104 104),(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4462,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),(R Z5124 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2441,Z5962,Z2441,Z2441⟩,⟨Z3420,Z7094,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3729,Z7287,(R u65 Z70 65)⟩,⟨(R u117 Z1053 117),(R (R Z4796 u76 76) u90 90),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1968,(R Z5334 u90 90),Z1968,Z1968⟩,⟨Z2670,(R Z6622 u116 116),Z2670,Z2670⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z3979 u76 76) u84 84),(R Z7555 u116 116),(R u71 Z330 71)⟩,⟨Z1217,(R (R Z4919 u78 78) u84 84),Z1217,Z1217⟩,⟨Z2186,Z5537,Z2186,Z2186⟩,⟨Z2876,(R Z6829 u28 28),Z2876,Z2876⟩⟩,⟨⟨Z550,(R Z4190 u90 90),(R (R Z7844 u104 104) u116 116),Z550⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5035 u78 78),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5782,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7028 u104 104),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z804,Z4622,Z804,Z804⟩,⟨(R u100 Z1740 100),(R Z5166 u84 84),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6070,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3472,(R (R Z7135 u28 28) u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3763,Z7392,(R Z164 u36 36)⟩,⟨Z1105,(R Z4850 u76 76),Z1105,Z1105⟩,⟨(R u7 Z1995 7),(R Z5364 u90 90),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u117 Z2755 117),Z6731,(R u117 Z2755 117),(R u117 Z2755 117)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4044 u76 76),(R Z7593 u28 28),(R u71 Z362 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z4939 u78 78) u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2221,Z5580,Z2221,Z2221⟩,⟨(R u57 Z2940 57),Z6886,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z644,(R Z4284 u90 90),Z644,Z644⟩,⟨(R u91 Z1584 91),(R Z5059 u84 84),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u126 Z2380 126),Z5814,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7054,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u65 Z847 65),Z4708,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1779,(R Z5200 u90 90),Z1779,Z1779⟩,⟨(R u121 Z2535 121),Z6154,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3547,Z7173,Z3547,Z3547⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40446 ok40446)
