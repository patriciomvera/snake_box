import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s30304 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139648178307096) (lf 57349) (lf 57349)) (node (lf 26941055131685) (lf 1053967664244621364) (lf 26941055131685) (lf 26941055131685)) (node (lf 14430150809) (lf 127554086502408) (lf 14430150809) (lf 14430150809)) (lf 3211529)) (node (node (lf 3422724115) (lf 8265123215508996046876) (lf 3422724115) (lf 3422724115)) (node (lf 135802102669479) (lf 8043744288718243676218) (lf 135802102669479) (lf 135802102669479)) (node (lf 15504023779) (lf 828753600833699860) (lf 15504023779) (lf 15504023779)) (lf 3547567)) (node (node (lf 12416393367) (lf 1144040757645852712) (lf 12416393367) (lf 12416393367)) (node (lf 15235342531) (lf 128658162139236) (lf 15235342531) (lf 15235342531)) (node (lf 131407411962027) (lf 127555698196516) (lf 131407411962027) (lf 131407411962027)) (lf 3285391)) (node (node (lf 3422871587) (lf 981884780365135924) (lf 3422871587) (lf 3422871587)) (node (lf 1958111) (lf 9150666041026793046100) (lf 1958111) (lf 1958111)) (node (lf 8523800663) (lf 1071984267414585406) (lf 8523800663) (lf 8523800663)) (lf 15435874315))) (node (node (node (lf 872488965) (lf 9371927857734559154200) (lf 872488965) (lf 872488965)) (node (lf 3288719399) (lf 12214403126) (lf 3288719399) (lf 3288719399)) (node (lf 52232909905947) (lf 936859778536783880) (lf 52232909905947) (lf 52232909905947)) (lf 3195157)) (node (node (lf 29138736029715) (lf 139646432870440) (lf 29138736029715) (lf 29138736029715)) (node (lf 16644513974) (lf 15033172040) (lf 16644513974) (lf 16644513974)) (node (lf 128108474425509) (lf 1044923084546768918) (lf 128108474425509) (lf 128108474425509)) (lf 3391821)) (node (node (lf 119857237680274) (lf 1116987273641361452) (lf 119857237680274) (lf 119857237680274)) (node (lf 12027736542807803314182) (lf 1008918473160097864) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 110621361578709332567834670) (lf 1071957877524906022) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 3408249)) (node (node (lf 29140078370853) (lf 15301640244) (lf 29140078370853) (lf 29140078370853)) (node (lf 131956429430988) (lf 9371981935014948159574) (lf 131956429430988) (lf 131956429430988)) (lf 2039929) (lf 1080980466318344203))) (node (node (node (lf 221195) (lf 94568469331996) (lf 221195) (lf 221195)) (node (lf 91882494582086001678942224) (lf 8043699250522946633782) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 69825498701911) (lf 7674512144379207122956) (lf 69825498701911) (lf 69825498701911)) (lf 3211553)) (node (node (lf 116558702772373) (lf 16643981352) (lf 116558702772373) (lf 116558702772373)) (node (lf 104466155389082) (lf 139651667968076) (lf 104466155389082) (lf 104466155389082)) (node (lf 128108608413863) (lf 8191120065332397817882) (lf 128108608413863) (lf 128108608413863)) (lf 3490135)) (node (node (lf 87971467575444) (lf 117659287601196) (lf 87971467575444) (lf 87971467575444)) (node (lf 12175328511995280900106) (lf 1117012562409111624) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 202317723713584) (lf 8781650071668893925418) (lf 202317723713584) (lf 202317723713584)) (lf 10200743947)) (node (node (lf 56628540153895) (lf 1008918473160097844) (lf 56628540153895) (lf 56628540153895)) (node (lf 8043744303020015894674) (lf 8855491117547673960538) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1720444884563640414) (lf 85772107743256))) (node (node (node (lf 385035) (lf 117658213859356) (lf 385035) (lf 385035)) (node (lf 12550824083) (lf 112162668904506) (lf 12550824083) (lf 12550824083)) (node (lf 1843297) (lf 7453250294686092181516) (lf 1843297) (lf 1843297)) (lf 3326251)) (node (node (lf 117657945956498) (lf 1035945568885194792) (lf 117657945956498) (lf 117657945956498)) (node (lf 140200551866551) (lf 136353804124246) (lf 140200551866551) (lf 140200551866551)) (node (lf 136905372803301) (lf 127555698163744) (lf 136905372803301) (lf 136905372803301)) (lf 3391845)) (node (node (lf 53328528777241) (lf 9371900847131911159852) (lf 53328528777241) (lf 53328528777241)) (node (lf 1495239061920104460) (lf 8043744298613848326220) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 811059) (lf 127556101013566) (lf 811059) (lf 811059)) (lf 12214255623)) (node (node (lf 1333091880732508168) (lf 1053959967663112244) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 12618104422856248672326) (lf 9372026976508780085344) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 1974497) (lf 1026904284635496472)))) (node (node (node (node (lf 548869) (lf 1143997876692123672) (lf 548869) (lf 548869)) (node (lf 3288703013) (lf 1053968763756265524) (lf 3288703013) (lf 3288703013)) (node (lf 16711950549) (lf 127554489204744) (lf 16711950549) (lf 16711950549)) (lf 3326217)) (node (node (lf 5570224147) (lf 11543085096) (lf 5570224147) (lf 5570224147)) (node (lf 100617327796375) (lf 9150548933142830039098) (lf 100617327796375) (lf 100617327796375)) (node (lf 15772475619) (lf 1044931880505704468) (lf 15772475619) (lf 15772475619)) (lf 3260743)) (node (node (lf 12416458905) (lf 1144046255204073512) (lf 12416458905) (lf 12416458905)) (node (lf 15369609411) (lf 128658296356966) (lf 15369609411) (lf 15369609411)) (node (lf 130857656139946) (lf 1071984265669754916) (lf 130857656139946) (lf 130857656139946)) (lf 3408241)) (node (node (lf 11476967587) (lf 1053942375476805684) (lf 11476967587) (lf 11476967587)) (node (lf 62127843418185) (lf 8486484176279750525014) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986667575) (lf 1044957172897398858) (lf 7986667575) (lf 7986667575)) (lf 16643981323))) (node (node (node (lf 73735) (lf 9371972893730832941080) (lf 73735) (lf 73735)) (node (lf 4228243499) (lf 119858981978166) (lf 4228243499) (lf 4228243499)) (node (lf 1558297154224209946) (lf 130857453862920) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3211543)) (node (node (lf 46732801187861) (lf 1008908577555300392) (lf 46732801187861) (lf 46732801187861)) (node (lf 16644513944) (lf 16107044936) (lf 16644513944) (lf 16644513944)) (node (lf 1892455) (lf 855785094336987158) (lf 1892455) (lf 1892455)) (lf 3178833)) (node (node (lf 18143888236565) (lf 8043600165833586163756) (lf 18143888236565) (lf 18143888236565)) (node (lf 15503909063) (lf 1080980466318344264) (lf 15503909063) (lf 15503909063)) (node (lf 13503584176538450182190) (lf 8191291208715307974694) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3506553)) (node (node (lf 55528894341157) (lf 16643981364) (lf 55528894341157) (lf 55528894341157)) (node (lf 6107619411) (lf 9372062999808240975958) (lf 6107619411) (lf 6107619411)) (lf 3080313) (lf 1144031961552699403))) (node (node (node (lf 80999653353768227677749252) (lf 981870486713958428) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16107577516) (lf 8634040096878999814198) (lf 16107577516) (lf 16107577516)) (node (lf 69825364451359) (lf 7453160222693544607756) (lf 69825364451359) (lf 69825364451359)) (lf 3227941)) (node (node (lf 47830836387863) (lf 139646433034280) (lf 47830836387863) (lf 47830836387863)) (node (lf 483357) (lf 125358553464916) (lf 483357) (lf 483357)) (node (lf 135805726941351) (lf 1071957876719599642) (lf 135805726941351) (lf 135805726941351)) (lf 3473755)) (node (node (lf 2214846491) (lf 126455380754476) (lf 2214846491) (lf 2214846491)) (node (lf 14698520779) (lf 1144037459110920264) (lf 14698520779) (lf 14698520779)) (node (lf 132507192074449) (lf 999900284157935664) (lf 132507192074449) (lf 132507192074449)) (lf 3489988615)) (node (node (lf 88859811120685952419553286) (lf 963886874261880884) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 186922681647124) (lf 9372026973210245202010) (lf 186922681647124) (lf 186922681647124)) (lf 17114783983) (lf 8855139800492854706200))) (node (node (node (lf 2214731789) (lf 126454307012636) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 123157785346106) (lf 1499191) (lf 1499191)) (node (lf 193520556703776) (lf 7453376395475658784780) (lf 193520556703776) (lf 193520556703776)) (lf 3473717)) (node (node (lf 1253401) (lf 1008926169741606952) (lf 1253401) (lf 1253401)) (node (lf 17047216310) (lf 126458467762266) (lf 17047216310) (lf 17047216310)) (node (lf 136355549880550) (lf 1044949473497317408) (lf 136355549880550) (lf 136355549880550)) (lf 3359079)) (node (node (lf 87046200935750735069642768) (lf 9371927868729675431980) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13758980237) (lf 9371909871923351961676) (lf 13758980237) (lf 13758980237)) (node (lf 2023635) (lf 1071965575314260038) (lf 2023635) (lf 2023635)) (lf 589831)) (node (node (lf 90067113590792198824411146) (lf 1008926169741606964) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14430134471) (lf 9372063008604333998182) (lf 14430134471) (lf 14430134471)) (lf 3195139) (lf 100065759117336)))) (node (node (node (node (lf 286739) (lf 8486457120597125791768) (lf 286739) (lf 286739)) (node (lf 97318390292621) (lf 1080992560946430004) (lf 97318390292621) (lf 97318390292621)) (node (lf 136354475983060) (lf 104465953177608) (lf 136354475983060) (lf 136354475983060)) (lf 3293453)) (node (node (lf 14161191059) (lf 426024) (lf 14161191059) (lf 14161191059)) (node (lf 7010591510958326464662) (lf 9150566947541339553850) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15772442787) (lf 127555698065428) (lf 15772442787) (lf 15772442787)) (lf 3424585)) (node (node (lf 85231410240267290920763402) (lf 94562832252972) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 15302492354) (lf 131957099724906) (lf 15302492354) (lf 15302492354)) (node (lf 1957999) (lf 7305703377987562766374) (lf 1957999) (lf 1957999)) (lf 3506545)) (node (node (lf 12013854883) (lf 1026922976333217844) (lf 12013854883) (lf 12013854883)) (node (lf 53331750363153) (lf 9371927891819419615318) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130743) (lf 1071984269562069086) (lf 16712130743) (lf 16712130743)) (lf 123151745351691))) (node (node (node (lf 22541666164741) (lf 10469310492) (lf 22541666164741) (lf 22541666164741)) (node (lf 7449600047) (lf 128655075131446) (lf 7449600047) (lf 7449600047)) (node (lf 122060489244874) (lf 6051198665889813790732) (lf 122060489244874) (lf 122060489244874)) (lf 3326231)) (node (node (lf 86321931657363) (lf 13690830888) (lf 86321931657363) (lf 86321931657363)) (node (lf 34638576050203) (lf 117661435084876) (lf 34638576050203) (lf 34638576050203)) (node (lf 13208400242012121219110) (lf 127555698081814) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3391829)) (node (node (lf 1946378261) (lf 102266124582956) (lf 1946378261) (lf 1946378261)) (node (lf 180324806475784) (lf 1053959967663112264) (lf 180324806475784) (lf 180324806475784)) (node (lf 140203773485287) (lf 1044931881982099498) (lf 140203773485287) (lf 140203773485287)) (lf 3416479)) (node (node (lf 11544076450) (lf 119852807815220) (lf 11544076450) (lf 11544076450)) (node (lf 14698586323) (lf 8855446081551400173658) (lf 14698586323) (lf 14698586323)) (lf 16712130793) (lf 1144034160575987723))) (node (node (node (lf 81000834017453136196747268) (lf 1080949679992504348) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1466419) (lf 9150593966940080570422) (lf 1466419) (lf 1466419)) (node (lf 123710025195735) (lf 7453205258689818394636) (lf 123710025195735) (lf 123710025195735)) (lf 3260711)) (node (node (lf 84023517438318590189256710) (lf 1080976068271767592) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1423169371576303644) (lf 136353669906516) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 9076870068535266394278) (lf 828753601639006240) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342687)) (node (node (lf 2080595991) (lf 139649520484396) (lf 2080595991) (lf 2080595991)) (node (lf 129207314784459) (lf 1144040757645852744) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175145137) (lf 1044943977012838448) (lf 16175145137) (lf 16175145137)) (lf 116553870016519)) (node (node (lf 15436406946) (lf 1035944469373550644) (lf 15436406946) (lf 15436406946)) (node (lf 14295916693) (lf 8634112177562782056544) (lf 14295916693) (lf 14295916693)) (lf 140204310388959) (lf 10200875032))) (node (node (node (lf 3288473609) (lf 139648446742556) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 131953878499386) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843409) (lf 1044949472155140108) (lf 1843409) (lf 1843409)) (lf 3522871)) (node (node (lf 18143619751945) (lf 1035951066443415592) (lf 18143619751945) (lf 18143619751945)) (node (lf 5570617411) (lf 139652607492186) (lf 5570617411) (lf 5570617411)) (node (lf 61030076801067) (lf 7305658340891777351716) (lf 61030076801067) (lf 61030076801067)) (lf 3359083)) (node (node (lf 123156108116120) (lf 9150620983040286703660) (lf 123156108116120) (lf 123156108116120)) (node (lf 1712327) (lf 9150593979034708475980) (lf 1712327) (lf 1712327)) (node (lf 1728691) (lf 127557308973136) (lf 1728691) (lf 1728691)) (lf 14227767303)) (node (node (lf 129205167038635) (lf 1117012562409111604) (lf 129205167038635) (lf 129205167038635)) (node (lf 14967038103) (lf 127552744161288) (lf 14967038103) (lf 14967038103)) (lf 3318163) (lf 116558433779736)))) (node (node (node (node (lf 1335443) (lf 8265105198911463276568) (lf 1335443) (lf 1335443)) (node (lf 96768634470540) (lf 1144046255204073524) (lf 96768634470540) (lf 96768634470540)) (node (lf 136354475983000) (lf 15570763784) (lf 136354475983000) (lf 136354475983000)) (lf 3244303)) (node (node (lf 12013756563) (lf 123151745187880) (lf 12013756563) (lf 12013756563)) (node (lf 9076653869361651826838) (lf 13690830920) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 195719848542244) (lf 1044957169273520148) (lf 195719848542244) (lf 195719848542244)) (lf 3195211)) (node (node (lf 120407060603027) (lf 981879282806980652) (lf 120407060603027) (lf 120407060603027)) (node (lf 47833655337027) (lf 139654083887216) (lf 47833655337027) (lf 47833655337027)) (node (lf 69826572574823) (lf 909828290939273254) (lf 69826572574823) (lf 69826572574823)) (lf 3473779)) (node (node (lf 8338730055520019054755) (lf 14227767348) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12396716473473078755344) (lf 9150593984532266614870) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 16577781975) (lf 981896874993221643))) (node (node (node (lf 79791760533807327459983364) (lf 1008892084880736284) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 62125695672361) (lf 963870381587365942) (lf 62125695672361) (lf 62125695672361)) (node (lf 1826911) (lf 828743704692031500) (lf 1826911) (lf 1826911)) (lf 3244315)) (node (node (lf 85772108734610) (lf 15033172008) (lf 85772108734610) (lf 85772108734610)) (node (lf 105015911211163) (lf 126457528238156) (lf 105015911211163) (lf 105015911211163)) (node (lf 131407277777095) (lf 1044949472826228758) (lf 131407277777095) (lf 131407277777095)) (lf 3539285)) (node (node (lf 88521223397517) (lf 9371783753541599313964) (lf 88521223397517) (lf 88521223397517)) (node (lf 58829040083011) (lf 1026940568519524424) (lf 58829040083011) (lf 58829040083011)) (node (lf 1144046262788374758) (lf 1071957877793341482) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 3441023)) (node (node (lf 15302230181) (lf 136347495497780) (lf 15302230181) (lf 15302230181)) (node (lf 14430134467) (lf 9150612001129799385178) (lf 14430134467) (lf 14430134467)) (lf 2039993) (lf 1144039658134208523))) (node (node (node (lf 13691617421) (lf 102265050841116) (lf 13691617421) (lf 13691617421)) (node (lf 12550856883) (lf 9371999931821271629878) (lf 12550856883) (lf 12550856883)) (node (lf 140202699612375) (lf 7453232280287582666764) (lf 140202699612375) (lf 140202699612375)) (lf 3457321)) (node (node (lf 118207768879251) (lf 1035944469373550632) (lf 118207768879251) (lf 118207768879251)) (node (lf 69823216672815) (lf 125358687682646) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076870067985174806694) (lf 855785095008075808) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473761)) (node (node (lf 6375596055) (lf 8043699245025388494892) (lf 6375596055) (lf 6375596055)) (node (lf 1053962173263995074) (lf 1117024657037197384) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 974947) (lf 891817192172601406) (lf 974947) (lf 974947)) (lf 11543085067)) (node (node (lf 26940786663461) (lf 1144030862041055284) (lf 26940786663461) (lf 26940786663461)) (node (lf 52232641470487) (lf 8855491120846208843872) (lf 52232641470487) (lf 52232641470487)) (lf 2089201) (lf 774702702281457688))) (node (node (node (lf 5436219409) (lf 8412670146501176623132) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091751) (lf 1116994970222919738) (lf 105015777091751) (lf 105015777091751)) (node (lf 1859683) (lf 828747003763834900) (lf 1859683) (lf 1859683)) (lf 3162431)) (node (node (lf 101715094462613) (lf 1144037459110920232) (lf 101715094462613) (lf 101715094462613)) (node (lf 1728707) (lf 131956428636256) (lf 1728707) (lf 1728707)) (node (lf 1630363545429098538) (lf 1044931881579446308) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3506539)) (node (node (lf 1335331) (lf 9372062976718496792620) (lf 1335331) (lf 1335331)) (node (lf 1827019) (lf 9372062994310682837068) (lf 1827019) (lf 1827019)) (node (lf 8121147495) (lf 130857454469230) (lf 8121147495) (lf 8121147495)) (lf 14630469643)) (node (node (lf 128655344107691) (lf 1053965465221333044) (lf 128655344107691) (lf 128655344107691)) (node (lf 118211661586583) (lf 891795194289242120) (lf 118211661586583) (lf 118211661586583)) (lf 3514795) (lf 125354526933016))))) (node (node (node (node (node (lf 90117) (lf 918817891968155672) (lf 90117) (lf 90117)) (node (lf 3288703019) (lf 1080989262411497524) (lf 3288703019) (lf 3288703019)) (node (lf 16711950551) (lf 101166075904008) (lf 16711950551) (lf 16711950551)) (lf 3227913)) (node (node (lf 5570207763) (lf 8855419025868775440412) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669463) (lf 8265105217603160948794) (lf 135802102669463) (lf 135802102669463)) (node (lf 15772459235) (lf 1044926382947483668) (lf 15772459235) (lf 15772459235)) (lf 3162439)) (node (node (lf 101715631349909) (lf 1080992560946429992) (lf 101715631349909) (lf 101715631349909)) (node (lf 14161633475) (lf 131956697071716) (lf 14161633475) (lf 14161633475)) (node (lf 131407411765419) (lf 1071957877390688292) (lf 131407411765419) (lf 131407411765419)) (lf 3309935)) (node (node (lf 6644097059) (lf 1008906378532012084) (lf 6644097059) (lf 6644097059)) (node (lf 1071978771065159878) (lf 9372062998708729348180) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8523800631) (lf 1044957172628963398) (lf 8523800631) (lf 8523800631)) (lf 15704342535))) (node (node (node (lf 1409359877) (lf 8412724187497681911832) (lf 1409359877) (lf 1409359877)) (node (lf 4228259887) (lf 112162400469046) (lf 4228259887) (lf 4228259887)) (node (lf 52232909840411) (lf 999913472794427400) (lf 52232909840411) (lf 52232909840411)) (lf 3227925)) (node (node (lf 29139004497941) (lf 12214255656) (lf 29139004497941) (lf 29139004497941)) (node (lf 136351858475160) (lf 15301640264) (lf 136351858475160) (lf 136351858475160)) (node (lf 15369789605) (lf 828752501456273430) (lf 15369789605) (lf 15369789605)) (lf 3440973)) (node (node (lf 119859250954395) (lf 1144008871808237612) (lf 119859250954395) (lf 119859250954395)) (node (lf 12027736550504451858438) (lf 1117004865827602504) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 13503521126143666995246) (lf 1044939578295173158) (lf 13503521126143666995246) (lf 13503521126143666995246)) (lf 3424633)) (node (node (lf 55528357437477) (lf 15435874356) (lf 55528357437477) (lf 55528357437477)) (node (lf 1728595) (lf 9150639020528540401750) (lf 1728595) (lf 1728595)) (lf 25233924214) (lf 1144030862041055243))) (node (node (node (lf 352267) (lf 819740897712701468) (lf 352267) (lf 352267)) (node (lf 11216124826914795126800) (lf 9150503894947532996662) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53332690001951) (lf 8191020978444014092300) (lf 53332690001951) (lf 53332690001951)) (lf 3244321)) (node (node (lf 1237015) (lf 17046683688) (lf 1237015) (lf 1237015)) (node (lf 102816283967642) (lf 117661971955796) (lf 102816283967642) (lf 102816283967642)) (node (lf 131407143526599) (lf 828759098794573850) (lf 131407143526599) (lf 131407143526599)) (lf 3359067)) (node (node (lf 87971467575436) (lf 119858310889516) (lf 87971467575436) (lf 87971467575436)) (node (lf 12175328519691929477130) (lf 1144034160575987784) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 1657386792661942320) (lf 855785096081817648) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 85764591550471)) (node (node (lf 88858040197222780681601030) (lf 1080976068271767604) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1744981) (lf 9150639022727563657306) (lf 1744981) (lf 1744981)) (lf 1720444884563640382) (lf 8043483061248158040088))) (node (node (node (lf 385031) (lf 119857237147676) (lf 385031) (lf 385031)) (node (lf 837769598262853778) (lf 116560715481146) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 53332689952801) (lf 1044931879968833548) (lf 53332689952801) (lf 53332689952801)) (lf 3178801)) (node (node (lf 963870386017198226) (lf 1053959967663112232) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 12819316918) (lf 139652339056726) (lf 12819316918) (lf 12819316918)) (node (lf 1117024664621465828) (lf 1071957877122252832) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3424613)) (node (node (lf 53328528777233) (lf 8265123224305089069100) (lf 53328528777233) (lf 53328528777233)) (node (lf 182524098199564) (lf 8412679180088710447180) (lf 182524098199564) (lf 182524098199564)) (node (lf 679987) (lf 1071961177267748926) (lf 679987) (lf 679987)) (lf 12214255627)) (node (node (lf 1333091880732491784) (lf 1080981565829988404) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12618104422856248672278) (lf 9372063005305799114848) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 139654621692128) (lf 1035911484024455192)))) (node (node (node (node (lf 155659) (lf 8265060162915189489688) (lf 155659) (lf 155659)) (node (lf 26941055082509) (lf 1080990361923141684) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101239449) (lf 127554757672968) (lf 15101239449) (lf 15101239449)) (lf 3178765)) (node (node (lf 10134659219) (lf 954857684640038952) (lf 10134659219) (lf 10134659219)) (node (lf 105015642742935) (lf 9371909862027747311674) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504007363) (lf 855785094202769428) (lf 15504007363) (lf 15504007363)) (lf 3293511)) (node (node (lf 828750302635278484) (lf 1144050653250650152) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15369674947) (lf 131956831289446) (lf 15369674947) (lf 15369674947)) (node (lf 130857655943338) (lf 828755801064947750) (lf 130857655943338) (lf 130857655943338)) (lf 3441009)) (node (node (lf 12013838499) (lf 1144014369366392884) (lf 12013838499) (lf 12013838499)) (node (lf 62128917192781) (lf 8634058128869695373398) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114800375) (lf 1044957173300052048) (lf 17114800375) (lf 17114800375)) (lf 17046683659))) (node (node (node (lf 188423) (lf 9150620972045170425880) (lf 188423) (lf 188423)) (node (lf 7449468971) (lf 123157516910646) (lf 7449468971) (lf 7449468971)) (node (lf 1558295504352788506) (lf 5534689831825006821388) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227927)) (node (node (lf 83417800140907063963435012) (lf 1053944574500093992) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 16643981384) (lf 1531963) (lf 1531963)) (node (lf 61029808365639) (lf 909828289865531414) (lf 61029808365639) (lf 61029808365639)) (lf 3244369)) (node (node (lf 18143888236557) (lf 8264961094718503436332) (lf 18143888236557) (lf 18143888236557)) (node (lf 126458200121538) (lf 981902372551442504) (lf 126458200121538) (lf 126458200121538)) (node (lf 132507192090855) (lf 1044949473899970598) (lf 132507192090855) (lf 132507192090855)) (lf 3539321)) (node (node (lf 55528357404677) (lf 17046683700) (lf 55528357404677) (lf 55528357404677)) (node (lf 5839151123) (lf 8412724223781565628506) (lf 5839151123) (lf 5839151123)) (lf 16712130793) (lf 1008926169741606923))) (node (node (node (lf 81000833945388945089052676) (lf 1008892084880834588) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16107577516) (lf 9150548930943806783542) (lf 16107577516) (lf 16107577516)) (node (lf 12913288357932669026334) (lf 6272586616372495335436) (lf 12913288357932669026334) (lf 12913288357932669026334)) (lf 3162407)) (node (node (lf 47832447000599) (lf 981896874993221672) (lf 47832447000599) (lf 47832447000599)) (node (lf 434221) (lf 126458065109076) (lf 434221) (lf 434221)) (node (lf 131407143297191) (lf 8191210137324945391642) (lf 131407143297191) (lf 131407143297191)) (lf 3490139)) (node (node (lf 2214846487) (lf 128654404042796) (lf 2214846487) (lf 2214846487)) (node (lf 15772262603) (lf 1053968763756265544) (lf 15772262603) (lf 15772262603)) (node (lf 16175194321) (lf 127555698294832) (lf 16175194321) (lf 16175194321)) (lf 327687)) (node (node (lf 88859811120685952352403462) (lf 981901273039798324) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 186922681647124) (lf 9372063002007264231514) (lf 186922681647124) (lf 186922681647124)) (lf 17114783935) (lf 9371648634557661675544))) (node (node (node (lf 3288473613) (lf 128653330300956) (lf 3288473613) (lf 3288473613)) (node (lf 34638307680295) (lf 125356808634426) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101321425) (lf 7674755338759085572108) (lf 15101321425) (lf 15101321425)) (lf 3506485)) (node (node (lf 18143619768341) (lf 1117012562409111592) (lf 18143619768341) (lf 18143619768341)) (node (lf 139650796044470) (lf 128657491050586) (lf 139650796044470) (lf 139650796044470)) (node (lf 136355549880548) (lf 1044957170078826528) (lf 136355549880548) (lf 136355549880548)) (lf 3408231)) (node (node (lf 10625756950164884619280) (lf 8412724198492798189612) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 14027432077) (lf 8265123241897275113548) (lf 14027432077) (lf 14027432077)) (node (lf 2023603) (lf 936859785516154954) (lf 2023603) (lf 2023603)) (lf 589835)) (node (node (lf 90068884478223274941366282) (lf 1026940568519524404) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134423) (lf 9372063010803357253738) (lf 14430134423) (lf 14430134423)) (lf 3227907) (lf 102264782405656)))) (node (node (node (node (lf 548883) (lf 8855392002071987912728) (lf 548883) (lf 548883)) (node (lf 95119232770189) (lf 1117021358502264884) (lf 95119232770189) (lf 95119232770189)) (node (lf 123159665344664) (lf 108863999754248) (lf 123159665344664) (lf 123159665344664)) (lf 3326221)) (node (node (lf 10403111059) (lf 112155286732840) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651925158) (lf 9371927876426256826426) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8634112179769926238370) (lf 1071957876316946452) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3457353)) (node (node (lf 85232590831888008332066826) (lf 918828887084269612) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15302557890) (lf 136355146301546) (lf 15302557890) (lf 15302557890)) (node (lf 62129856929895) (lf 1044931881713664038) (lf 62129856929895) (lf 62129856929895)) (lf 3359091)) (node (node (lf 15235080355) (lf 1144016568389681204) (lf 15235080355) (lf 15235080355)) (node (lf 62128917192721) (lf 8486511197877514797142) (lf 62128917192721) (lf 62128917192721)) (lf 17114783975) (lf 128649974579211))) (node (node (node (lf 40133852209157) (lf 918820090991149084) (lf 40133852209157) (lf 40133852209157)) (node (lf 1450033) (lf 131953610063926) (lf 1450033) (lf 1450033)) (node (lf 122060489244826) (lf 6124985642184786214924) (lf 122060489244826) (lf 122060489244826)) (lf 3490073)) (node (node (lf 117108257235091) (lf 14227767336) (lf 117108257235091) (lf 117108257235091)) (node (lf 11584834533905444192282) (lf 119860458373196) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 13208400242012120989734) (lf 1071957876451164182) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3424597)) (node (node (lf 18143888187405) (lf 7822257251347178405932) (lf 18143888187405) (lf 18143888187405)) (node (lf 1477224663142154248) (lf 1117010363385823304) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 16040943847) (lf 855785095679164458) (lf 16040943847) (lf 16040943847)) (lf 3359103)) (node (node (lf 125355869642914) (lf 123151745351732) (lf 125355869642914) (lf 125355869642914)) (node (lf 14295916739) (lf 9150593986731289870426) (lf 14295916739) (lf 14295916739)) (lf 16712130745) (lf 1053965465221333003))) (node (node (node (lf 112711552966797) (lf 1144000075715215388) (lf 112711552966797) (lf 112711552966797)) (node (lf 3691421747) (lf 9371954895824997842998) (lf 3691421747) (lf 3691421747)) (node (lf 15101321435) (lf 1044923083875680268) (lf 15101321435) (lf 15101321435)) (lf 3309863)) (node (node (lf 84023517546408279848181766) (lf 1117004865827602472) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1564735) (lf 139652204838996) (lf 1564735) (lf 1564735)) (node (lf 8781695141208057757862) (lf 1044926383752790048) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375457)) (node (node (lf 4228112411) (lf 981879282807144492) (lf 4228112411) (lf 4228112411)) (node (lf 14698504387) (lf 1080992560946430024) (lf 14698504387) (lf 14698504387)) (node (lf 132506789224625) (lf 1044949474571059248) (lf 132506789224625) (lf 132506789224625)) (lf 128649974317063)) (node (node (lf 126456052375714) (lf 1053958868151468084) (lf 126456052375714) (lf 126456052375714)) (node (lf 1745045) (lf 8855473106447699329120) (lf 1745045) (lf 1745045)) (lf 140203773386943) (lf 954846689523728408))) (node (node (node (lf 5435957257) (lf 1116978477548503068) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 136351925076026) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101206689) (lf 1044957168736649228) (lf 15101206689) (lf 15101206689)) (lf 3391803)) (node (node (lf 1261021641035644936) (lf 1053965465221333032) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 6644359235) (lf 125359358771296) (lf 6644359235) (lf 6644359235)) (node (lf 61030076604459) (lf 1044926384021225508) (lf 61030076604459) (lf 61030076604459)) (lf 3391851)) (node (node (lf 15033704604) (lf 9371981911925203976236) (lf 15033704604) (lf 15033704604)) (node (lf 1827025) (lf 9371954907919625748556) (lf 1827025) (lf 1827025)) (node (lf 135255098540210) (lf 1071971072872398928) (lf 135255098540210) (lf 135255098540210)) (lf 14227767307)) (node (node (lf 129205167022243) (lf 1144034160575987764) (lf 129205167022243) (lf 129205167022243)) (node (lf 16577650887) (lf 101165002031112) (lf 16577650887) (lf 16577650887)) (lf 3350935) (lf 117657945423896)))) (node (node (node (node (lf 1597587) (lf 8412679151501408124952) (lf 1597587) (lf 1597587)) (node (lf 95119165653132) (lf 1144050653250650164) (lf 95119165653132) (lf 95119165653132)) (node (lf 136354475966616) (lf 130854232637448) (lf 136354475966616) (lf 136354475966616)) (lf 3260687)) (node (node (lf 14161240211) (lf 126450682724392) (lf 14161240211) (lf 14161240211)) (node (lf 9076653868811560468630) (lf 14227767368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 195719848542244) (lf 7010456384819777716246) (lf 195719848542244) (lf 195719848542244)) (lf 3260747)) (node (node (lf 120409073885339) (lf 1008900880973856812) (lf 120409073885339) (lf 120409073885339)) (node (lf 56630687899719) (lf 139654620758136) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129856897071) (lf 936849888703545382) (lf 62129856897071) (lf 62129856897071)) (lf 3506547)) (node (node (lf 1351717) (lf 14362001460) (lf 1351717) (lf 1351717)) (node (lf 12396716473473078722576) (lf 8634103164865969160278) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 16577781943) (lf 1008918473160097803))) (node (node (node (lf 79791760605864921497911300) (lf 1035913683047612444) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 62125695672337) (lf 981884780365283382) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332690034775) (lf 7010429357724455305228) (lf 53332690034775) (lf 53332690034775)) (lf 3277083)) (node (node (lf 954848893111279762) (lf 15301640232) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 102816351084699) (lf 128656551526476) (lf 102816351084699) (lf 102816351084699)) (node (lf 131407277777063) (lf 1044957169407737878) (lf 131407277777063) (lf 131407277777063)) (lf 3359063)) (node (node (lf 86322065875085) (lf 11543314476) (lf 86322065875085) (lf 86322065875085)) (node (lf 58829979623499) (lf 1035947767908483144) (lf 58829979623499) (lf 58829979623499)) (node (lf 1974385) (lf 1044939578563608618) (lf 1974385) (lf 1974385)) (lf 3473791)) (node (node (lf 1368103) (lf 139646433034292) (lf 1368103) (lf 1368103)) (node (lf 14430134419) (lf 9371972930014716657754) (lf 14430134419) (lf 14430134419)) (lf 16712016057) (lf 1080992560946429963))) (node (node (node (lf 139275) (lf 10469572636) (lf 139275) (lf 139275)) (node (lf 12282388643) (lf 9150666024534118629430) (lf 12282388643) (lf 12282388643)) (node (lf 17114587355) (lf 1044926382410612748) (lf 17114587355) (lf 17114587355)) (lf 3195179)) (node (node (lf 118209782161559) (lf 1053958868151468072) (lf 118209782161559) (lf 118209782161559)) (node (lf 69823216672799) (lf 126458199326806) (lf 69823216672799) (lf 69823216672799)) (node (lf 132506789404901) (lf 891813892027105312) (lf 132506789404901) (lf 132506789404901)) (lf 3490145)) (node (node (lf 6375858207) (lf 9150503889449974857772) (lf 6375858207) (lf 6375858207)) (node (lf 1679437) (lf 1144046255204073544) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 909831590682116158) (lf 974931) (lf 974931)) (lf 425991)) (node (node (lf 22542605918217) (lf 981902372551442484) (lf 22542605918217) (lf 22542605918217)) (node (lf 65427317907527) (lf 9150639026026098540640) (lf 65427317907527) (lf 65427317907527)) (lf 2089185) (lf 94568200896536))) (node (node (node (lf 1204243) (lf 8486457122796149047324) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 7896125300132025040954) (lf 105015777091735) (lf 105015777091735)) (node (lf 6913040483) (lf 828750302298767380) (lf 6913040483) (lf 6913040483)) (lf 3277119)) (node (node (lf 10268893333) (lf 1053968763756265512) (lf 10268893333) (lf 10268893333)) (node (lf 1859779) (lf 136354475212896) (lf 1859779) (lf 1859779)) (node (lf 1630363545428901930) (lf 855785095276511268) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3162479)) (node (node (lf 2617548835) (lf 12214255668) (lf 2617548835) (lf 2617548835)) (node (lf 1958091) (lf 8634103163766457532500) (lf 1958091) (lf 1958091)) (node (lf 8121147479) (lf 1044943977952362558) (lf 8121147479) (lf 8121147479)) (lf 15033171979)) (node (node (lf 1053944578930204834) (lf 1080987063388209204) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 9076798001593970114710) (lf 127553415331848) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3547567) (lf 128653061865496))))) (node (node (node (node (node (lf 155653) (lf 1008889885857742872) (lf 155653) (lf 155653)) (node (lf 26941055131661) (lf 1117018059967332404) (lf 26941055131661) (lf 26941055131661)) (node (lf 15101255833) (lf 127554354970632) (lf 15101255833) (lf 15101255833)) (lf 3260681)) (node (node (lf 1812127763) (lf 8855464061865049227292) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841255) (lf 8412679170193105797178) (lf 105015642841255) (lf 105015642841255)) (node (lf 15369789635) (lf 8191120062033862934548) (lf 15369789635) (lf 15369789635)) (lf 3211591)) (node (node (lf 10805780629) (lf 1117021358502264872) (lf 10805780629) (lf 10805780629)) (node (lf 15235375299) (lf 136354743648356) (lf 15235375299) (lf 15235375299)) (node (lf 129207851638955) (lf 7674755351953225105444) (lf 129207851638955) (lf 129207851638955)) (lf 3342703)) (node (node (lf 6644129827) (lf 1026920777309929524) (lf 6644129827) (lf 6644129827)) (node (lf 1712209) (lf 8265123247394833252438) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 1071984267951456326) (lf 7986798679) (lf 7986798679)) (lf 15704342539))) (node (node (node (lf 2483101701) (lf 8855446045267516456984) (lf 2483101701) (lf 2483101701)) (node (lf 7449485359) (lf 116560447045686) (lf 7449485359) (lf 7449485359)) (node (lf 1558297154224275530) (lf 127557308121096) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3277077)) (node (node (lf 46731190542357) (lf 12482723880) (lf 46731190542357) (lf 46731190542357)) (node (lf 136351858475160) (lf 15435874376) (lf 136351858475160) (lf 136351858475160)) (node (lf 15638241445) (lf 828753600967917590) (lf 15638241445) (lf 15638241445)) (lf 3457357)) (node (node (lf 119859250946194) (lf 100067101294636) (lf 119859250946194) (lf 119859250946194)) (node (lf 12027736550504384708614) (lf 1144026463994478664) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 13503584177088541573166) (lf 1044943976341749798) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3449251)) (node (node (lf 29139809902597) (lf 15704342580) (lf 29139809902597) (lf 29139809902597)) (node (lf 5839167571) (lf 9371999949413457674326) (lf 5839167571) (lf 5839167571)) (lf 25233924214) (lf 1008923970718318603))) (node (node (node (lf 614411) (lf 10469408796) (lf 614411) (lf 614411)) (node (lf 11216124826914795094032) (lf 8043744286519220420662) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 69825498701855) (lf 1044916486805815308) (lf 69825498701855) (lf 69825498701855)) (lf 3277089)) (node (node (lf 30238247673875) (lf 119852807815208) (lf 30238247673875) (lf 30238247673875)) (node (lf 483381) (lf 119860995244116) (lf 483381) (lf 483381)) (node (lf 131407143526567) (lf 855785094605422618) (lf 131407143526567) (lf 131407143526567)) (lf 3391835)) (node (node (lf 86321998758028) (lf 123156845821996) (lf 86321998758028) (lf 86321998758028)) (node (lf 12175328519691862294538) (lf 1035951066443415624) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 202317723467824) (lf 891813893100847152) (lf 202317723467824) (lf 202317723467824)) (lf 10469212167)) (node (node (lf 88859811084653856798556166) (lf 1117004865827602484) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 22817710162) (lf 9371999951612480929882) (lf 22817710162) (lf 22817710162)) (lf 1720444884563509310) (lf 8412417942723020161048))) (node (node (node (lf 9961448981879765155846) (lf 123155772080156) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 3557072917) (lf 117660227125306) (lf 3557072917) (lf 3557072917)) (node (lf 193520556818512) (lf 127555697999884) (lf 193520556818512) (lf 193520556818512)) (lf 3309873)) (node (node (lf 117659959230615) (lf 1117010363385823272) (lf 117659959230615) (lf 117659959230615)) (node (lf 139650796044470) (lf 123159932829786) (lf 139650796044470) (lf 139650796044470)) (node (lf 131957033582820) (lf 1044939577892519968) (lf 131957033582820) (lf 131957033582820)) (lf 3457381)) (node (node (lf 53328528744465) (lf 8634058105779951190060) (lf 53328528744465) (lf 53328528744465)) (node (lf 182524299550732) (lf 8634040108973627719756) (lf 182524299550732) (lf 182524299550732)) (node (lf 1666396739890462770) (lf 999907981276201030) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 12482723847)) (node (node (lf 1400875) (lf 1117010363385823284) (lf 1400875) (lf 1400875)) (node (lf 12618104422856248573974) (lf 9372063007504822370404) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3162371) (lf 1080947480969248792)))) (node (node (node (node (lf 286731) (lf 8855355973274968883224) (lf 286731) (lf 286731)) (node (lf 3288702989) (lf 1117019159478976564) (lf 3288702989) (lf 3288702989)) (node (lf 16711852185) (lf 101166881308680) (lf 16711852185) (lf 16711852185)) (lf 3195149)) (node (node (lf 10403094675) (lf 1008900880973791272) (lf 10403094675) (lf 10403094675)) (node (lf 135802505322663) (lf 8265123232001670463546) (lf 135802505322663) (lf 135802505322663)) (node (lf 15504007331) (lf 909828289731313684) (lf 15504007331) (lf 15504007331)) (lf 3342663)) (node (node (lf 1269787) (lf 819749693805723692) (lf 1269787) (lf 1269787)) (node (lf 15369674957) (lf 136354877866086) (lf 15369674957) (lf 15369674957)) (node (lf 129207784521898) (lf 1044928583178731558) (lf 129207784521898) (lf 129207784521898)) (lf 3457393)) (node (node (lf 15235063971) (lf 12482723892) (lf 15235063971) (lf 15235063971)) (node (lf 53331750395921) (lf 8855419057754612645974) (lf 53331750395921) (lf 53331750395921)) (node (lf 16712130791) (lf 8781650092559614853200) (lf 16712130791) (lf 16712130791)) (lf 112155286896651))) (node (node (node (lf 319495) (lf 774704900767809564) (lf 319495) (lf 319495)) (node (lf 4228243495) (lf 125356540198966) (lf 4228243495) (lf 4228243495)) (node (lf 12765570287405265141786) (lf 5682263784414951669772) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3277079)) (node (node (lf 83418980732527781374738436) (lf 1080966172666970152) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4228341803) (lf 17046683720) (lf 4228341803) (lf 4228341803)) (node (lf 61029808136231) (lf 936849887629803542) (lf 61029808136231) (lf 61029808136231)) (lf 3342673)) (node (node (lf 2214830107) (lf 8633895976193365557292) (lf 2214830107) (lf 2214830107)) (node (lf 44535120453641) (lf 1008923970718318664) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194347) (lf 1044957170481479718) (lf 16175194347) (lf 16175194347)) (lf 3187075)) (node (node (lf 88255274378863047984037892) (lf 112155286896692) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6107586579) (lf 8486511200076538052698) (lf 6107586579) (lf 6107586579)) (lf 2040055) (lf 1053962166686400523))) (node (node (node (lf 81000834017446539126980612) (lf 1026906483658752028) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1966257) (lf 9371909859828724056118) (lf 1966257) (lf 1966257)) (node (lf 12913288357932668993566) (lf 828747003226963980) (lf 12913288357932668993566) (lf 12913288357932668993566)) (lf 3211559)) (node (node (lf 47832447049751) (lf 1008918473160097832) (lf 47832447049751) (lf 47832447049751)) (node (lf 434205) (lf 128657088397396) (lf 434205) (lf 434205)) (node (lf 135805189808295) (lf 8191264180520473935898) (lf 135805189808295) (lf 135805189808295)) (lf 3277151)) (node (node (lf 4228128799) (lf 131952938975276) (lf 4228128799) (lf 4228128799)) (node (lf 120410282221763) (lf 1080990361923141704) (lf 120410282221763) (lf 120410282221763)) (node (lf 16175194289) (lf 1071957878195994672) (lf 16175194289) (lf 16175194289)) (lf 327691)) (node (node (lf 127005875298467) (lf 1008922871206674484) (lf 127005875298467) (lf 127005875298467)) (node (lf 22817710100) (lf 9150612004428334268512) (lf 22817710100) (lf 22817710100)) (lf 17114718399) (lf 774702701744554008))) (node (node (node (lf 5435957261) (lf 131951865233436) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 126456320278586) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843423) (lf 8191264172823892541452) (lf 1843423) (lf 1843423)) (lf 3522869)) (node (node (lf 13745439023113) (lf 1144034160575987752) (lf 13745439023113) (lf 13745439023113)) (node (lf 1597507) (lf 131956025983066) (lf 1597507) (lf 1597507)) (node (lf 1925227) (lf 1071984265401319456) (lf 1925227) (lf 1925227)) (lf 3424615)) (node (node (lf 123705863938201) (lf 8486511174787770613804) (lf 123705863938201) (lf 123705863938201)) (node (lf 114362968260748) (lf 8855419052257054507084) (lf 114362968260748) (lf 114362968260748)) (node (lf 1859795) (lf 127556906319946) (lf 1859795) (lf 1859795)) (lf 13690830855)) (node (node (lf 102815948431523) (lf 1053962166686400564) (lf 102815948431523) (lf 102815948431523)) (node (lf 14967038151) (lf 666609712007053320) (lf 14967038151) (lf 14967038151)) (lf 3260675) (lf 10201137176)))) (node (node (node (node (lf 548899) (lf 9371900836136794882072) (lf 548899) (lf 548899)) (node (lf 97318390243469) (lf 1144042956669141044) (lf 97318390243469) (lf 97318390243469)) (node (lf 1117015867253227672) (lf 114361557975048) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 3162383)) (node (node (lf 12013723795) (lf 116553870114856) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651925142) (lf 9371954898024021098554) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1876069) (lf 1044943975133790228) (lf 1876069) (lf 1876069)) (lf 3490121)) (node (node (lf 85232590957989897410068490) (lf 954857684640104492) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15302557900) (lf 139653681234026) (lf 15302557900) (lf 15302557900)) (node (lf 69826572574827) (lf 855785095410728998) (lf 69826572574827) (lf 69826572574827)) (lf 3391859)) (node (node (lf 12013887651) (lf 589876) (lf 12013887651) (lf 12013887651)) (node (lf 12396644407632368042000) (lf 8634085150467459645526) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 17114783959) (lf 139646433034247))) (node (node (node (lf 40134926082057) (lf 954848888546983964) (lf 40134926082057) (lf 40134926082057)) (node (lf 62125695688745) (lf 136351656640566) (lf 62125695688745) (lf 62125695688745)) (node (lf 122060489179290) (lf 6272559594774731063308) (lf 122060489179290) (lf 122060489179290)) (lf 3162395)) (node (node (lf 117108525670547) (lf 14362001448) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015911276715) (lf 123158993305676) (lf 105015911276715) (lf 105015911276715)) (node (lf 128108608643271) (lf 8191210135125922136086) (lf 128108608643271) (lf 128108608643271)) (lf 3473749)) (node (node (lf 2214830101) (lf 8412553061706957799468) (lf 2214830101) (lf 2214830101)) (node (lf 180325276262408) (lf 1144031961552699464) (lf 180325276262408) (lf 180325276262408)) (node (lf 17114718443) (lf 999900283755282474) (lf 17114718443) (lf 17114718443)) (lf 3383707)) (node (node (lf 15302172834) (lf 128649974579252) (lf 15302172834) (lf 15302172834)) (node (lf 14295916691) (lf 9371954915616207143002) (lf 14295916691) (lf 14295916691)) (lf 2040041) (lf 1080987063388209163))) (node (node (node (lf 11544002701) (lf 100066027552796) (lf 11544002701) (lf 11544002701)) (node (lf 3959857203) (lf 9371972910223507357750) (lf 3959857203) (lf 3959857203)) (node (lf 15101321431) (lf 828752500785184780) (lf 15101321431) (lf 15101321431)) (lf 3326247)) (node (node (lf 84023517546408279781031942) (lf 1144026463994478632) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576148527) (lf 119861129461846) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076843046387410583718) (lf 828759099197227040) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408225)) (node (node (lf 6375596059) (lf 1116987273641525292) (lf 6375596059) (lf 6375596059)) (node (lf 15772377291) (lf 1117021358502264904) (lf 15772377291) (lf 15772377291)) (node (lf 16174948529) (lf 1044957171152568368) (lf 16174948529) (lf 16174948529)) (lf 139646432772103)) (node (node (lf 15436529831) (lf 1080980466318344244) (lf 15436529831) (lf 15436529831)) (node (lf 1761367) (lf 9150621011627589025888) (lf 1761367) (lf 1761367)) (lf 1148553160883421374) (lf 1026904284635398168))) (node (node (node (lf 3288604689) (lf 1144000075715379228) (lf 3288604689) (lf 3288604689)) (node (lf 11437512780695877238806) (lf 139650460008506) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1843361) (lf 828744804740546580) (lf 1843361) (lf 1843361)) (lf 3178813)) (node (node (lf 1261025489527685128) (lf 1080987063388209192) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1630403) (lf 126458870415456) (lf 1630403) (lf 1630403)) (node (lf 58830516477995) (lf 828759099465662500) (lf 58830516477995) (lf 58830516477995)) (lf 3441003)) (node (node (lf 15033704600) (lf 9150638997438796218412) (lf 15033704600) (lf 15033704600)) (node (lf 1958097) (lf 9150639015030982262860) (lf 1958097) (lf 1958097)) (node (lf 2023543) (lf 127558248497246) (lf 2023543) (lf 2023543)) (lf 14362001419)) (node (node (lf 102266125508770) (lf 1026943867054456884) (lf 102266125508770) (lf 102266125508770)) (node (lf 14430036119) (lf 127553281097736) (lf 14430036119) (lf 14430036119)) (lf 3449251) (lf 119856968712216)))) (node (node (node (node (lf 1597603) (lf 9371909843336049639448) (lf 1597603) (lf 1597603)) (node (lf 96768634421388) (lf 102266795671606) (lf 96768634421388) (lf 96768634421388)) (node (lf 1794139) (lf 127556100014088) (lf 1794139) (lf 1794139)) (lf 3293455)) (node (node (lf 7748434236364146507923) (lf 128649974415400) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136901614297241) (lf 14362001480) (lf 136901614297241) (lf 136901614297241)) (node (lf 23891583012) (lf 8191048005539336503318) (lf 23891583012) (lf 23891583012)) (lf 3342667)) (node (node (lf 120409073868947) (lf 1026915279751774252) (lf 120409073868947) (lf 120409073868947)) (node (lf 56630687883331) (lf 954875276826345544) (lf 56630687883331) (lf 56630687883331)) (node (lf 69826438324327) (lf 999900283486847014) (lf 69826438324327) (lf 69826438324327)) (lf 3252619)) (node (node (lf 29139809902627) (lf 14630469684) (lf 29139809902627) (lf 29139809902627)) (node (lf 15101206733) (lf 9150611998930776129622) (lf 15101206733) (lf 15101206733)) (lf 16577650871) (lf 1053954470104891403))) (node (node (node (lf 79791760605869320014209030) (lf 1053928081825529884) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 62125695639569) (lf 1116992771199664182) (lf 62125695639569) (lf 62125695639569)) (node (lf 69825498701915) (lf 7305577262904345001996) (lf 69825498701915) (lf 69825498701915)) (lf 3326235)) (node (node (lf 116558434312338) (lf 15704342568) (lf 116558434312338) (lf 116558434312338)) (node (lf 104466155454634) (lf 131955086458956) (lf 104466155454634) (lf 104466155454634)) (node (lf 135805324288199) (lf 1071984264730230806) (lf 135805324288199) (lf 135805324288199)) (lf 3408215)) (node (node (lf 88521223348365) (lf 112161729380396) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829979607107) (lf 1053962166686400584) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129856716849) (lf 8191264189316566958122) (lf 62129856716849) (lf 62129856716849)) (lf 3506559)) (node (node (lf 30239321546787) (lf 954875276826345524) (lf 30239321546787) (lf 30239321546787)) (node (lf 14698569923) (lf 8855473103149164445786) (lf 14698569923) (lf 14698569923)) (lf 2089087) (lf 1144042956669141003))) (node (node (node (lf 253969) (lf 112160655638556) (lf 253969) (lf 253969)) (node (lf 12282388627) (lf 9372062982216054931510) (lf 12282388627) (lf 12282388627)) (node (lf 17114587351) (lf 828755799320117260) (lf 17114587351) (lf 17114587351)) (lf 3244331)) (node (node (lf 118209782145171) (lf 1117009263874179112) (lf 118209782145171) (lf 118209782145171)) (node (lf 11732412989545260630046) (lf 128657222615126) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 136904835916005) (lf 936849888300892192) (lf 136904835916005) (lf 136904835916005)) (lf 3514795)) (node (node (lf 1318945) (lf 8043735273822407524396) (lf 1318945) (lf 1318945)) (node (lf 44535388921869) (lf 1144050653250650184) (lf 44535388921869) (lf 44535388921869)) (node (lf 974899) (lf 936853188446388286) (lf 974899) (lf 974899)) (lf 425995)) (node (node (lf 26940786663433) (lf 1008923970718318644) (lf 26940786663433) (lf 26940786663433)) (node (lf 52232641372183) (lf 9371999954911015813216) (lf 52232641372183) (lf 52232641372183)) (lf 2040049) (lf 8412490000317058220056))) (node (node (node (lf 1543675923) (lf 8855392004271011168284) (lf 1543675923) (lf 1543675923)) (node (lf 135802505339063) (lf 9150503897146556252218) (lf 135802505339063) (lf 135802505339063)) (node (lf 7181475939) (lf 1044923084412551188) (lf 7181475939) (lf 7181475939)) (lf 3309887)) (node (node (lf 101715631349911) (lf 1080990361923141672) (lf 101715631349911) (lf 101715631349911)) (node (lf 13624729795) (lf 139653010145376) (lf 13624729795) (lf 13624729795)) (node (lf 1630361895557480490) (lf 891813892295540772) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3244399)) (node (node (lf 2885984291) (lf 954863182198259764) (lf 2885984291) (lf 2885984291)) (node (lf 1827015) (lf 9371972926716181774420) (lf 1827015) (lf 1827015)) (node (lf 8121147447) (lf 1044946176975650878) (lf 8121147447) (lf 8121147447)) (lf 15301640199)) (node (node (lf 128655344099490) (lf 1117015860944044084) (lf 128655344099490) (lf 128655344099490)) (node (lf 15101255893) (lf 101165404733448) (lf 15101255893) (lf 15101255893)) (lf 3383707) (lf 131951596797976))))) (node (node (node (node (node (lf 286725) (lf 1080947480969412632) (lf 286725) (lf 286725)) (node (lf 3020251173) (lf 1144039658134208564) (lf 3020251173) (lf 3020251173)) (node (lf 16711868569) (lf 101166210138120) (lf 16711868569) (lf 16711868569)) (lf 3293449)) (node (node (lf 3422740499) (lf 9150638988642703196188) (lf 3422740499) (lf 3422740499)) (node (lf 105015642841239) (lf 8634040099078023069754) (lf 105015642841239) (lf 105015642841239)) (node (lf 15369789603) (lf 828759098391920660) (lf 15369789603) (lf 15369789603)) (lf 3227975)) (node (node (lf 12416393365) (lf 1144042956669141032) (lf 12416393365) (lf 12416393365)) (node (lf 14295867587) (lf 139653278580836) (lf 14295867587) (lf 14295867587)) (node (lf 130857656139978) (lf 8191291207615796346916) (lf 130857656139978) (lf 130857656139978)) (lf 3375473)) (node (node (lf 11208532131) (lf 1035927976698888244) (lf 11208532131) (lf 11208532131)) (node (lf 53331750395977) (lf 8412697199984778100822) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798647) (lf 8191291228506517274698) (lf 7986798647) (lf 7986798647)) (lf 16107044875))) (node (node (node (lf 1409392645) (lf 9371954879332323426328) (lf 1409392645) (lf 1409392645)) (node (lf 3154468903) (lf 117659958689846) (lf 3154468903) (lf 3154468903)) (node (lf 1558297154224275482) (lf 127558247759880) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3162391)) (node (node (lf 46732801155093) (lf 918836583665713192) (lf 46732801155093) (lf 46732801155093)) (node (lf 136351858475160) (lf 15704342600) (lf 136351858475160) (lf 136351858475160)) (node (lf 127558718603428) (lf 1044931880639922198) (lf 127558718603428) (lf 127558718603428)) (lf 3490125)) (node (node (lf 1286173) (lf 819749695013699628) (lf 1286173) (lf 1286173)) (node (lf 127008023044291) (lf 1008922871206674504) (lf 127008023044291) (lf 127008023044291)) (node (lf 13503584177088541540398) (lf 7674755353052736733222) (lf 13503584177088541540398) (lf 13503584177088541540398)) (lf 3473785)) (node (node (lf 55528894308389) (lf 16107044916) (lf 55528894308389) (lf 55528894308389)) (node (lf 6107603027) (lf 9372026971011221946454) (lf 6107603027) (lf 6107603027)) (lf 25233924214) (lf 1053959967663112203))) (node (node (node (lf 1155085) (lf 963856087936040988) (lf 1155085) (lf 1155085)) (node (lf 1450156) (lf 8265105215404137693238) (lf 1450156) (lf 1450156)) (node (lf 69825364451415) (lf 8781316788803793485836) (lf 69825364451415) (lf 69825364451415)) (lf 3326241)) (node (node (lf 30238650343447) (lf 136347495497768) (lf 30238650343447) (lf 30238650343447)) (node (lf 483373) (lf 123159530176596) (lf 483373) (lf 483373)) (node (lf 127008828350631) (lf 999900282681540634) (lf 127008828350631) (lf 127008828350631)) (lf 3440987)) (node (node (lf 87971467526284) (lf 125355869110316) (lf 87971467526284) (lf 87971467526284)) (node (lf 13758980291) (lf 1117015860944044104) (lf 13758980291) (lf 13758980291)) (node (lf 16175194345) (lf 936849889374634032) (lf 16175194345) (lf 16175194345)) (lf 10469212171)) (node (node (lf 88859811120682653817520134) (lf 1144026463994478644) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 186922681647124) (lf 9150666044325327929434) (lf 186922681647124) (lf 186922681647124)) (lf 1720444884026638398) (lf 8486204919017992585240))) (node (node (node (lf 1140957193) (lf 125354795368476) (lf 1140957193) (lf 1140957193)) (node (lf 1387137825643986964) (lf 119859250413626) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 193520556818464) (lf 7453340366678639755276) (lf 193520556818464) (lf 193520556818464)) (lf 3391797)) (node (node (lf 117659959222418) (lf 1144031961552699432) (lf 117659959222418) (lf 117659959222418)) (node (lf 17047216314) (lf 125358956118106) (lf 17047216314) (lf 17047216314)) (node (lf 136355080093924) (lf 1044943975939096608) (lf 136355080093924) (lf 136355080093924)) (lf 3506533)) (node (node (lf 10625473221738958618640) (lf 9150566939844758159404) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14027432139) (lf 9150548943038434689100) (lf 14027432139) (lf 14027432139)) (node (lf 2023651) (lf 127556637884486) (lf 2023651) (lf 2023651)) (lf 12482723851)) (node (node (lf 58827831877675) (lf 1144031961552699444) (lf 58827831877675) (lf 58827831877675)) (node (lf 14967038163) (lf 9150639029324633423974) (lf 14967038163) (lf 14967038163)) (lf 3187075) (lf 1143997876691959832)))) (node (node (node (node (lf 548875) (lf 8412670144302153367576) (lf 548875) (lf 548875)) (node (lf 97318390292645) (lf 1144040757645852724) (lf 97318390292645) (lf 97318390292645)) (node (lf 16711950489) (lf 127555160375304) (lf 16711950489) (lf 16711950489)) (lf 3244301)) (node (node (lf 12013707411) (lf 1144008871808172072) (lf 12013707411) (lf 12013707411)) (node (lf 135802505322647) (lf 8634058113476532584506) (lf 135802505322647) (lf 135802505322647)) (node (lf 15772442819) (lf 999900282278887444) (lf 15772442819) (lf 15772442819)) (lf 3408201)) (node (node (lf 50031738724379) (lf 11543150636) (lf 50031738724379) (lf 50031738724379)) (node (lf 14228750530) (lf 139653412798566) (lf 14228750530) (lf 14228750530)) (node (lf 1071985919098699946) (lf 828759099599880230) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 3482023)) (node (node (lf 11476983971) (lf 954865381221548084) (lf 11476983971) (lf 11476983971)) (node (lf 62128917192777) (lf 9150566962934502342742) (lf 62128917192777) (lf 62128917192777)) (node (lf 16712130775) (lf 1071984268622544976) (lf 16712130775) (lf 16712130775)) (lf 123151745351687))) (node (node (node (lf 581639) (lf 85765396955164) (lf 581639) (lf 581639)) (node (lf 7449468967) (lf 126456051843126) (lf 7449468967) (lf 7449468967)) (node (lf 120410684874907) (lf 5903624713299868942348) (lf 120410684874907) (lf 120410684874907)) (lf 3293463)) (node (node (lf 83418980840616371656237060) (lf 589864) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 34638576115755) (lf 116561923440716) (lf 34638576115755) (lf 34638576115755)) (node (lf 13208400242012121219142) (lf 999900282413105174) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3375445)) (node (node (lf 15944730714125) (lf 9371765739143089799212) (lf 15944730714125) (lf 15944730714125)) (node (lf 180325276262470) (lf 1035945568885194824) (lf 180325276262470) (lf 180325276262470)) (node (lf 16175194343) (lf 1071984265803972646) (lf 16175194343) (lf 16175194343)) (lf 3219847)) (node (node (lf 125905692565667) (lf 116553870278708) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430150867) (lf 8634085152666482901082) (lf 14430150867) (lf 14430150867)) (lf 16712130745) (lf 1080983764853276683))) (node (node (node (lf 81000834017453136398098442) (lf 1035913683047710748) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16107577516) (lf 9371927874227233570870) (lf 16107577516) (lf 16107577516)) (node (lf 12913288357382577635358) (lf 7453178237092054122508) (lf 12913288357382577635358) (lf 12913288357382577635358)) (lf 3227943)) (node (node (lf 84022336846697872777953286) (lf 1053954470104891432) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 368669) (lf 131955623329876) (lf 368669) (lf 368669)) (node (lf 9076870068535266394310) (lf 828752502127362080) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3318163)) (node (node (lf 6375612447) (lf 136350985551916) (lf 6375612447) (lf 6375612447)) (node (lf 129206375243971) (lf 1117019159478976584) (lf 129206375243971) (lf 129206375243971)) (node (lf 16175145169) (lf 1044939578966261808) (lf 16175145169) (lf 16175145169)) (lf 112155286634503)) (node (node (lf 12215181474) (lf 1026937269984591924) (lf 12215181474) (lf 12215181474)) (node (lf 1745107) (lf 9371972933313251541088) (lf 1745107) (lf 1745107)) (lf 17114587327) (lf 83566373699608))) (node (node (node (lf 2214731785) (lf 136349911810076) (lf 2214731785) (lf 2214731785)) (node (lf 65425170161703) (lf 128655343566906) (lf 65425170161703) (lf 65425170161703)) (node (lf 15101321377) (lf 8781559983183671934988) (lf 15101321377) (lf 15101321377)) (lf 3359031)) (node (node (lf 18143619768329) (lf 1026943867054456872) (lf 18143619768329) (lf 18143619768329)) (node (lf 5033746499) (lf 136354072559706) (lf 5033746499) (lf 5033746499)) (node (lf 61030076801099) (lf 828753601907441700) (lf 61030076801099) (lf 61030076801099)) (lf 3457383)) (node (node (lf 10805805208) (lf 9150593961442522431532) (lf 10805805208) (lf 10805805208)) (node (lf 1712331) (lf 9371927886321861476428) (lf 1712331) (lf 1712331)) (node (lf 1859763) (lf 999913478834339920) (lf 1859763) (lf 1859763)) (lf 13690830859)) (node (node (lf 129204227498147) (lf 1080983764853276724) (lf 129204227498147) (lf 129204227498147)) (node (lf 16577716439) (lf 909804095508938760) (lf 16577716439) (lf 16577716439)) (lf 3293443) (lf 112160387203096)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8043744270026546003992) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 96768634470564) (lf 1117024657037197364) (lf 96768634470564) (lf 96768634470564)) (node (lf 136353804877976) (lf 122058139484168) (lf 136353804877976) (lf 136353804877976)) (lf 3211535)) (node (node (lf 14161207443) (lf 119852807651368) (lf 14161207443) (lf 14161207443)) (node (lf 9076626847213796245654) (lf 9372026955618059157562) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 23891583074) (lf 1044949472692011028) (lf 23891583074) (lf 23891583074)) (lf 3162443)) (node (node (lf 102814874558611) (lf 963864884029063212) (lf 102814874558611) (lf 102814874558611)) (node (lf 1630279) (lf 136355548954736) (lf 1630279) (lf 1630279)) (node (lf 62129856929839) (lf 891813892429758502) (lf 62129856929839) (lf 62129856929839)) (lf 3424627)) (node (node (lf 15235113123) (lf 13690830900) (lf 15235113123) (lf 15235113123)) (node (lf 12396716465226405969936) (lf 8855446079352376918102) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 17114783927) (lf 139646433034251))) (node (node (node (lf 79790579942186610048679940) (lf 963856087935942684) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055115281) (lf 139650191573046) (lf 26941055115281) (lf 26941055115281)) (node (lf 120410617757850) (lf 6493920523659648335884) (lf 120410617757850) (lf 120410617757850)) (lf 3195163)) (node (node (lf 117108525703317) (lf 14630469672) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015911276699) (lf 125358016593996) (lf 105015911276699) (lf 105015911276699)) (node (lf 128108608643239) (lf 1044943975268007958) (lf 128108608643239) (lf 128108608643239)) (lf 3490133)) (node (node (lf 88521223397525) (lf 9150422824656682041388) (lf 88521223397525) (lf 88521223397525)) (node (lf 1663051) (lf 1008926169741606984) (lf 1663051) (lf 1663051)) (node (lf 17114718439) (lf 127555698245674) (lf 17114718439) (lf 17114718439)) (lf 3408255)) (node (node (lf 125355869642914) (lf 131948912115764) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698602707) (lf 8855464095949909688410) (lf 14698602707) (lf 14698602707)) (lf 16712016057) (lf 1144037459110920203))) (node (node (node (lf 13691486349) (lf 8486322014807327686684) (lf 13691486349) (lf 13691486349)) (node (lf 3959873587) (lf 9371981917422762115126) (lf 3959873587) (lf 3959873587)) (node (lf 14967070935) (lf 828753600296828940) (lf 14967070935) (lf 14967070935)) (lf 3375401)) (node (node (lf 100615582834835) (lf 981901273039798312) (lf 100615582834835) (lf 100615582834835)) (node (lf 69823216705591) (lf 123159664394326) (lf 69823216705591) (lf 69823216705591)) (node (lf 9076870068535266164902) (lf 1044931881311010848) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440993)) (node (node (lf 4228112407) (lf 1144008871808401452) (lf 4228112407) (lf 4228112407)) (node (lf 129207314768067) (lf 1144042956669141064) (lf 129207314768067) (lf 129207314768067)) (node (lf 1085498367650955440) (lf 1071984266475061296) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 11543085063)) (node (node (lf 126456052375714) (lf 1117009263874179124) (lf 126456052375714) (lf 126456052375714)) (node (lf 52232641470535) (lf 9371981940512506298464) (lf 52232641470535) (lf 52232641470535)) (lf 2089209) (lf 1053925882802274328))) (node (node (node (lf 5436088337) (lf 7896161312436369653788) (lf 5436088337) (lf 5436088337)) (node (lf 101717107957927) (lf 963872580610621498) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101206689) (lf 1044917586854330388) (lf 15101206689) (lf 15101206689)) (lf 3309885)) (node (node (lf 88520954929301) (lf 1117015860944044072) (lf 88520954929301) (lf 88520954929301)) (node (lf 1663171) (lf 128657893703776) (lf 1663171) (lf 1663171)) (node (lf 1630363545429098570) (lf 7305703376888051138596) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3457387)) (node (node (lf 123156108116120) (lf 9371999926323713490988) (lf 123156108116120) (lf 123156108116120)) (node (lf 1663175) (lf 9150666036628746534988) (lf 1663175) (lf 1663175)) (node (lf 8523817079) (lf 1071978769453793374) (lf 8523817079) (lf 8523817079)) (lf 14630469639)) (node (node (lf 128654404575394) (lf 1035951066443415604) (lf 128654404575394) (lf 128654404575394)) (node (lf 16577650839) (lf 101165136265224) (lf 16577650839) (lf 16577650839)) (lf 3482023) (lf 123155503644696)))) (node (node (node (node (lf 13020446866) (lf 8265123213309972791320) (lf 13020446866) (lf 13020446866)) (node (lf 3288719403) (lf 8043618185729653817398) (lf 3288719403) (lf 3288719403)) (node (lf 52232909905995) (lf 999907975236206600) (lf 52232909905995) (lf 52232909905995)) (lf 3326223)) (node (node (lf 1220629) (lf 131948911951912) (lf 1220629) (lf 1220629)) (node (lf 12416630936) (lf 14630469704) (lf 12416630936) (lf 12416630936)) (node (lf 15638241507) (lf 828750302432985110) (lf 15638241507) (lf 15638241507)) (lf 3375437)) (node (node (lf 102265051635858) (lf 1053936877918650412) (lf 102265051635858) (lf 102265051635858)) (node (lf 12027664485213765386246) (lf 981896874993221704) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 61030076833839) (lf 127555698212902) (lf 61030076833839) (lf 61030076833839)) (lf 3375481)) (node (node (lf 55528357404707) (lf 15033172020) (lf 55528357404707) (lf 55528357404707)) (node (lf 16174948557) (lf 9150621006130030886998) (lf 16174948557) (lf 16174948557)) (lf 9372063017957162926262) (lf 1144026463994478603))) (node (node (node (lf 106507) (lf 1144000075715117084) (lf 106507) (lf 106507)) (node (lf 11215841098488869093392) (lf 7896125297933001785398) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332690034719) (lf 7453151215494289850380) (lf 53332690034719) (lf 53332690034719)) (lf 3178785)) (node (node (lf 116558702747794) (lf 16107044904) (lf 116558702747794) (lf 116558702747794)) (node (lf 104466155454618) (lf 136353133035596) (lf 104466155454618) (lf 104466155454618)) (node (lf 135805324288167) (lf 828753601236353050) (lf 135805324288167) (lf 135805324288167)) (lf 3424599)) (node (node (lf 720662262378037388) (lf 116559775957036) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12175256454401242972170) (lf 1080983764853276744) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 202317723713616) (lf 1044957170749915178) (lf 202317723713616) (lf 202317723713616)) (lf 10200743943)) (node (node (lf 56627600613411) (lf 981896874993221684) (lf 56627600613411) (lf 56627600613411)) (node (lf 14698569875) (lf 9371981937213971415130) (lf 14698569875) (lf 14698569875)) (lf 69826438225983) (lf 1144046255204073483))) (node (node (node (lf 385041) (lf 116558702215196) (lf 385041) (lf 385041)) (node (lf 12550824099) (lf 12482838586) (lf 12550824099) (lf 12550824099)) (node (lf 1144037465621479638) (lf 7305676342096147333132) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3309867)) (node (node (lf 100065759912082) (lf 1144030862041055272) (lf 100065759912082) (lf 100065759912082)) (node (lf 11732696719070832476190) (lf 131955757547606) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 136905372803303) (lf 999900283084193824) (lf 136905372803303) (lf 136905372803303)) (lf 3375461)) (node (node (lf 53328528793625) (lf 9150539918246993887276) (lf 53328528793625) (lf 53328528793625)) (node (lf 182524299550794) (lf 8412670172889455689804) (lf 182524299550794) (lf 182524299550794)) (node (lf 811091) (lf 999903583229689918) (lf 811091) (lf 811091)) (lf 139646432870411)) (node (node (lf 26940786647049) (lf 1026938369496236084) (lf 26940786647049) (lf 26940786647049)) (node (lf 65426780905495) (lf 9150666047623862812768) (lf 65426780905495) (lf 65426780905495)) (lf 2040033) (lf 10200973336))) (node (node (node (lf 1812111379) (lf 9371900838335818137628) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 8265096210403906191418) (lf 101717107859607) (lf 101717107859607)) (node (lf 7181492323) (lf 828752501322055700) (lf 7181492323) (lf 7181492323)) (lf 3350935)) (node (node (lf 10805780631) (lf 1117019159478976552) (lf 10805780631) (lf 10805780631)) (node (lf 14161600707) (lf 126459138850916) (lf 14161600707) (lf 14161600707)) (node (lf 13355938164155175485482) (lf 999900283352629284) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3260783)) (node (node (lf 2886000675) (lf 963870381587218484) (lf 2886000675) (lf 2886000675)) (node (lf 1958087) (lf 9150639019429028773972) (lf 1958087) (lf 1958087)) (node (lf 8523800679) (lf 1044949475510583358) (lf 8523800679) (lf 8523800679)) (lf 15301640203)) (node (node (lf 1417261) (lf 1144037459110920244) (lf 1417261) (lf 1417261)) (node (lf 16711868629) (lf 101165807435784) (lf 16711868629) (lf 16711868629)) (lf 3178761) (lf 136349643374616))))))
set_option maxRecDepth 524288 in
private def p30304 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10408a4321805e0c82024c03f00910d060228340863f00bc18f4325805e0c92191c02f0645071e01681c6839700b40e541c5805a07120e4c02d0391035601580d481a300ac06840d38056034a067c02b019d0cfe022833e868701141a1404b807e012a027c03f009d1bee1c5835e868b01141a246f78e4a1c5a376c7250dd91afe39286be8d231c9434846e38e4a1b8a350c7310d4117ae38e85ea8c931c7432446238e3a188a36ec72d1d05179639685e48d2f1cb437d46818e5a1a5a336c6810cd91b6e36e86da8d971b7436546c18dba1b0235bc6dd0d6d1a9e36e86a68d2b1b7434a46f18e1e1bda377c70f0ddd1a9638786a48d271c3c34946e58e1e1b9233ac7350ce91ba639a86f08da31cd4374467f8cfe1c12367c67f0da11ab633f86ac8bdf1b3c2f747018d9e1c0a366c7010d99191638086448bd31cbc2f445658e36159233bc7190ac919d6389856485a319d416845ef8cee0b4200bc5ef002d17b62f680168bd717ac00b45e98bd2005a2f2c5e5002d39c603780291ce138be042802b1c5d3a6e0a48e9a9ce339c401b4e9b808201fc09481109d33123c00f4e97894a0c4233ec6cf0cf932ae68c826d19551a7633f869c8c6b1cb431a4e9586ea0db2742c07d01d6033a734c1a71b5d186e163885880cb186c03245f3805a39a2026c5f30099189638086249c6f1a0c2ff45f1805201142f88e8e971718dc34246eb8e2a1baa484c2ef1d09240e5e28baf08822e2a325c64b00c91a6634286878e5e1a6230cc0651c6e034230ac0650c2a1864396871d0bfe1a1c01c8009063d23f647e89030a3a2422749c02100993a3e01482ef1d1d3a460148e8f865a0c82745ce8b00c93a3635483969c37386c0324e8b8c32180c01d461f8c3e0192744c3d301f6106a743c02901de0342742c4f306893a0e30a80649c2b38540e247158e621c542b24e818aa6093271dc0ef00de0774110862e9c43118c1cd46538a760932317c0290c5e1b3c32981c30022001c710462f8052181c3178e3a8c97192c0e4467b8e0219ea734c08502a2010c158826d022239a473fc62b0c7138a600b80651c5217a232fc6cf0cbd39f61f880e09cf706d473cc18904311a3633f868c8be717cc0324e77842639d60c481b08c2f185c0324e73856238ae0328e2b022139c672481669b83061c6e04e6f82060aa2736c02900ce012401c8e6b8c06183a734c085019d07a615881e89517279c1628a8a95272a4c733c2c513e539961d4843b084d398e1d383c49cc3010c0f44e539ca629ba72fc2c514dd19ce39886729cbb2a1c16289e08c23197c36786109cb708541234e598aee10f433846598e1e196272bc5bb054939561d38e008bf317e435b4dd19ba2119a729c2c51349394639b86c58e621b12727c4671ba2169a391c7250e45187630e80648d631cc43584e4d8b0211042e247338e6a1ccc6fc4e4b830e06c2327c71d0c9d392632186038e3a180a723c02b00ca38dc06a4e3f88e605d2306c72f0c1938d670782409c63369436f464d808600b40bf8e3f03d6193432dc72f0cb5192e71a864e8be71854396860a8be31a3403285f30c3d179e32586530bce17c42ff868b1c61391630c80649c6338c401d4e438e3a1a1a720c6530d9e1a2a71fc17f038938f617783dd064938ee01b8005019d090e12180649c7338dc0324e339c660192315c71d0c5538de3158e358e3a1862719c61b1b7a033a121c61d048619962f886649c63002419046278e5a189a706c03700ca38342ff4dc184f2073a31dc7010c7508fe6e0823e9c5f05440674e2d8e5a192a31bc72f0c6d1a0e39686829c5718dc714c72f0c2d389e31f81689c4b01d47114e1b9c361872711c16700ca383431f46518116037a316c62d0e021942710c0cf006e189c39685fe9c3f1904310c72f0c41387603a8e109c37070c70cc5f10ca5385e39b86f38e621bca70ac65300ca17c430e4e1381260492708c23f1c1f01943318e0d8e5a1852705c187039d38261e980bc9c0f061c0e8470d8e7615042fbc5f70e1917d62fa87230b51381600e81b09b4f15dc6d34671871e37522fdc5fb0ce1380e0c881930ae538061e38dff8d6e169c2fcc5f90e5117f62fe87329bfb036c14b4dfb8af2168a6fcc5770b89199e39886668bfb17f438f85a69bef161418d83e09beb096c00f4df38aee169a6f8cdb9003d37be2c185c48cdf1cd43374ded88ca1ac439886d49bd7057405b81409bd30e9c1e347178e2e1592359c7250d6518ce2fc86329bcf1abc361c7350d85379636187350e3d378e2b286c70e4a1c5a35dc7350d75378615f82c104be07da6efc0190036124a6eec19703ed376e2c48dd981960f8a6ebc5c10a7e1ccc39a87069bab168c6e9c4651ba31c8c39286d69b9f0e941e24dcd80360c3a6e5c18b03120b0a6e4c2c31b8f06240fb4dc581ee022c05c4dc38bbe17842754dc18c961cb433146798446090c16f86630e5a19e26dfc6891b7b1c043164dbb896a12f42b94db9831606342b94db7820a106a6dac0f7011602ea6d9c18f03e936c619d84fa9b5f169424c8dad8e421b8639886e09b570cec2154da98aee13642888da78b4a170c38f8da58e6a1cca6d1c57b0b4d368604d81209b3f15f42d34d9d87660ed400f4d9b831e075a6ccc43b1b2f0ea42124d93870e364a6cac389071e2dc26c9c31b065d) (ReplayFast.packedGroup 6 0x18b406a50199a5a360c6c8c4ad1b21405e14c85c4a02b170414cc2990e79404e0ec8c0ea023046c0a04c7781de03c463b500f841e091a806c03517fd402e0ee81db19e9402624084d4a00f076c67e5005814e3d1a2f3c6050d120cb418f8009007107162f381c4a00707f4800c259057d3ffe11781c49ffb335c0ee8cd29ff703fc0ba4ff98a6612242674ff780fe04bc0894ff5844a01ac7224ff39c06073a7f8c42302293fbe01581590c393fb61dc8305860a15ca7f5c2f7003d03de07b80e09f63089c0e54879842219860c781f68c9b0d247614237805e12b402284f302fe08dc38e81c50c9a195411d867f0a4508de11b81eb0cc2196c33f8617047a148a11bc239046e3ec4291484d8286051c0468124901f1bc436447c5909a203c3e280a710f1203e05180a9101d21363f0884d014a273a7f4c7211fcf1b8424b4fe5875e1ae62ce85728cdb0f3435a86b90dca19b424d856104cd3f8e23e84969fc3036c2ce8fdf876e10c41bb83fa8cd710f4335855f0ab63f7627b8e170b8119ae21e8f531f9d19a60d382670cd219ac37286b70932157c1e34fdb8abe126a7ecc7090a893f5e35386e69fab0d2c1b64fd38a2a3f4623e8f3b09ed3f3e21e84249f9b144c7e5c47f09ed3f2602982189f8f342c68c84f31a413f16371870a9f87070468f4fc19a6e31941028d4a9f7f0cec6b54fbd871214fa7ddc2630ae53ee66d285c29f6f15947dac6b707893ece2938fb18e0218727d7c2d71b4d3eb619d84f69f570cec21241e783ce13ea7d4c33b09f93e9e1d884369f4b008401b45fb8afa3e92139c5fb04e53e96139872b8b4e17ee2fd872a9f471ca46cf4fa1887a109a7cfc6f70e713e760c781d09f3715642af83e09f3306540cb85729f2f15cc0cb82c29f2b366421d86c50daa119a7c9c043043e187234cc2ef064a1a641a24f9185de12b41924f8f895a0c8a7c6c0850c313e2e116815b1c893e2610880589f0f0ae408f4f858afe170a7c1c20f1f0306240fa4f7f98ca009c64847338e661c7a7bec47d1b5d3dee1d384269ef336b42d24f77876e3c127bac47d09353db67b682a69ee715047b8c5f70e4d3b16762831e9edf39442134f6d8bbe05d271bc32d1c6e0c8a7b5c02106ba012a7b4c67f0cc13d9e0a880850221012673580489ecb01cc30c4f638132049230cc02b0c3139fe0a881111cfe03427b0c48b1ebf166c2b9417d843e05f410081ea848b14f41224f5d8126039a71cc14b1c72034a7adc2b905c53d6615c81f49eaf13e47aac2d303ca0af27a9c6cb0e7a1b24378851509ee15642e04f5185ce0adc7524f4f87fa0c3a7a6c053028d3d2e0ae84669e9311ec24c4f47874a0f1a7a0c3a51e813d162208e4d08ce3d0e36d873c9e8339341e386b30e713cfe2bb8e549e7b14542e14f3b892e3ce637186f49e6f0da479ac2f7061d3cce35283629e6310f42334f2f8d621b8424b855f078910b6223842c9e5b0e94795c6b107893ca6029811b02893c9e28885c09e4b1a8436a4f2381b63c862ce83fa9e3f167414a4f0b9e163c4278ec44108cd3c6e35983cc9e331acc1e24f1785f20c3a78ac4391bf13c4e0f882c29e23145427d4f0f8906141a786c35108613c2e374869e9e131ac42208f078daa1192782c11b08653c0e243801e9e0310f476e84289dff10f42144efd8e52169a77dc7210b4d3be62438485003d3bde1d884309deb07c42844ef3820e0502778c483094d3bbe0f882bc9ddb1a943644eeb808a00fc7704ee9808a010c76c4ee789fa3b962d18ee38e461bd2770c38b06c13b7e7328edd8d8e3b6e39185a69db311f427e4ed7874e10aa76ac2b905d53b4e2ca85d4999700b43458e431c32391400681c4996b011436e46eb8dd612c2320c1670c82012264dcc9b02a232d264dced3193605646654ed382ae054c0ad8c9c996b05540a98cb49da318343424ecf864238de71b803a9d9b00ac1ee8e3d1b7e0352389c027005601a476587130c4e182a765c13300913b2624485069d8f088c30e867d05b93b1671b803898d331bc2568c689d87115c760c3b708613afe049811e836f15cc6dc801f090a06da738c14d1ce11846113817f0c213af608f8123013610c270dc041005a08b40a98e1a9d770084095804a9d73124474c4e73808608a47394cab9956356a75bc725061d3ad637b86c708493ace1d384249d63372c0da4eaf887605a2055c2cb01553ab62a8824c9d5739ac0254ea98bc20932753c22b1c893a96173864985d2096416141ad82fa07ac32481ac8c8318343204ea38e4a0c4a750c28f050e15ca74fc4830a193a76311860e9c9339240b44e93803a06d2746cdb9036917b60688dbd0bd93a1e17a830e9d0b00741884e8387ba0352713c6dd1c4d39b636e8e8c9c77372c0d84e1584f60b8a484c1b1031a14322e9c5d305d11cd636085648e630aac171472f86d60162396c2f506251846024861103d51c9617d82f90ae519762e682e88c93192432e42998db61192148c2910ad60a62026c03f00991c760168e148c9700b432545e7805e179a0f4c04303d11c6e11182448e3301144844717807e39b2389c14b1d091c3e0a58e868e0b052c71d4703807e3a4a326c2270c9900ee014803a806f00a401b4039805200e201ec029007904460208110838700b40e14051807e01420f5c04303d5044e0208112822b)) (q (ReplayFast.packedGroup 6 0x165c42388431b3237946cf511386ee079419b837b0baa0b844218d9f0e421bcc7e684fd2226213a098c99d02623f3427d84fd13461444889c4790b2613642ea82e1039d44460538e7ea1ff282487c50fb859a21ba78dd0fb134d2ef688889d894133c44442c5771dc9220e2fa86f487930d1c1a4837703ca0cdc2eb837b0bbe221487a8a0922360f2485090f5217643fc44190f30d921bc427f8b0a9107220c5de80a909fe3c6c37a43c98792444a88dd0f9135528261bb90f50bbe175c19b886b14114466169810d057d43d626e8481220922162ef85d703ca0cdc88191072176428487c90ff21ea0b34442510d84a20afa87bc6f313ef1c2429f43c9a1ee27dc42589e909fe04c61d386f50df21acc365842b02620f2287bd0f7221a3c4433586f313621c2488bc38f0a7d44364f7910d141528264fc8a11142a274c4f68a09087a43cc72891158afe14642e05113939644464ea866b1399443e23e9080a21b43cc40784fea1eb11f427e82cd0df243d4441510b9e9215040ec84b0936b26d4119821d2213066c24e49b58a8a0e3c4da5101a202441e4cf89ab134e19ac4ce51058b1a133a881c86b1349440685d90f921f643fe33590fd859a218a87dc2cd10d943e6166887099ab351c66a84631a912d3628a851d16992f4e28a851d17a51f2e05480a70f953fb6181801b0b1e0fec7f6825901bd43de28a851d141543d636590f3874e3f3a875c99d1332267c4d489ab21bf0e9c86f8fcea14f007c1309051877615ca1a3c37b068e0e7c2ec85e1214e0ddc82890eaa1e30fec06c841a9bcf0e9c6f38ed6a0a3083c2ee83130aa2129c2b6856720a143be4f689f9142a43b61d38fcf1bcf379c1e250eb83da007a853c1ed214d2e4e2238b92a0a34144874c2e921cf3c84208505184c20afc0499050a1cb26744cf89a91356268c21e90e38a3a33da790c3bb01ba3c82870c0a9014e1f0286fc5771db9429e1b490a7036a087286ed0bb21b611f427e82cd0df2218c43086cb1b31436e1668866a1b30b3442a4fc3887a1cca44ec89d14123f0c4c450d782161062369c6c30da5435676e8ed6a1a71b0c76b50d19bfe0f32867c999219b0b1453150cb85d2040c14b50c9863612ba27fc47f0a3a13fa863c51519ed431635f83e096a71adc3948df296972d2c5a950c38a2a369a700c57b1c0142562bb85fd8bfa3932773c47d212a367a649c9a11352266c23e857b1dcd322e6458c930b7e323a860c7231be542fe28c8f84a17b267c85dc2cd10c942e63908df2a16f3b8c6fd50b59e721262859cf2f21631c842d450af8aee36ba856c5ad0ae542ae2ca8410a153154425350a7843a12942ab503b90b240ea852c1610ff1428e1a6801ea143266484fc2cd10bd3f66797838f1fb142760c781fca137023405f4f199e321bd242cc2cd058a2162435c2cd10d5262e2bb857d131542664d489a5134226ac84bcdf308fa425677184fca0772114164898c9c9301bc7244237843e08da739c1531ce540be2bf902e8bcf01cc2f34ff5807e3fd2122c07904893e2e0168f8a9c6f01cc71b4ecd82b23b322f8c0730be13fc603f903a8cd714543354ecb82aa3fc273fc0851cfd38f60138eca885b0ea421641e9845207a2710c0771c411c6e03a871a9bbb00bc71e471780421c5a381c0670e0514062808ddc82e303fc0b85093895a0712848c11b0869423e08d84330ae20b0a846c1df1ce1422e1c58464a1130b143b3508785961d623d3c0450f4e36643d645f9a00a17e46d150858236418a841c259052542060d38498a0ff1b8c24c507d9dba3662388c6a70e2141ee00c81b48c2b1854001800f1d8941e60c381d2a0ef15bc26a4f718a8a3dc42d44ecf8ae20a5a738c0f1004639c20e2cecf03893ec60bf8fb0a0eb0b143ef50739ada35e42798d36a0e316142bd858117d141be5a58b510a262d5a5a5c5190a2a2d2a836c59b0902133a835c2c3041e3722024c021009141a60f7821aa0cf083c2529065831206ca831c3b108650136036804ca0c315cc3929057891a007a67bc57720ad01260338049006d327e64f81dd19ed417e247834f0a0d3aa67548174a0bb07c410b505b84220152714c041010a05447144fe98af211ec7f485a49fff12b47ff50598272015a82bc5fd0b8141562dc82a8a0a73dcc2d1416b8c8605aa828c3fb08213e4e730865f1f2519060348640a09f00fc0228c58a09b16a4825c3a7205941261e08572a08f08441245045881605ba821c35b061d41060ac83dd01a140fe0ac80ce8c7f18d431f81669dfb40b42d146c187c21b0477e4cf783b633da81ec59d053540ee013812f015940e605686230c7140de7b8853ea06b09b43824e4981de392401b50338e4e16a2818c17b038540be28c84ae89af135c1974c79884631e2816c5f9078940ae0bf871c8e671ccc6f94cdd823640020c1ccdd065a336a0c0c183030219d2814c5a30cea1c7a809c481094d1a568098c0889af1a5439444d389ae159c26950278bf2373a812c5770b81408e23c8496a0430d44283501f84da08b471c501d820e0f4c20d501b821205d219fc2ef067d3e360a88f8c9da318ac0694e9d9d3a02b2767c015000e3b3a063c47b092d031606380c51c513446768804a99e30cb46134c9f99e2077c6884c7581d62fda316c62d01de03c463a462d98f603b464f40d58396) (ReplayFast.packedGroup 6 0x458e39386ef095d458623d85791b5d261e2bc89869e073c0c253515f8d6e373a8aec3491e69456e12c91598b360a5a8abc94f059626a28aac2cb128d454e3309082a27f44fc4d54fd786c63f5c24d515185962102182c3030609453e26d913709a641b4705514588fe147427b50cba28a0164330811b1eee050c1a9801f086605146f081950ad202f407b90caa29b0b2c49f514b8596252a8a4c2cd228f0b3c4875145803207da8a1c1a71181450602b8218a27f14744d1513d88fa125c6d68df2a27715ec57151399e5e42e289bc48109b6129a89ac3bf023a10ca899c1a71e9144c6023821ca25f0e1c1af512d8b32133a895c2591ec144a62b882bea1d304c487482c3224f097c1308feaa1d3449c2ec85e10bba0d241bb90e90241449e0988349057a0b0413081208c9304843245125836a085a880c3a71db943762cc84108ebf25f43af50998b2a15ca061c1ed01863c0602988849927177420c488585ee0f4c00f81170289030e18680c2881315f452640c38692079419b80c3220610242f085db0bbe22124c2c4470849102688180c30692079419b840921ba324a204c1ed0692367484c9103066e175c88040c3881207b46ce837703ca0cdc1ff8feb04c23c8415f82d31e0216542b983fb08f2030c881884b130a0b3442a82530bf5261642584fd0dea1c8c37185a31fc615f44c25099881207b42ec85dd1e0210640f682f72131441e0d388aea14b42944335099803e098405982bf013a035c1744f0186ee0bdc00f82611e42280e17482be881307b46ce830d06923c040f283372206426420485db07fa221644290fb21f20b34431886d10c214542238cf6910b26a44d58885140542661a491031e020ae40f283372132178c1bd85d51da615d464990bb059a218c42d886d10c221bc21d8670a1330d248818f01057604340f283370bae16b42b9847909fa1be43659107217643e41668eff10c53c061a4810d03ca0cdc2ec85dd0bc20c3484c90bb21f20b3443788630aee3c02890d1211329448e37a86e31fc544861628a5ea2270f4c7a64347871e11a2098c3490262014c1a38f3f024a05140a18105017943562d085e294e30b145384f3f803207f278cc6c51e0d282600d80bc94030b1453449b5858a29ca4bec2c514e9220e1628a66868f04c41a481e5066e0d1c4da8a01110625f45678a0915a5273e252821c92fb220c50089b503ca0cdc1bd8de30bb6273c5648ee71449220e50089b512fa07b40f283371106444c4e790d522423cfc78c8f1109fa156472a88009e33014c78c512195da448437a87231be62bc2890cf1115e1444e029833722263cfc76c91211e222c1a890c3371e333c6458c511395da2bc47e98ae6910728044da805303ca0cdc2ed89cf11063cfc27e85592181220e4418ed915cd28064da83371402444c5678ad1158a2b4c2ef866b158d444e50090978bae2b42500c9b503ca0cdc84b89cf1402176c5778f3f16363c4458b5097936a25f40f283372226448479f90971e223b64581512195da2b9c578847d1e221bd43719081116d444e0f283370bae2bbc79f84fd08fa2c12888c25304cd26d65668aeb074e285c4da50d582da3d340588fea939f07b44e74a0183da28024dad0d515d62b3419b89b515ee177c58949b5874e26d458a50d58bae2c4a860c3a7224539560538e54a12f13f423e8b0696a70e9c4da4a17a05a16a24dac43d1f9e1b1c36286b30daa119c1e3815d013e3d324bec1ed03ca0cdc4be911d136a28045a99097142e27544ec8a0913ad285e0298337074e3cfc27e85592246285c7888a1aa12f27c44f78a0913e52d4e4f689d3142a284c503c3a716a528062ef89cf80a644424dac1ed12fa014c2ed911092fb079419b909712fa26d45008a031e7e273c4ea8fd313b1280e27e847d140e3c445014f3f874e014c19b9120940327ac4f78fd313e526d60298337140227b44e98a15136a284c78cc5771e32043486a4f19828a027c79f49b593da274c1d38a1514220cdc2ef89f91f9e1b1c36486e30bee26d24bec1e5066e175c860837b1bc6449478c89cf13ae3b9c4be4f19a24e0e9c78c91131309449e1d38053224e2812892c9eb13e23b9c4c050c18bae27b44e98a13074e0dec6f191131311425e0f285d9218226642f08053066e425c1d3912521da27d4893c47d09fa448637a86f90d661b2c8905125940e3c6623e8f1909f9425e2ee833713d627c484b89f2a18343044e951238b4e1c8435886c522430f1c76b809f021a051288fc5590b452d4e5a983c4a23b014c2f09110a22740b46cf4de385c2378a888c309003e045c0a28143016205d287fd0f3087a43be365873d0b81430619b85e121dd04c6098903a9dbb11fc2bc90289bc7165c2ea486b8b26120426c43c98d6e1b9a0cbc1970312129a098c34903ca0cdc1a383c9026221aa5dec9cb177a274a435cf1b1096378c87f886a9bcb3b748794de39096269450489aa909743ec4d44849a22a211e860873889f7024c0904131866e176c8818131059a42ec850886f10c60e9c27d88470baa3b4c2ba85970b26218442a88691b32094c23f8de2908f0e9c15582d305c22154129857d0bf6169c39086b10d8a0f1c76b8d99222113ee0f283370a22220c27d48438ac60f1a098d103135242842ed81ed06ee079419b89a70262212442591130b2a))) (q (q (ReplayFast.packedGroup 6 0x3c948dac3b1023610dc1bc90849ba70e1c6e951b38a2a40928d8c25f090e15ca8d7c33b0cd53c967928b52a35b10ec78c8d98a3570e2c1c38b3ea02b160480a4f25861a45cc8a58f2521d946a623f851d1eae3e12792c43d059624f449d833b070e0d7c7928464a34f0cec49e51a58a2a14fa14cc441053240928d1c3871b0d461e2bb8515230d46862bb843d1ba9467e2208ad4a33b0cec70b4edb9db61c2a8cdc44720493dce7b98df2a333146429f518b89aa46261bf84d0a30f40dc2d3517b888233da8a2c3a9088e3d4c21250f9888e1702865c37b21e926161d48984a05f027c0ae81409fdb0434780c25905c20afa728c25905c20af26c8d08f0692432a5f3c01f04be41825f2c31b205d2ee61f086bf8d7e1b1a52cc5770afa2962061c5e101862f948b5488581be0fea061ca05134a17645dc8a05162a3c04029813117ca28142ee83771ca22f0c5ed843d0186086c10c854d0aa222140c384d31a5a360c6c88be69ca33c04029813117ca281419b8577110a097c0f682c3057a04341698af715d610f47284f01940a452a5f2c131210a2ee68818a058bba2812446c1a9034e2232502c5e1140a45ac78089a90bb204c41e78fed228a014c0988a051e020cdc5dc888504be07b410d82c32312066c0868aef1eea1b7c36186e9085243e421e8b1a977304c41868053066e2ee45f28bcd087a030c10d888504be36e46e582bd0aea04341698e518b8a394477f51459e0245d287dc59b21b712342b94fed9e0243ea79dc447087a2e62780ca0522d61764780837b04be04c486d8377066e45144d58fed1e76268a8b7c6610579451618689a09e77462c23e81e51e763b627f6c47d1e764512780c1311fda3c040988a051fda436c061916f092a461a8b7c9ab13420cdc8b7917a9fdb04c47f683691109465e0fb82c29fdb436c7f651958b4e1c8416586c5128a250c6cc89409fcf11f47f350db940a436c8b55193870e1192871cd1b03ba305286dc5d921c612540988a050bc20b341bb90db2326014c0618fc9043615342a8819b036a061c0c68dcb1eea097c269810d0dbe1b9415e86c30e4e0ba47f28dfb15ea2ba47328adaa327464c2bb8b52a32711f46d75191859624ea6d7d0b91b5d463e1658948a1b711f486d8870a1c717842ec8131059a281419b90e3231e030c029830d04362b9c5798b07036a097c2fa9118a31f455419b916f16a643b48b9843d0596385c4a450e390c6219c4388865087a45bc8718868a31b09647f2518b891a462415e856905d2073426c51898032097c83082bd0b360ba28c3c3690436461683d86489dcf15bc15e4ee583462282502c131210a212c7738131210a3b944228a050262421489a8337230a176443490b710e13b961668131210a44d477383371fda17644d58577230a268c7729144a30b44dc0d78feaa30711fc8b151818b3215ca477c1a111dd436e2bb91809dcf04c48428ee721b643ea87ccbe3228a2f5286dcee7026242142ec90f90aee436c23e82cd230339a4418517f86de45f61bd8556a2f3166c8304ee7935217644d58377066e45e44d0897b22f63b9c17482bd0ad615bc12f837b12d945ee85b89a29dcf0cdc0f28ee6a2f317644d5825902620ec489a8337216e268c2cd912b20ae15ca88cc43d0d8e1ce477f8fb5a23237e2098c131159a17747da517784b216442b95151939627644e6915113a145762b584d49f6b1764098915d1f6a17845628ad3158e10f41bb833706f6453c70b8acaa2df0ddc1bd914ea2a310f470b4fb582623ed4569913d15a143a66e98df29ef33de47f14fb582622b2270bd1451c2e43a2098c5d902611b9e7f18fb50dcd451e5028feca17306a40d388889fdb451c4224a05859a45424b6c1cf09b104c62ee813092cb101c7f641318bc204c239ec965059627b227fca15059625da098d15d02620cdc5758af7162a437c58941318bba17848ae8a0502620ddc1bd914f1bca0cdc27f8aef22ee2bea27fc3370e7a45e457282cb0aee25b485c847f074e1b1437987151dae45bc27f5179a1be43b239ec99d133e43cc21e90df0d96283439e90e8a2ef43cc21e86cb0e7a2c34874c51d0afe1702098ca0522ba04c48b550b7a16e4512098c13121d1447676d86a306bd04c688e813100a606bc10d514384a640a2502ca0522ba450a8bac2cb129d45ce1658944a2870cdc6f290eb21da0b2c4a290df129d43b616589429bcb26ac5a9c2cb12a128168ae9177140a2d4c6f28afb22ba0cdc874813100a6086c0cd8b0515de43cc860c6c70dc63dd26f2cde50aee457419b90e90262014c10d819b1efa15dc8608baa9bcb15dc8ae833721d204c4029821b21da066c7be8ae696a70cdc5a98afb160a2bbc87986c70dc6450c7ba4b5396a62b941d38af322e62ad25a9c5771bca44f45734a05a2ee457419b8a0521d245d44f88b5313f945d62bb915d066e43a409880530436066c8ba90ed1efa27d28bacf7d13d5281619b9179140a27148ba89f0a2f345e44fa89c122ea27a28bcd13d0aee37944f55177963645748268af0a2eb0e9c8b9c3c50d6a1b9435286f11eea0d8c76c819b008e079410d516f83ca45ba8b8c58f0ae51f9e05287e6a2df04348b6c251058545ae17b83588c93048432482c0911f069c4475169888217028b3c36f048e155a8b1c31b22c6169a8b2c6d10e3d) (ReplayFast.packedGroup 6 0xe2c1c38b28924f158c2eb892694170ea421d8dda924f0d845058b5302362f9c4934b53a2e6158c1658b532296250c5de893d067619ac2ee894c977b250c21e85dd129a145418491c51276156488b4a138716150a507c2790579282e8b9856306c2138426e82cb16a6452c4a6893b129214541c7857f1bae10e421e892b1285260e4c18a0293fb0cec7e6496782360d8412c896693db006450549d782123bca368c6d10e0d274e2898bd6937b251411c88b88ab31c2438386f31b4a17042e385591ead26be28a85830b8126261748de0930715c44b7c379086d259e72d82c28ac70d842fa85631251256e49d8671129924ae08d8d91086924a608d89279e6a3c5c21b489d83ca45b22fac563113a0d842fa8927125227144dc89d713e225645094929913a158c1b085f5124e24ac4ce8997132a0e9c4948e6306761adc7d1898892ab0e9c1c389291cc60cec35889ed1e0d24ae44e83611331249e4c189fd139a26b44f4489d8bea158c093889d12560b2c493896712ea256c4aa8959874e26ba494c38712dd249e165892712b224a44a9857d070e169c39087290d421ac436d8365079a11942348027014e053c3204927859624f44d68926925b1ac47314927874e249c49689af870e0cec4b7c3c506be1a9435a492b859625bc4958963135b15f46ff8e628beb158c1b085f51cb63942369c9ad134d17d66e482590ac61b4c4cf85f5138a286c4dc89f114260cec1c390f31dda0d7a2fac99d0bea1b1c4d589a5132e0cec87946d386c226f44ec89af1396274c4e6833b087a0e1c5de9151141e1b4a6e4cdc922e9036e06d903c941f043426d8a0e9f430e9c6d54f5f8716469272dc1f71bcf00741874dc98ac6396c780810d113a0b2c8a5893d12860cec6f34a0f941e37242534efd89023d7a72dc563113a2d4c1659173229624f44a18a178676437a508c3a71f4122761b0914c8b6711647bb45638b66158c4d445b3a2ea158e896889d0b66284450783091c76129c50b83a3213209842b14be7941e129c1848dcb2395284644e85b3061228442ca856d23a128468ab85b3113a0c24508912d0b2a2f9c25381b11cb6061c6dc85cd074613441e286b70e52169c2be8579145d2f9e44e85b30612045c2b1c5d909d216542d487210d620f141d18be68abb158c2ae8efca25b0d8488ed14d133128468db8a1101b60aa2872c2391ee5396e73a81b1141b097c15e49c384a615f4138489d913a270c50784a71b9215c42b583091419283e2b78487232d28362b991b12385282e05e91ba913b16cc2f18309022e270c5068f03113a0d84150859d1416128c0d88db907460fa426a8e5b1352266477e85770af2283a72dd175229a3bf42bb8579161d28361bc837307023c0c1b68e5b0aad22762d983091386283444e91d10ad61674792c2e9057922762f18361026216cc2f189c30ae215b425385690746046c1b0841b07d20fac792836d0a9644b40d88187052e4474872889ca23b45d44d985a7205a4532792c13b0272042a4e1c5b30612127c4e191c507ce295e1f78572941709e450549c38bc616cc1b081310612153c2a389c323a20fcc1c149c387d2270a50acf3706d60e0a508c2e10b2e282c8414a0d832e472a505c66113f7471415e49c38a9e151c1c149b78a9e0db24d9c5770afa15e452b45b388220d861b083ff06c2175c18683610bba0e848da830b1e4a117c8a28a0b13e626b41e791cb236216cc6b74361a36a0c2c4e191d3061a46d44e185d91e4a26cc4fd91c706c226dc50989b9138a27c44f28d95237127ee4d98997136e26b44fd8a1313e246e44f249fb93f6432c8ed49fb816e454a4e0c33b133926ce4f489dd138227e44fe89fb13660cec2bd83892239270e4e185e2935b0e2c1c789ac93873c94185830d13860ebc508899f141a2652508d1370b3236e48e54a0d932e0e1c5088a13143627c4506843d2339284650884650dae1c8c6fd89a2942326ac21e899c93db285421e89ec93870c34792899f1386043420c89e3816e278602c8144938727cc4cb8995070e47744ed89e106761b4a4dbc9e3138627bc50889b7235b0cec1c391aca3bb267478cce6508763c621b0c9a712f615f44ce85a30e421c9c4d286a10bee265c1c5833b0a8a0d84106890ea3b7168c39089a50d8a266c4ce8d990676265a8ecc47f0a2613e2865c57d0af625fa369c4650da610a2862d0c50dad282e4f98a0b23b20ddc86551d9938627bc50889b714330cec8d149f3a3b227cc21d89e69417278c4e189ef14222864505843b23394766220843d13b5374e21e8dd31be540de1c49036a28b27a44ee89c113f227fc4fd833b2289475e148859ea32b430c4d54f259e4a46548eac45b2109465679285d706163c948ca91d3875e16548e8d1b1239546568ca8418a39f471415f51959e4a0c3405b840122e645d42ec9153232947361d79098a397471400f91c9822e465a8e3cf01022e03848db515384b2454c02c8146a2a70b842cb91b7057a03f48a951c584be470e130801e9ecb01147b251c1890e06628dfc57d0af6289a8dec377110946ee0ba8140a32b46ec2be9194a37728a45118a27146628c48d3c38b23714656165914b232a469c4a151b9867646b2523c57b0afa291a8dbc25905c2165c8b7829a8a0309646f182e10b2e0af428085729c3f02b470f81689e4b)) (q (ReplayFast.packedGroup 6 0x6ac2fe8f4517a60f4484c84ff05460b2c06f8925059611f41e883610afa1b9c2d387210de63ed42ec895a9f6b16541d7847d0872107c1fd84f71db20ddc28881e50bb241cc25a84e29c6306ac2fe8f4508fa0b2c6f58de51e0204345de89409bd725041d486e7124924ae28a892a908f0e9c213c7210e3e1b146d28fb5084d06ae4d281ab122e10042fe8f4517a60f446f5843d216216744238df905a60aa471850b1875e25ec6cf87210e3e1bcc6d291a913463e7e2cc90609bd706ac48b8f451bd613fc6f24ee592f615f47724deb92f6376e2be8f78922f3d1489e819e835706ac7a2490d922e243421d83a91b3e2ef438f8729021a1aec36d8ddb08ce37ac3ec4ee58bb2269c338899492d33e7c24c488f84461abe03c8e1089ff100427f45fd8bfa2f9c22bc4571eed17f644786af21da3d1408d82bf05a60b2c2bb85fd1281223e77286af911e25a44ce811b057e0b4c4cd86af13313b960cf91b521d936b608d85b3140525a60cf888fa36a2672280c2e10b2e38c227fd1b7238e0ebc1f88500833f3d140cf84ff12d2223c6d6496985963b946d6492f92d20e9c49186e7125d41f607482a69f27258416589d8923f094c2c186f68cc315c48e842078772122c8c0419f833e0d844a38361033e0b2c4d0419f833e16cc88e8f45040e42c42ca891f0b2a252c4a1907d074e198248fc919123e0e9c7c9866112193e4e23e857d1b3e1c8438a8251057e0af408681e51f2542c617089ad20fb252c4a1892508fa0e9c37349ad923226b44864207a23a3d140cf907d040d40be288902e840f0b2c2d9889d074e16544d282070cc33c04728810d03ca3e4c8584207934a16cc44e83a70b2a25ec2be847d0b463df439082070e2a19847c9507d85963d14170897b0afa2694819cf7d03462242817c4391da53ee6340860a9f3f1b94819492b92561c2437086f31eea081c4f04f97a24627826d6cdad0b513e4e36286f3084e27847a0c4390a221752714c21f1f251b9e2be9142833f067c4f6433d821a16a439086c5133639944ce419f8dce44747a285d9033e0b842cb91c7236e040471841ab921e26944cd88910af6068c7be419f833e0b2c4a0894b0af63d041328f7c833f243c3ad89a5134e432c4cd899d074a10ec83e8f7d0b460cf410381ab033e082439087270e3e1b1437985f70d76109c4f0854507c6145c1c98e288dcf44747a2811b1e021b9c1658941129624942bd83a508fa450a373c9a513360e943734f4587a2455a6d6cdad1ee93d062d387210d623d1c1e383a715a90f261e48f748e0f3ee438341e3806a078a718c25922de420a6f0c5810752111c7b785c497a700648e449eda2e6267a1e8c3d122e627b24e9cbd313a62f824f6c3d1133d26be28a85c11c623dd2447c88f12451abe7a2902f1e811986086910c87a30d8481e85dd07a225fa2acd14b123d0f461e884071f2e0f4433085590fb6250c4a5890f08fa0ffc49f80a7135e37a449286af04b21b0c6f089ec8ab342d433083d11f2e227421e8f9f08fa14544d782cb12f609642ac892a935f0e9c1e1843d0b0626bc39b86c50e2a2844128810d13d942d616589a49f3f0ffc88e492b88fa15041018209216a27821e8c3d1021a17743308f97125625fe8ce89a6925726244bf8941128624ac4a5497f93122274165899b134a24ae2c08e650a2a43ba44ec2cb1339171e21e844117190f468a283d10cc224ac2eb866107a23e5c44e85dd0b8e0b4c15f825113120b2c4928941129a250c4a585831f3d171e2eb866107a23e5c44e85dd233a452c4c4847d0a2a171c39b87390de627840f282c304a20b2c49289411286160c1d486f6913b2274495c2590b221034495489d93e6177444e82d3057e09444bf899d134a25ec4d3899b1f3f11f44d783a91f3d22764f985dd113a26924bfc5810b0625fa44ec47d133a25ec4d3899b0b0637bc28a83a90e6e1bcc38a889d13c1205e21e8441102d262621e919e87a3175c1e8825913113e5e2eb8de487a30f442d68f96a37314744a443d18cc246ec8cb801d00320f441e049e188fa13e2330c5d7023646e4330858f076e3e5c13089e107fe472e20380bc8cc3046c8e885690ae20ec41df82c3239619844f08a03053a016414b80f702853e5e7cb9196a3730d848dc83b1077a0c4a8e8c11b12de3c128e5c11b13d9470e1a691c4a373046c1a484368f9f068c3e7519d859625328bacfc50a8945b623f85870a26070425849ed93da465a8aac0190179454e76b9151901e13da8a2c361207944b60868e649f4f046c7d350f386760d7a81ed15513413e8e8c889949e67027c1e64f19870e3c625f3d0ed1339260e8a589a492cf24f416589969257465c1618019003a0f047cc45f587120d7a2b1cf330d910d862fa811b0ac60d842da8be686c3158c2fa85d702360d84495896713053b7e1c78f70977b15ec76f45f5977a17d27abc23911653c261dc90989e0f1afc6cc4955847222da493c5410e12255438345f5924e17d2779c2390a81396e1dc85729bff08e47b84ded8a2a3dca6f0c10d142125563798da52351249e2da8927133e249c1b0899912aa249c4ce8927074e0f1435786c3135628440868be692ab2554493899692ab249c1b089549b933c246e74955933e26744cc8955132936461c38ded1cc52ef62eb856296a70e2c1c38aa89653) (ReplayFast.packedGroup 6 0x29f416289c4835b014c09391d3183e06b419b83771e6e0bdc1ac837906de0ec417384330bc204e409d8119003e121c2538551042e3e747cc8f19055210641fb8d49149625f46ac8c8b183635346b1908d19c53c662008f9512fa3c642208af715ea42dc57d4f1995b62b7485b8ae0835b178478c821123ca432c8e9849507a60aa42a884a7090e074469b8d1f183241cc6bc8c911a0208ac0ed802303593c6660f82171e32065c0fe4f19983e479486591d30a9e085c20c81fd075e3c647cc51e794e60b5c51a4f1987e60fbc1c14a5394a63c646554d77870e11a266acd1d1aca33546bb51e5a196478e2f0841aa27f11045c750cba3a6432c10b913f061610042aa8551094e15b424385e10656478600f838308be046421b513fa196085c02990a9861e121485450cb983e014c8e981fd003a065c18784010a9e0cac1c184391f2b386c4be4f1997ba2dcc19d8bb49ce310e470d4a2f99ee1ccc51782d71bb128be518851d145d386e4da8d6f99ee35bc1628dd994de14745364d6fa27e26926aecd730b7e357266ac4ad1add307e8e9812709063c3c28485e1094e0cdc1bb8f3705ee08447ce81ef0a9e0d541bc801f05ce02d466a8c1f02ea0aa48dd80931496322c6a48d591a42306c6a68d6319c607647384d598b7e35646ae8d431a2a304466c8077044a12b40ec8dd89a9332bc68e8d49182e357c81a8cde983f02d42008053183e327c0a08ffb219632bc68e8d5f04da386a64fc1390126042a60fc9d7021a327c57a8ad711722b9460f8aa0993f262464f8df315562bbc55f8f1915c1327e39087290d8a1b6c77f8465153e0e1c5594c1f8636111c64f8c1e99ab02d47ca8175055246ec0498a4b19aa2a5654a82c513fd335666a88c323bf077c0ec8c06a3b70e1c19a4f958802476c086814102ba2bc457e8f9515c5476e58d8af115fa2ef457151d3a3a6476c8eec54d042d476e0fe8547032d474e2418547094d47260ee8e34a38f30646a581dd1a3d45be2ce83bb04ba15ca8afcce1183232c46b08d4b206a347a027c52d009d3ed67da8890903f207c57d49b994f20b144dc4dfd8b3a37f2876c05306d9208620d8f230821207e8a590ec903345bc6f987210d62398c5148faf14cd013e241804f094e16d48af4817902e207c2238818903b208421d881ca37b343c8058c0ca197262486551b784c61c924dac9b51351386e60b8d5f1a3a331c6a48cff00e2402c0bd8e1aa33f367477e519d82da178a71bca6305ae28926b7ccff182e34746b28d6f004a402c71b516f944a3ebc531515f809e120c253853309d1452e577843d15f525f64be89aaa2871c9400f480f811e02442b945af82ea050a2d5c099215904fe2bb880e809f04fc8868213090645bc027825d0b22457c2b9404f827e013c886916f0426120c2d7829f016216ac04d81448b570a7c05891430ae5013e1bf804e8a07074414b404fa21a3dbc8b7813f04263e0c2818127090613b40ff8375009e457c2d5914aa2df04fc886821322de0aa405891738212051a8b7d10d04263dbc7c18503024e13b40ff853306ea0dfc274804f9ada013c1778d66a2bf026c0488144a29715cc04791438132051209fc533027d3ee60a181050289013e6b68d4b18ca35c4035835d06823ee4027413fa21a084c7b7850303de120c0e883750702007c1bf82e7094a0be41858431024a450c09f914b1e46104414e829101f603fc0a0514b84c615cc09381ff024a450c09f80e90b5a0a848a2cd67183235c4632832d0e2d04fe05e8175027d450e092884d028a05b405e510d89062c7a876cabf15de2b446c88aaaa1972a845728af515ae111c18d8d64a193267c4ca899d132e266421e8d90a1630b1485850c191ee07045ea50b194d2299c53190df14e9415e1df8432a0672674223899aa05315e45d04fb5858a22927b7c4831eab07c47a2c509163f0dec28649ad871e46ac58f492b8cba0af2330c5151bad107e0cf85e1083d10864d68f3c883f260c330892b084211f44a8890f0aee107a495c4211bca24ac16589a68d7f16241d4833b088e24bc35f84249dcb102c1544e31823610da6f5c20b0091376619681c49b5f43046d54cc385ea0caa5e9c47d09ed292e6018ca319de33d467d9035199d27de19d8b66925f111c49749ad9eaa27824b0c59b09a1256e1d383a515a924be1d48dd89233144c864445188a23dda336c0a70cd9245e37089f687930f2473146618cc2455a407c5810b06292a330c5df033d17062c0844707523dbc2e04565833e0d2422990908843176c0cf43d1901e36aa0cfd14513da067c8a5819f13490ade1bc91bc833f15947a2819f04b20f44330891708020a8c15b82cb124a11f42be841f9cd2222215bc2b7121e26ac2bb9032856f243c4ce825912f611f412c82510afa367c39086f30e2a3b9423e84390842107c27b8ed90a22080c76982b70bb2092c661490d925e25822b2c9ad033e09647a2895b0aca2434865847d04a222744cd83a92051243648689188acb15944d6c95b1e8a11f40cf825921da0b2c6f5456592b63d1423e819f04b209444cc89ad219622741d3899b22be15924adc661033d1b9e28a838f1bad13fe24590568357111c213419f93da067c8a581aa833f06ac7a284ff033d17f6356864689ff11f42bb8dae86c30b2c444419f9bca067c7188401075e)))) (q (q (q (ReplayFast.packedGroup 6 0x2740a080ff237506de0d685e11e6e06dc89b88dd0426067c476c52b1e1d237624084db226e3cdc2f08e9f033e014c0d78215061e3c5c40c82f5225624ac0e7915c836f06b42f081b7033e3cdc2aecf0f0a8e207a0dbc1ad00a60c3c17c8f370bc206dc24284a7042a084c2ae82f5003a07fc29d88dd06e6074447682bd10420ba2476cf51183e35d246ec1ad00a60c3c0db8485094e0854109855d003a074418782f5183235c468f8d671a96077419688ae8abb0a8412c872504fa0af20dbc1ad1ede12942a781b684e715dc1398df2836f151c2a88053061e0be417a8f370bc2085c7ce8e3111ba1c9420883d50b3a0fbc1508cd5046e23b448588df0aba06da46ece311f3a09442b5825905760a8411b81b7082223cc0a0809f1d120fec21c88dd1be633dc39086b1079a236428e88da91e7106c208815d01fe0fec21c88f311bb231c46e88f711d6364446948f39be633dc39486db08ce23c428e88f291db22e421e88b6836f242c48088df11da440448341ad8bc206dc1868059035a44dc0d782150a5e2062486c59b121317cc2b9481989b6155c1b884d320da073a382ca5d17d62de45e5833b195507e61728a53224216a453a87290db60b146bb89c6836f06b420885990902136c89b81f9036200640c58187036e0fa426a41f9835a10442cc848109b6014c18782f50a5e133a0d6c5e1035a07fc38281f88e5f008c01c41f9835a07fc12381f9035a07fc39785571e6e207c02c830904aa24240ff81b1030e062c79b8411121a0b9415088191ac12436173893692130dfc48441f98aa217840fc48c980fe39ca0fcc1ad03fe24340d681ff0e0a07e21f3cc8b114507e620883e705420b9425281ad03f23a7c12a88c9103320644bbc2c714e5206651784390b7e3b0440c48c99a6633ec1008d4283f30f9c252849f035a07fc8ab81ff119206541508f9d046e230c0fc8ec1076e295a0fcc8190a223c3c0fc48c9919207ea11bc2371806402c67743e787ce06b40ff8705861a01621f3c1ad0e0a07fc4ba85f3061e127c208859d0ae60e8c1f383b707d209548ab89770a2228524bbc5a90e421ac467b897712f227367318ae492f327341628a7e92ef10f41e28ac492eb00740e84973852e25c604b85728e0b06b420881ff00b20c24252849f0e0a07e42f9819911ce007a4aec3090be509560ff8de4835b06b412382549273360c6788d8a926f104406d841a91cf16748284255835a1cbc473855706f60952464c1f50a1909560d688e70e5e17842ab85110a760164186830904aa0dfc49b8e7520f20e0415088c8926f155c1bf85e11213129c781856d0ace0e048788410903f120c2868e75094d09562888937094e06c473a890903160e042088ec10b3a15cc1d18255103d24de2b6837f07022082473c1ad11ce24361b4805891d30b1448745f384b617ca473c5e10a8e06b44738705093e24dc18683090822106c49c8ec1121a04e409d895d074623a4150859d0ae602646fa48e991d204924aec81f12420952486c4111d82106c07483d506d6049c4eb8a1507d20fcc1fa857305ce326c4ae89711c06096c53e890d0b7e35746a18d5b1a663314654821f00f201147c64971803e074403d825d14fa24342df8d5d1a86356c6088d331952087c7b2495f87ee0fac2b9495d998e34d46578d5f056239fa49cc3ef07ce0fc42b98939027204ec04c810b003e096c150493981d2049c21b89d705ce257400f81d104ba24e24aece0304b624e653e8921121924de0d68058924346e44a5425584aa15dc67b85a30e421ac44a2843d078a257212ac97512e224dc490895f08fe15fc12a8fb6921b25e44bb897308fe2432474c0d90215239e38281ad03f1207e49c897912ee248c4b982551db91c162a38f0e846f477c8de41ad835a129410a917f046d185688685088be7097400f4237835a084c10a84a5035e207c1858d9d0bc232cc20c85e114960cac29d812701d202dc30a8375003e07441738237193e050407f8c1f0be508de21882a10202275c0848269021a1c144748c0b11ce16fc6a78d7d1a4635ec69d8ce5029e08da605cc0b0b7e25f2605cd4f183a077469148e99b0234bc6ab8c2919da40d465e46158bc2292c195853b0aae14440e88615119117ce69a8d1d195e331c2f98d5e919330646b38d4b1aea35c468f8c1f065a077416988c71b4e232230ac1d101d210c41508101021209a4382826903a20cac4be8615116a111c22088e88c2b1854223844111f327a41628a8c8c2b23e46958d2519a6344c6048d0d00e60cb4017814f043e185247cc02d11f208840ee8c0b17f63094600804300f238e247cc02d194e335c6078d511aa634c40ac8077065a089c30a48e791f2239c4858bbd11d91c166138cbb19d635543828d2c9967100415483d3003e05d40e882e72376024c8af4c8b85ae229260fcc191ada34dc6a58d611a3e00a40388045043e056c8e4481f835a129410a85e1042606bc0298f170836207c2084a4b87020dcc2ab481f861e0bd46e6881f06ea0dcc0e882e708623c8c09282630e4a0a841fb8c9b149529f66648d391a42358c2f98cb2949735e46b68d671a6e352c11b8d1e903f155c288830f05ea37344be8a4b0862208413187250aea29f42d3881e94fb1c8438f86b11b4a170c8648e37058a398c5334a4b8a2210e467b89b4938b) (ReplayFast.packedGroup 6 0x1c3c00980051d89273e6e680ba91e71b8424e48e7887a37ba40cc5091b661362382c0dd052d18b62f988e6899309f42b941f98ad215ac04e41ad8c6e1802098c4c90ae5013e098830d0bc204c40d6804f07a606de0ba8146809f06dc098804f226e06bc185848103f208362cd8d9d121107e609881b7035a02dc0a2804f226e06bc185801f023214bc098840108be013c0db81ad016e051c26d9137035e18b40a28f5d11e60b940ae8819198a382c1068cd503f21c12479c1b7009e44dc0d788f2938302dc8b9404f8bc22704027462d855202dc31649c1836e04c40d6830b139e32cc529801f016a0514049862d05ce0744148462da2e60aa2027c13114a606dc0d689cf1966270410c81fd0c5a013c63ac36f0aad27060db830b035a273c659801f016a051404c8119028e36742aa854d1d5210042cf832b23c215cc241835891e7270412c85e102620c2c4794a5382620c2c0db8a53196627042f08c749967121c0d784a698eb096447949c1836e04c40d6830b138231d410c49c19ede31d410d81af138131d60f68c5494a706dc0d689ce91db427447684d0945f0e7c2ab48ed8a5607f2106c377145d04c609888ed035a294c4db84db0419294e0db88ed02621554517837721d923b60988f3511da06dc89b830f05ea06bc0d68a5303fa28bc10c4a53a26e0c3c17a84db09023c5c0d785e12256073c86e84d4945f15348a741318262478a4a4c1470286023405e43f79e7644fc5d9413187ee04c44a481b7035e28bc0d68a5303fa0862529c1ad036e0fdc2a885e101d207fc0938ce30aaa43b41bb9144945f06b44b3c39f1fa925260db81ad14a504c62f08411036e06b44e78967035e3dbc184813104323e74517894918ab0ba44bc4a2f854228bc12c8c548263155487683790261259e253848512ce3c0a4e7c551139d0fde2f081ad036e0fdc63a8cb314a606bc07481ff024e0c3c17a81fd043215548a28ce3a03a45ca659cf350c5931d60db81ad07ee1294529c21b14a6129c0cb84831041294e2a8821c87ef17842088a5318ea06dc0d684a5061e3cd417a8cb304323e744a483d501d235b468f8c651a963ee4022806b1eb60aec6b08eb707ee0fbc6588d7502b209b47688f8a996703a40ff81270aaa451263ac2a104b2167475b4c558572036a529c1b7035a42a410e4a4b894e121418749c1a38a007c08b906a92f3007c08b91ce92cf15bc2b681170162036404e494984b237f2490c59d1cb523768389028904307f410d462d809e3c3a2d7c62d17fe31d45f941b78bc206da2aece63128506de6f281b70aba44dc26d8481061a39d447488210b5e3bdc1238a4a8b5f455c6f98721033e16bc46e48e98a5614222aec1b7061a15748ab482186f6459a2aec1b70aba23a44108ef70872067c6b748219be61c9c3498721033e20842d7c5af1306259c16589c091d315740cf8df3066e16bc390455d836e0c342ae48a58b7e33ea2d7c6a10b5e25e435082c5132e44bc4ca45af94c229a48978a5e8abb120c2ae8cbd094d15760db855d114a120c0d685470a120d540fa8019024a278c2d748a5861615744528c1e91bb1ca436d893d12762514474838708ca10e421e9085128522960f991c51b3a23747f54821927a24ec4a48889128a0e1c6c98335128200d420087da83cf166482841b7a2ae37940f381b7226e06c40c38caf193e12046868cf0836f24840cf8e71036e338c0db8cc71242067c0f38247035a0bdc1bb8f031966229420883b710420a847e048a59242067c47441b7836e091c49081e7114a06b44dbc39f06d906de490819f036d229617b8359041b0e7c8be41e79bca079c0d689b7094a06b41238921033e079c52982f7033e127c10688e9114a068453ac2c71319229616388a4841b104410686b98be61ae2106c8e9054233d41068c5494a7136c5298337136d079e6f284db03ce24840cf81b7033e386c21c8ce283cf24840cf81b709b637941bc81e714ea1042517c1431cde0512490c2470906248440f84a7066e3cd4657836706a239d42ab85111a4a0b4c15e8a2e9a4b369c6f24921835a34944908f0f0a920db2490cd251bca0d4419b892121d5349618782f70ab923a647489309a470b14532492185962482686c569231533c67cf841099cb0ddc2694ce39d82104266ac1091aea35e42df8d60999315541b64cc78232415a35cc3b70d7129d61db8cc683cf067c53a81e6998f10c41bb8820998b120c89b852b1f0614220dbc1b71bc932f673a8c1e996706240fd4caf831606c2655c09301bd327e00c81b093ef2e3c4fb8ba295231b0c77f49f193e20b145484c2780fa034260fc4830a5a1422605c0e1052d1856241861494ff0a4c080829a94fb07446fe4a75876e1042529ca53145f42c48754921927e251486f894283cf28bc21c8431066e079c49082c71bb1079e6f987210de6079c5368fcb14dd079e6f987210de63ebc51881e71249295e4a882c714e9294e8a58b131c2e2c320c1c18317fd28561df811912de271e2198119003d25e6162899e836f43241628a6314be29a45338a6f12b229820d6c1b7061a06b402c493786f2030a0d6c1ad036e0c2c2f08937035e24aa49bc937035a06dc18585e1094e15b42b78487003e237605a88dc926f06b40db830b0bc212942a8821703da24ae8e288f387a60f3c00f88dd822e)) (q (ReplayFast.packedGroup 6 0x311c1bd8c3f06fe30f417783811886089c61a8221186e08b461d806300c201ec00c853503ee07f410782ab057230c4616817b1d9618e42f5c5eb004a2fb28e9c375188d47260ad90e504f630ea8ded1bd0322064c86d51bd803a0caa8dcc4f3186946de1188e44a33303fc71f517f8d5a0e528bcc07317d945d601c8009064145ce7cc81fca2cf01c45f6515d80e2396a8a8c5211875443688681d0a29f003c61a832509523e728a2c269039d035607480cf02960424617400d82ae00ac136800b1c8a391c32780110395002e005800d01a944fe615912f851630ea4b8c09512e144a607480ef01be30aa815c3d507ba40aa40ec14f185e20745f6510d89763112885c59b050a131c2b9510189da07f287bc53b049d43ae196846b188108a602182291c89357661c827f18552076354802f186e01e40ef8025007617fc3418e2d103a30cc110817b05da070c623826907020dec6218c3f196a356c0ac815507aa30ac7ae8c2c903b1aa461b807903be009401d86090d5a181c33285ff0d0643ac25490f1188e0e041bd8c43187e01146ad83d507ba30ac07f881d1bea0a2c6168c3b02a63572878cc3703be01e4112853d1f3a09041008c34a1d701e47478c3f06f6311c29e820384060e6a815c0e718553da67ad8c348dfb01cc01d46a9865a2fb234bc363186601e434b86a90dfa390c196839b040612a4703432384fe30e2101c32d1d223a3c1918203187e110c1bc8c4283d708ac0f58f690a45148613c8c3884970ad42de820f20d6092c27685350a761484623500b808640aa7accf5b18593a5e0a78e6d86e6310a001c1c90c9638b4001900a89fb07745f6436397da0bb603c822f03ba0cb48494243844200b438e861d1c6a05e40bf870103fe30d42918f5903ea13b415a91968407003c1768c45044a14f403c802f0c3e1874736867f0cbe0d6c1018523095212b46198e97186205f47ce8c3484070bbc179800f00f200bc1b1869f0dd213f41018242a1cb439461780fd1ed943960a48c2d020232aa86ec5d3188d29d683a8a74a1b70fcc1f48572a197479c58d4a559b3e295240ac7cb102943262f98f1ea0e70ea4839507585960b144984eafa0ea1faa6aec2231ab903460a88dbd0c7619140688eaf02253ff61548f1e98c7293421d8a4e90f7004c18f484f9a02347c0ed8c188f8f1f1c43d80a7109d316e6318c5b17e11f9e7fe8c008f971f2c3f38852991332243e850b783364172644c8b902c220c2641cc8917ea077464150b1912242e445d50a9881e101c22f508d803a0c4a83cc3af230141de1c58468a0e70cec8a88424a0e315ac2b784ce995333640778ca8a0db15ac83b4b8b9bba2e2c76550578a2a4392828c37706e20db281ac01d0036098a7dbc4811f6d40a62c990daa04b15ec7bc411f80360ef408f84369fa70db419b8fd2a03f40740f689faa03b007c08e91ce9cd707c402b821a9a2339ac38149f580fa0564068496b824e34420e3c17b03b6071a43bc2cd10ed246e44c89f50346246a477ce930625223644688ef12d5402e2ff8036a00b0dac02b4d1180da356c1ae8d10903b037c00c81d6902f205c40e8826848b01e41224fcb891214227e2c1f103e606ca7e0cd1f196209b46b04fb9891214c42844d3b846634ea7dbce1b09b13ebe14b89731fca03827d5cf9903ed3bee7978efa9f2315cc26c8e031f213e560f682c29f230a140e7462d8c5a007a7c6d17509393e2e1a8909099f30e041bc8ec899e7164c29884d0980b17cc8bc469599e61a546024cf399e607740ed8cf899e733cc0ef8d1297f300a4015802f17f13d4621e90249e7715ec21d8dd49c3f01f40a58e1e9e470ea47d548e9891223a278cc08d012210ca76ec5190afe375a76dc52b1d913b466808d4b03b2347a763cedb0a89316e0ee8c5a9cb7009472d4ec5804a00e2140c1d503a20a047014ebd805e1b72745c08501a13a0e15c8ebc992b325c1968c949cff10740904e7385f60c42738cf9903e939be25b85729cb7077c01b4e4185de0c8271ec0210071383e0ae85ae848b089470782449c73006c1884e33803a006c8db4e2b890213742534e1b831e073a6fac09301c137be00780150e393766015802d04e92f3e1a8843696fb20a45be840b179d038e04580e29b271ac48024d918876119a6c5c1cd0361360e2b6896f0865360628a89171ee935f629f8fc5092d223e0ad888e89af135c2d14d3386ae10c2156c5150aee11fc6f98da719ee4394390872702b61bcc37785f709f212bc01782ad1a6534ee23e86e50de234ec24c4d6fa1ee13da002c4591d8100060208001000a38aa6b1c4ad1acd357e37086b1093a0f2e13283ca9abb00a474541ad822606b401c4d5b85de0c7a6acc07f0292044a6abc1591d05355624185089aa7122477a467b823644a21f1c0650cf6354a1d5c07d07560f8a6a9c2c505b9354619b8506821f043c7324d4f887a211a076c0ed01d630026a4c56f0ace0a5a6a1c2591ddd34ee4f0819b03ca085a69cc47b0e6e1ce439d86e10dda17dc8854d359dea07c47734d338a3215e423f84f923323dcc258817f00f238a2698c54d043909161128244998b03ac6624d2d80d238f207bc08b01ed031601580c49a5700b480f4d25808a3eca678c02b1c65338e0a68ec699ab12b47c88e41039133160a58c2694a703bc2f3832d1b7a) (ReplayFast.packedGroup 6 0x1bc5f6405b82b20f7483e8618801b092c61e8101188e12b406c8c2b02b20f740c08c2d00c204c4021805b001630d400682691eb630ea098c283186e0c8c8bc813118810c8e1258c3d050630dc06c8c2b02b20f74030807b0c3203a4754410181b230ac0ac824b187a0f740c08c2d00c201ec08082f10c32391c19180e904d209b46178c3b05c6045c0b74323820203646158159049630f41ee806100f618640778bec85070a0c5f641f9895a13f40fc4283a2ce03646158159049630f41ee806103ba07e42568c47188a0a0c178c04506f630fa141c0d9185601840ac8c39049630f41ee807b0c32391c07482691cad07e66658def064906060c08c470202060462380d918560544020824b187a00ac030861f0d1a0dec1c08375187e310c62082ef07ba1aa418f4181849630f40fc8c33095a0364615807b03020a0c8bc8227188209b41b9836f1876310c61f873117150a0e1258c3d03f230cc25680d918560544020802b00c2187430f8e190d1a0a0c1788c3709fa3ffc5f68015000e0c940658e0c85e3036461581f918660a0c1368c3b049630f40a88061008200ac30e8701030212b417485bd0ca6149a141c24b187a0364615815100c20104015861f0d1a187470c81f9186612b403d8cf104f7192c0e58015064200d45f64181849630f40fc8c33095a03640868c2b02a20104015806100f609a412e809d0746089c30e861f19e2391c3258e190d1a0f7c27e81cb002a05ec0c083210cae078a113c24b187a0364615807b22f231041b9836f18863b3461f41f9844e00640fc8521039d07e662281f922f2459c6208e81186d07e662284b704de036408681f918560544020806100f6006c00c8cf11c8e03a41ea81cf04ba243414a8d9d0b76105a125c0d91856092c0ac837d1885092e06c8c2b04f60bc4619826d18762fb414184a904d200ac030801b064630dc1b88c4105d20b8c8bc85bd0b26471412581db188a30c425a84b90ae6311c04d8c2d00821874380852909da41aa125c0d9185609ec1368c3b00c20a0c2548269064630dc1718371188245e4174802b201630d47ad8c2d00821c7430e817b0e02092c618432386fe01848b3828309522fb40ee900b186a0364615827b04da30ec1348c470646090c0208f588647311c29e82f386e23102178c28309823112141c27b04d20364615806100f60df41bb8371188630fc6208159008a45e461c82830c3203a47b68bed01de30ba141c01b07aa0caa13dc0d91856018403d801b06fa0ddc1b88c43187e31040ac804522f2391c1ea832b06fa310c06c8c2b02b20dc4620917900c20ddc61f80450056187470c84a917da31142608c331f6207240e38c3503ba30c48338c36807700ec00381c284df00648a2426b86fa0ddc6218423187d07a625f8e6e82e31aa48498bec82270aac76540d981b230ec049809502e2044c61c82c31c2905fe1bc8c3e82e345e46208bed00de466461741319d023112089c0d91876044c61c827b21c9044e0988c33005a024c616804100c2019430e8e450c3e18ec70c87011c861a740898c4702e20ddc1bc836f187a3104256817f002a3ffc27e8c3703d213b4329852283d300640fe80c3049905fe7488bec82e3024c616804100c204c4619802d00ca18ec30f869d0226311c7228e4300f6006461f817103fa0aac7658c4306fa0dcc61e8c41095a3a3c5f64171987e311c0208061005a187c34e8e451c86187438084ed1e1e05c42118c4306fa0dcc61e8c41095a0bbc291832107120d020b8c01b06860d6c188411380f600641bf838106f630f46218c3f08463b2c17785ea81b304c4619802d012630b4020809500c201ec00c82d302a6036408081710c760dfc1c0837b0c3e30f46218c3f0d3a108c76582ef0562044c1a2417181b204040498c2d02a604c4619802d0082018403241638ba215ca080d17906ea310206cc093185a054c169813118660254030807b0032311c06c917918820dc41b9836f187a310c61f84ad0b7e108c08086ff0d3614a438c811389da0c8c61a4101a2f231041b98c4306de30fc211863b0d9a044c225812708c2058c0b88c2e81b3311c0498c2d02a604c4619802d008201840f4861d1c8a3864721810107aa03641fa8c3d095a3e3c192801505e60bc438e81cb04de09ac61c867517da1c7c01a85a3188a16ec4154101812630b4020806102a604c4619802d0c3a1c0400d8101188605fc256832b187905fe2df80610a5213b40bf410186fa30f461c828302020392141c131186612b40168093185a010403081530c3a38641698097012a006413482831f62072c3258573186a05ec27e9003186230dc2418fc51f0507a60988c33005a024c254817f09da12a46238c2d02a60104030861d0e0214a42df8cf9188505fe0498c2d02a60b4c0988c33005a02540308019064630d40bf863903d207fc5f6900b03b6327c61846398082018432d861686470afc0fe4131864604c2266c4c7099a15ca2f5c34505564402117c4b71889089e00c81d0826300640e7406180c200640e780610262311c11891508263018400c910c80c713140984061986608b461d91df05ce08bc623837b187e0dfc61e82ef0702310c1138c35044230dc1168c3b00c6018403d801b0556471415c8c2d08463b2c31c863d0d3a0d14276906b186205ec2f551df845e))) (q (q (ReplayFast.packedGroup 6 0x172c17440c986a21432030c56f0ace0a4a02dc15b0db900ee07480c10b5d00ae03a803a80231fa440082d70fd5003e58f853880170d2c7644007830e450a001c003187a001c1be80d51885001e0018c3d02e2003c619822117da459c01482f5000e39140228377187d001e327802b1882000c61e8bed02e2003c61981dd22ce0dfc1bb8c47187e14f4022800b065612a400382431875002e5f6802902e2459c0078c330442000c61e8377187e011430b863703ba002c61a83d500b630ec03085bd05d20b9c13482ab0572070c616801104d60452030c171001e30cc110916717da00a40018c3d06ee30fc022861f0cfe07740158c4106fe311c29e8e3503fe002c61a852509da0fa41f98faa80b705c40078c330442459c5f68029000630f41bb8c3f008a187c36781dd06fa310c65a8663005631041bf8c470a7a16fc38d844d187230bc230901a801700ac6208003187a05c40078c3317da0774014804306fe0914623400782e2003c619822117da07748b3802900161c74325800704d209b47068131185500ae00183711879000e005800300b609a40158c2b01ce037c1f880ff01b2310a015c00317da05c40078c3303ba08840158c4102fa459c0e281590296310c6178c3921d6406a02dc003005631045f68171001e30cc11081dd06ea311c030805b19aa0dbc61f405b81d2002c1ea80c900b501860078c33005631040be8bed02e2077411081c91c5a17fc32a868d0006459c005803700123a5c1928c2f07aa005461581591cd9000e0078c33005631040be817104422fb40ee91670016018406683d501ce038413480e9000505f625691d2819b00ac6208171001e30cc110916703f2474a030c02b1882474c0b8800f186630ac0158c410442459c0fc83dd1cd900ae18b8171001e30cc5f681dd0055016e0708c2a801f003c620836f187e018402d8c3c80c3003c179405b801e3104736800f188205c40058375188e016c066814f02b230bc61580ff01bd016e11282ef008a459c5f680290016391472180611bba016c1924061844a459c5f68029196a17fc00584a91c0e30c472d80e91c7e30bc030912881ab06f461c400f988a05c45f6800f187a035425484bb188e089429e81bf02fa077c6188c390d2e3704705827f0a4e30ec61585bf02ae310c2f8817e82fb459c5f6817d001200947488c310d1612940c38665036607fc12041bf8a7a2fb419691670bfe182434186ad040503560078c3d02e208cc5f68e07186200940ef817d0c0e199487880d503a106f68e48159185505c60b88c368303386c705821a82fb0cb437e41719d5a3112098c0e901bd040670181d080b73574815403b844a3912015cc3d18660884017917900160d8c623837b070230fc621804505de1aa4015861d0dba391470c85ff1c860c7c8158269037d00ae005814f02b230bc615802b17da356c345868d1c32182401e803b01d2016a06cc14f185d03561198c4706f630fc1c08c430d520bbc0228179005e45e400581bb030e063c6188c35043e080440e861d1c8a38a432f8e4302fa0c7c19084f520560f6c1eb83dd0dd630ac157912e819b05640ad913e80c303bc6ae405b84d2037a015c00b07aa005607f80e0801f13048de81d0801b053c65a400b8016310c098800d0016310c0158c3706e6310400a800f186601841258c3d095a1aa45f68379048e09347c781db187e14ec3458c310e02083c8dc8522801b002c62183731882092c61e800f1866003403081708057092c61e800f1866002c621837317da0bb462040158016310c006824b187a0364615800f1866002c621807b002a052c0668c2f08de0e045f68379188e30fc25682ef06e6310474886891b7a05d406a8c38802b016c06c8c2b001e30cc00a8269020230ec1258c3d0016310c0c08c2d0056018430f86170cfe196c0e581d7037a13f461b85d3188e3d6c17182e9186a0aac2de8e610a4e07fc87b41d7801e30cc0c08c2d00c2402c7b441cb84d212b486e40158016310c00a81318702311a080c24b187a0364615800f186600ac030807b04da005462382f11c8a185c67886030c9e040418d831d026206fe01d8bec8263003c61980d9185600ac03d81bf0bd200c45f6410181b230ac030807b19e200ac722864f1c86003c619824b04f630f200ac00f1866002c621824b187a0364615802b00c212b402d8e451c86193c0e5801506e60c843548c4080b7002c621804502fd003e0c08c2d0136006c00c81cf03a208bc486400da2f20dcc620400b8032002c6199145001630cc00680d9185605641258c3d07ba0604616809b0132018403d80191aae18c4346805b1c8e010c022800f186a30fc19282b9095242740eb8505051a15ca02dc019020100360058c330032003402d8101844e12a40e8405b9876016c1258c3d00f60364615800d1aae18c4346800b186605641ee8181185a026403080191c8e003c19284a905e2075c62382951e3e165c2df87a880b7092c61e807b01b230ac0068d570c621a34315800b186605641ee802b00c2016c7238229229d016e0c08c2d01360a042548226801b002c1378c3280170364615800b04da003461d400b849630f40808c47095a0364615815907ba018403d82270016391a006c00d185e092c61e8181185a0364615806100f609a461c8f5b05d230d42eb804300b6) (ReplayFast.packedGroup 6 0xf5c5d14677881a3bdc4f843919dee0c3489b89f1072227141c386bd087627dc33b88e48d7b0e1c50c8d07184634a40ed890489e71034200840b17662f6c5cc8b4714a20ea42c484f3179a0c3489b8b7117be23dc19d8d950cef349c68281db184113ce128847d0cee1b9424b426b86ee0dfc2b7850704d50ac62be8577149909ae27982b10802103420580e904d510268e28a89058a2792135c37d06fe09441e1831704d60c348e285f303fa10245898ae10d3a13d457d469d827e162452e4409881229642d3871f0d762b741d483e10876111c5ee44098d3a2b647bc813f08111a762bd83a909ea368c390871f0e2a1aec23e8f9b088e2df227ac3a908760f8435e86c50e2a366427784f51a8109ae1bb837d1dee0dc418b826b0d3a1b0426b8ef70d9a2cd45b483870676361c1af86a30e46367c2f98c628d9b2ac421e833b1b0e0e1c54e46c1862e135c5988ba51ba62d9234ec6c1075210ec34e8b7516aa2fac8c9858121891b064fb8ba916662d9c1fb91a28d3b10ec34e8b79235a2d7234ec5810d362afa135c37706fa3bdc18b869d17b62e64122826b16e2160434d469d862e1a745ee8b95088e15dc1d486c08d3b2b5c18b857b07521a745b984470d811a762bd83170d36111c57e469b87522ee479144f386fa0dfc198c56b0661135e2bd83a908761b021c8cb5516662d648d38b2285630df41bf856b05620cc636685d485631a6c200837706fa3bdc195837f081a0ac45a18b2b168215ec1988edb167a0e4459c8f7d118a069c4d843918ade15ac1869137009e136c02b84d10be6060472543319dee1bfc59f90c716790ac634d840106ee0df477b832b06fe0dc4206840b0d3a0ac45c28bb31d923bdc5d783910662431c5d84331975e136c1988cf6872340945d543318ade15ac26885571b1213cc69f81fd03ee21e412c81808563102c200840d06ee0dfc195837d1dee1a6c34e871919ee10041bb837d1dee102c206837f0d521a6c195869d01d2135c76d87190e0e0c5c8e2801f0daa07f47b1807b012a326c39985a304621c9c349832f06620e441588cc1199a327402184f319e20b5c54742b18052010430b8637022a1c6c1588c848e37196c72747199dee2bba26bc37706fa3bdc1bf83710dfe135c5e18bc7071e14546c644d786ee0df477b83170e0e1c6418684d717822e348128bb689af0e3c26b47199dee092c874469d97222f2c5da857b0d3a19c45e4469d8ade15ac76d8bc5204a2eec89b84db09a217cc705469b88020ddc1be8ef706560dfc206840b0ad60c5c34e86cd0baa1bfc37e87070c361c640eb871b0d362dbc1c38bb48d37186c38e869b009e22048e282c915191c76220838716c11c6e38384d68e331b5c26b47078af615dc5c846ff8ade141a37ec3f717951b5e1c7838916d51b568e285f305d51b368e285f305c51aa6059801e8d3b3bdc2068401081615ac1868ec9238a17cc34e82e30ba91a76481869b0d3a2e445228b8f170e160c7bc469d88822eec8128bca8d372eac1228b85204a2eba34bc0d71809112e2bf844a869b16048b4411f869a047a345c019142919ce2b68d0c843f166410f466583fe29d2331c48919e5197e0338e3c8cb704a46ac464b8b42192a137c13704dd195e12e897285fb0bf44b246558af6458a329c07519c5193e2c0892e8c9715dc46e463d84b643ea31cc4ed1409186e5958b4308822cda303c1511d1517ee17b8369062117c62b48ece8bdf056c2df8fb28bd7464c36a86d70dc21c8c88f84968bd30c7410e45d18882405a2adc5ef0c3914966e88da28a4314641ec45058b1a40247059012825b39940968d9083c307040f044fd9f3a0af227bc2590ae513c60e681988983094438a44bf8a3234e488a44b389f60afa226cca91821112e23f851d09610f7e2988ec887b7145448b8fe287b31c1c29f41c38a32070a141c3d305050f5e5b3830d1fc62e721e8c48123010f1e0f98198874b040414b436399a232940778c0686470cec1e884f6863b39ec0dc42f39d721432178c2c511590bb61d28e0085670fc407242af89760752146c61b10810a0e50483128503052c724427f80320074781831284fb1f1c13e80a501521f8a13ec8110146274213dc51513c109c60b08d7684df0234090426b97c610344134257859a26ea125c9ad23562db2122c3f717c5090e24880c8848307c410d422f871614fa114cd2f1a12076c61442278a56354a10fc48b064e133a101c55b078d080610080a5014e2142100c87d014627520fcc43b174d07ae5c484411759075e5d885c71791072e2b485710529072618d84b2838b0cec7a98428838711ec6be41bd9e1e39cc28341718bb2013a06cc1bd0ad605c406c8df3035615a40b891d115c906ae1d481aa82e316640b8817f82fe2a0a0ddc5151f7905c60b88a68830b0d5c283417182e2036416b81850e66111c16289e8830b05c406c82d70e66070c21c9063021a15a421880d902e2071416b82570aea12a46f985fb1b4e1c8438f83d90a2219cc38a866f058e0acc138818509e207ac0dd853b0b1a13ac67241c585ae095c2ba8df30bf6369c399872107b2144421c86730e2a418c08682c5056607942788d5513f1070e2cc81bf8b1a10420dec59915ad05fe16289dc82fb0cdc87641718b3628aa098c04f0bc503662c98afc81ab07c428640cd84fa)) (q (ReplayFast.packedGroup 6 0x2dce240918a9243007c77c892096e311647ef4b6986162da25b7c0a710852db61df843096d709648d448438b4e1c8435886671086099a178c2f1113d2da6240820c96cb120c8b74b619a46266a5a1c3cf0ae52cfe2b78b3e968315bc5a04b3f8ace2cfa5a0ccaf094d23866e488e0967f0a5c44681d09263377c8b744fd84b213f406d428d851a0b2416789308397072c0804b3d875e0fea59cc83f059a228259ac3b10ae52cce2b8828907f52cc62d0841894ef096453b4b2d8b42106a595c3f520d9131e2b684c707f512ce259829a965315b42684a7794ee0afa593c2591e020b846fa829a963f0b344d04b1d81ae007a50cc6571815254e1dc8f9e926710f484289528d5f023405d467b94322c72216ca49163e2a8c54a8a210afa18448908df30cf61c843628aa90ed61da454f8995059624ec59382d305b60b64357842d154d1abe1658df30e4e17dc39086e10a2a443c3578932885b07c44ff82c1066e178c086842d07fa2a7258fcaa3152a28848908b1f0cf7046c2be8df30e421bcc5548995059624ec59382d30cf60b0419b81e503e23b645534b279be61c7c6d28da7217e3cf42888aa51aa62a9a58fcdf30e422a7c54d8995074e357a075c0eb1c3d2a563088aac9527186c21e84471659050e02981428503386c6724025804a0a02547c5331ff20ddc7644a4194823b2253cc3a91d6921ce53c82c910e518462ec8610951b0ebc7cf46118c22292252cd04502e519fe09281448c23175c7d18a59224218442ed8401016e2a845558a9d0af6168c39086c50cfe014c7948145225a2a7a33fca9923aa2d4c79d8a9e8c233e8c89081270b7a07fc551876b0ed22aa455587ed132a176c55085a90e421b8433f8a9900a63f8c55382a90c2119fe2d487290db61c9c2fb87210dc22d4c11790770a8a08940af81651c22187c0d3910f0cfe4584294461183fe13b412089e103e2381c2718d371832347c632802100ce1842545ce3306212a267a58f4c950f093410b4a859bea46ea541ccab2375296654d85d714b12a0608d8f0094f7123c7844a779bea0a5252cca4914b244842d98aab209a2a7a53aceb91de929662ed8410949f173477a4a4d90b60b3c49d4a4990b62916166899494830ddc26c4a3f8abe125a51ec3371db5206624488189477014c10d4a398bee34ec2a04a1f86763f4250ccb29164d285652f82c71275174e2b782590ba61422502cbcf023a0d4415c82f293ff07c477380d48cf719ec71849f98ae238c24fbc4e9094d27c61df8d33003d27a675c857293cb04746c149e18a62354a4efd08f1e0a07b41df49dd8572048a4ebc1f106ea142a4eac053043605141cf90ed06960de41a489d5018620824eac01903da04924b0c1cd12c1274681b85a2938b022c070497192e2038248cc47f123126ee08689d68d5f1abc29f4641804e19024d8cbff182e118c60a49ad8fce04cc62d498180a6087202ec05d007125ce0a7816892cb14441ec49338afa414a497c5130a7d246e810856d1e19245e0f88f13058215bc12c865d1de9240e2b982bb1ce123e62b7856b0ae23fcc26a48dd9f3a420a462c88d03a522b60e089c2911b121c0c384a68e070d743814881911a246a3e3c9f30f8e27a243fcce918e21c4c64b487d98ca04cc6704879858a24ca428ccbb19d631cc3898c989083404c189482b807e011462742b18af60ac2413c9210c5920762b983bf877e0ef400f48158a7a0e6a256cced19ce12b466942038d62080a408c233216d06560ca89968fd7041c3f2c3d301811f8e2ed84188f9712440f78508843307c410c47c993a62f623e3c9ff088e2772398c43d08762cd238ecdfb1dc6476238dc0c31ded1c660a7815919411c1e6bc8d631a3d1bfe10087c901521f9236cd1c5140513262f984c8806f008c03780f1006d1b56021803f18bd1b360f88d5480ab01541b646c186a23b2235ec1ef0922066233bc4e91de1170e1c5854489eb17cc00f84911fc913ce3e5881510fe028c4ec44d781ba02721f2c4a50e590f866e680be87af019c7d2439198fa03b465043318ade0e92135cacb0a3a2b320cac2cd10b9064604a80e682ff102c200837706fa09ac12d825f0ade0dfc0ca850f03220e44198818b07ae2a54205840106ee0df477b826b04b6097c2b7837f032a143c0c883910662062c1eb817f148e0c5c6f9871f0d7623e41d4844707c10f5e195837706fa3bdc1b8831707ae0c3489b83e50562168c38f8da509ae291451c8a49149a28fc21e8a1889af3bdc54584d705ae2a045438a77087a286453d44d78b8a239c2e181d70a2a240a1f2c57b09ae168c125871f0e52369435d86db09e62a4c2208e4d07ca09b469444f39476293c52084098882464a1ebc37706fa3bdc18b83d70af6135c2d1871f0812287c16289808813299c6d28e6705ae39321ebc2b11cba3de44ef82c515090e46200837706fa3bdc2b7837f04d60654287825f0656064412d818b06e21034128831709e619dc1c88b551666102451e439188020ddc1b8837f06560df4135819504b6097c2b781911dee062c28784f3081a0e441eb83108813162427a43d788020ddc1b8837f06560df4135819504b6097c2b781911dee062c28784f3062e103433b835b07ae2c4c1bf837d04a20c5c20484f50b121a742ec8a5a87af0e3c197868f0d261b8436c84650876) (q (ReplayFast.packedGroup 6 0x369451987630ec225ec07a85db146e430c6f691b30446056c11e83e281eb03144bd81e101ea28b42d487290db61c8435885a1054e099451280a7079909965158a3311460c3451190772116057421c8a21074200d44d841e1818a168407a8171145903d6451897b01e711f40d38968818b03cc0628bca81e70784062857d0b461ca431985a104ca03cc2d082a71062030407a82cd13322654052803517e503d642f87c5108903ce153883105a20b344ca803507fa2eb406580f301ea2fdc0948cab17f90b4642d803507fa218406580e517ed09962be85a30e4e1a4c2d082a71062112c166886510b600d41c7833483c3078478d80c5818a0994138c7db05961f7a132c0c504ca15f42d187d10e821cfc09382710e3e36942d082a705a211842ed8801218614546f691b302b60b64119823d1c4e0ccc3f689d10fde12944c0433388ea3382168c0c50e821cfc3e88265024e15f42d187290db61c9c2fb87f705a2151411a823d05af11a46ea814f1c450b461c787ec84cb03140f087fc818b099406281e105a225fc16b8333018a0994168889105af15f4165893f0bf239545be894108a2250a168c2650bb611b435f81ff024e15f42d1871f1b4a1d74448875b1356430c6f691b305ae0b6411e805b05a11afe23681e1134d11b60f08265018a15f42d187270bee11b435f87c58afa029c86846bf8bb62a6c56985151f7a2abc23a855b80a62522236c57d159e2e345d9845114e109d611c894084cb031459641a5849a26020cec5b30bc503160f08271018a0674093857d0b461c7c6d287270bee069413282750667243c82b85db135509d63ad875d03fe176c4d590c31bda0b6416d82d7047a156a132c2710b420a9c06285db03c206742be85a30e4e17dc38f8da5034a1ca4319866f0e42199c18683fd04ca444404f8475028232ac2d7426584a615f4132827501962b8c558851513a22a720d2c74b0e9a2244165888f0bb6230a0cec5db14e20c341fe86bf01c711b484240c581c616840f08271054e15f42d187270dde1684409916d0bee1a4c062899f134612044ca9117071e19c401a85110a2a10e41998419033a26aa062c9910afa168c39386ef0b42204c8b687290db618cc38f866f0bee1a4c39086a1058a03145348b870902297c88b838f0ce200d4288851508720ccc20c897d033b0c5c1d785951f223b4a062c7c50bc60314680830b079e13a449591c5205103162f1830d04a606940ce826504ea032c0628ab115720ebc2ca8481067346c418590a6818b178c18684190b660e848b580c515422b941c48fbe818b3bac1c580c5067235aa409c57d0b461ca436d87270bee22e4448874d0e960b2c409830d1161038e0f089a714e209c40f088bf0afa168c165894d0b421ca4319871f0cde0a9c18685e301c61f160d7830b1255038e12987c501c62b7c0658ca304ca09d23e2cabd15f216cc5a983a115da45ac7df427581e6076c13a472b89d632c2062c22f071641dc28b854502ca03140ef80f28bd32ccc3e28c7a84e307842be85a30e421b842d082a704e217a421684eb006a30622f4c7f9221e1f7a138c57d0b461c843708fe3117507865e485e90bc2451c138819b03fe15f42d187210cce16841538831089644440f08679a1c24282225c177108a267c3ef899502c240320f0c53b058a0b3452487c1006a0c3460c84db03c109c62d0841b207615f42d18831226e07fc29d87290db60aac18681e1108a267c3ef899504e2265a0f0c57d0b461ca436d87270dde19641668195163e42ec52487c10382112c8c98d77006a1cac0a781650cf207825e5c7c1059a1f7a5e4c5a102e217a25e3c1c113452f167f590ec8bd317a45dcc57d0b461c843708fe310cd17a62be85a30e421b845dc85a1054e376c2f48bc5156d17a63fc88bb00a62a8c01a8c190aa217a25e2cddb0afa168c2f08af30ff222ec393869315462f0e01a91da97773f9c3904bb9a07a3dd45d7d0b92162068c487488f8a2a37b486191b3111e14fa409d08b071608bc83b814f0a8a08945d746ff955e0cec56242018dfe08044094bb787120d925dac38f125d2ece3fe8e5515d92ec6289822e975f05947084b8d971a2b3a5d6c99b174f0b344304ba59336268c48c89a69667429457949919322451a216c5a10859131e2b384c694a715ac599481580f2205234ec57b0d3912fe2bf84be92c301bc529482b891a2582345c01b0d150a1e020882a83230a1c0c840d180523832042c08501a1141626e85049233161448c498f959a1fec6c98adc81c7038c54149258596249248ac8450fbe05844cf4879927e0b3c42f436186c22242163c879122a0b1c4c74879859621e25d1d18f13452e76808815d08ce2e5621c89de972737a47988e9b142129c653889a6972329ac5c7c2c5134124760cf891c869b14541a64b8d934e17e456f4b8b842a016234dc43b0d350a6628a8298963f268c166886890cf2c7c4334b89941a44925c3c2c514d92e160618434930f15f44c341eb83d610f45c94b29911220b641682cb105d26460cf8b7c910b0edc6638884926b134c1bb84310ad22ca248ec93513220b1c48e4b7da0ea19944874a4d822e050404e84751ff5270e0cf8a4c8d7f2c4455e8b190ffa2b7c35f8aec8e571cac4e1483191220b344184889859e222249ac2c5059624d25bac4a31685) (ReplayFast.packedGroup 6 0xb5c58887850f06049c2be80c501d2168c39387290bee1b6c16c8abb204e2b3407982d7162215f42d187290db6031405b8f4d154e05741a342d9a0ee0e2c845822f029e15141128e2485af15f407985a1018a0b5c2008acd1df60f8a16bc0f315ba1784079857d018a2bdc2d182d715760b648138acc85b315f42d187290db602dc2ec8f4d162a057478e42d781e62bdc3c28783024e031407482d70bb22c5216bc57d0b461ca436d871f1b4a110472690e908ce0b6c16c838d1c4503ce07980c5080a2644079836508a2031407483fb080210fc202857d214216842d287210d6242f478d903b0982115c6f48a490b4a1ca436d87270bee0e3c763853f08d201d411281350e8e1d1416b44c1876e178c2ca8459000a46c489a90a2887f03140798405018a15f4079836508a210fc2d287290db61c8435886331e9a057432684c1139a4134234838f153d13068268aec887f169439486db0e4e17dc093840101d21dcc3b88999159e2b1c1628a6308da2b1454d88b3071e19c488b854508d210fc28b823d1c4511b61db8e31238636b2228c5e107f60314079857d080216840b890bd2142168c390871f1b4a40ec22885d92236115c86f83a71ea2353c27784c088af43f44ce4451876e176488d845119ee10e431c843088a3144428e8b1f0b3244dc24084db09a236e40e743fb818a03cc1b2857d080219347bc8ae7209a2b221b2c365018a10140794365932215f42d187290db61c8435886a107f607fc07980c501d2065452490bd08a242841b283cc88a310040624365a3260e1c6bb8365026a19021fdc57d0b461ca436d87210d621a8422b80f3018a1684236863308a20fec73185b28d7f265c337c2c514c116ce441899c87f710041db81710bc6165422c800506ee0fec07f8f37028d11462d080f308ae16cc2be85a3018a1c8435087290db611b435889cd0afa168c39086a10e521b6c23686b108a2398c55944518afa168c39486db0e4e17dc39086b10d42049c0ff80e90b4205c42288b530cdd19060a786408c671c843588f328b6716cc098446d88022b1c4cc8401058a298c5578a9b23260e1c187843906be0ee478286fe88af2644079857d018a11b422b88671df6428222bc0e90afa168c39486db0e4e17dc0938ddb15e61dfc3be8ac9156e2e4422b8b03045e41dc1c586331d8d115e2be85a30e521b6c39086b108ae027c5ce8ae7142e176458344579bd2115c573466f9aee464c1b2814f0c820f32236c0c5080203ca225c9e71b9e2762221c4e919650cce2d081708533079438e40f3866603cc35f412d87522a7a079c0f308160312079c3330afa031407485a30e421ca435886db025a03cc14c8443108a267c4cd89951332269c7a3838f026a11a214cc57d0b461c9c2fb86ef0886267c4cd8995134e2e941c78671090214fc79d8299087214444ce89ab1dee0ec42c983771f221752221c57d0b461c7c33782531bb2168c39486db0e4e17dc52482cd217621843a3844b10d903ce199812d085a03cc2be846c81e715f42d1871f0cde094c6ec85a30e521b6c3939147059a42ec165886710c21d1c43680f314720e3c33885171d8e11a42218e1c825b04b435fc57d0b461c8435886bf1336373c4cc46bf8afa168c39082cd21423cb4430412d977215f42d186bf133e266c4ca88450e521b6c39086c5059204b44c6899d0e3610e48c9830d132d1afe2be85a30e521b6c52482cd2176216443086bf061a217235fc38723263cec21c871b10c511b67bc89a086670ccc062857d0b4a1c8423686bf0e7e05b40a385a102e21ac43a08b7d2022256c1e24741808e1a847a68f2d153a2b7c5db8ab08e7f15f404f90d08d7f102c2d08ac302e22b3c4cc911d058a298c2ed8ad3218e10e422389df158911b62be85a50e420ccc062840b0d623f9c23646338a2e01d416b4333866617e62d0841088db2b246e78ad888130ec44b79062866703142be85a106662b5c5508409061a05c455a846d15f2274428a8afc88db2a842d187270dde176457c891915ea036418587210d8a2ad41d0838913a214442368ae506b20ea419d8dab137635aa236c48106160ec43458b3502fe007c701886a8813376c5794333818a16841998131018a0ccc2be85a30e521b6c05b84091bb62b6448e8b0708822a22204c57d0b461ca436d846d1bb62b645838409156d11b6551913d15590cce19985d9061a15f42d187290db61c9c2fb87210d42049c074845108da1dbc558876d157a112e1c786710a7e15142348443089511b605b8d7716a605740a3804706c911463b4876b15522a645a99077045e422c2a2814f0897145c71243338afa168c39486db016e18446ed8ad90bb22c0c1c7867108d23cec21c815d15ce051c2fd8ef685bf266c0cec2cb128103160628a31018a1fec0ce80c52205067622580c506662c044d2857d0b461c842d08e5f058a0b7c566898f1caa2bac228819c85bf22f42be85a30e521b6c38f86bb0cde1c9c2fb830d15760b7c2ed83fd01c62c5456e864f15d50b7e58887850f06168457b85e320ee0e2c11785bd02be05942a282350c3a19f438082df115a14a2225c0c50b420ccc1f1c17116010cce062857d0b46269445e872101eb069c47940c5818a03d43f442d1924a25ea07ac0f5018a099686c897a83c32eec2d440f5818a228c0f085a90e3e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1f8e2219137049a110c1e3821d1e6e1c762998f0e8b9b10e42888cf712f90f8e1708a76878f0f1c01284430b9a1684154859b09022da412d83e28c970ec448643c78b9a0f1c2058990878f1734012844309022da412d81cd078e2df231cc5db1321173622180250b521c84358895307463bf412c8b7c8abb3fac5b64443888622a401285a10c72192c47a83a10e3a157418585f30b2e25bc274894d094e3be42e689490fc517362cb840114fe173c2e6889e8abb23d42ae496f861617cc3458ef9166923d62ec86388e3b192c22189908c9725bc31cc5a1088604c445444438bb6168445489bb0bc227644e7844307fa27dc4be8a710c96169438f8da50e4e17dc72991b31bda1454119821703ca1c7431c8fbd11e927de2d085e111521a2c77c89f688870c2c2218272939f273c5be49d98bc215762d0855c93a3096475b49cf804a09644dd8de50b521c7c6d287210de6260c8d48ba29377176c77888a90b42013c2744953878a44722facfbd0bea237e2888d50915340ec45489531376009488188df163d273614c8e50937722a44b7c5a112de3bc24a9c5d91151252606e82a9066123762cb82e111ba394248cc7332235237e72881e50e3a3c6a454c02512a616a4390871f0de63694881911b20762dac58f48a788b23f82451c50706f21752198c56d06610d1e1858346913f330c8b583829133203c05f46d99bce0c3c17c912b03f913c612d84f08abb13a452542f1907e228405488de804b0314012898d0b4205c44e74025804a16842f089cd1145009601280c484e747146ce801f07a62932012c98d04e63dbc01289bb0afa16842d281710db20bc4162855c8db3227c4498949113115764548949114d09ce4dd8360804b15744c685db1376049c0628f6f1122094c17284610b420a844618c8b19f630441398475004a33622aec0c50bb626342ae8b7d0616315424189188abb1b642be85a30e421ac44e882cb0aba45324e8c99d1cc6447236cc98d16fa046c1fb85db0db1273e77886330bc6221427449bb818a26ec2d089cd85423bc4319824d046d26ee2d081711319252639385f70e421a844a44857859a215a4d8c2cd107926b61c08f0e931f093410e498d818a451c4bbc4831eaa40ea4b7c5d909d1058e1a89021019207bc00f83bf086e3c3404c816292d334441eb495b8a661f2a4a9d1471cd640ea4a7c599214d246612f891892931bec1178337129125367ce8a86929314447874925a33a051a48ccef10c660f1a47ccf9d141d23d6559919b156123c60fa8d5491c304948dd48d983de3d12468cef9103922c61bb837f0a1522b62448a40910b120c2c985311481211655f8b1306762bba002c595000a1164422486f8a260cec6b7486b8a260cec1c58d6e90cb386c7e548639912338242ec86f059229ca42ac48f062121161bb88848e373a1439284928b93159c2e485068c83190438d43578e4a4122179c01f06ae0bca0c2ceb9030a007a412cc9517e920661bb837d1ded204e75c8b3490031ffc400886e8a2f0f4c28b439186ee0dfc28340ed872203b45fa480d92ee253a28bc51706250ace65582b320c5202e2448f810a190fde08d83bd06ae10da1dcc3b922e107ae0f583f6900f30746bf832d1af5200e71b8ad28e7f365439f480182c22bea3fdcbe917aa11045cf450989761422290c57f0a410d3e1a7850c8fdf0de428547e986a63b0a37ecc1919c203bc65841eb83d62efc21d8ba087ef07ac5eb424587ee091437e843b175111b66c2846d18511f1629c838d1af11e0e19388f8856f0adc00d83588edb0f4c4e7445188a22412389cce9065a339a1c8cc77072109b660e8bfb17ea2fc4600826d0e251dae4d68c8289ab436c26a476983ce254c00f4761891241e2194c32907051d1600d83128e831d041c3838f11a11d0647a838911991cfe5ac8b2307162d1a076c0ed17f50a062958edb050223a2398c52b10311c6e403880307162012136cbfb04da3022320c641104a0e2440546ef86ee0dfc78746339c360abc6aa443f8c66301a1c6c43f071919061c3838f1019143e1bb837f0a1d18e65a88b2f088e2cea319cd17065a346a007c00f0a1112e61bb84b91e1d186e2e38e99001d171e75c85088af723c446c88e11201145e00d80ba89df0dd426944c19526186c3988b488007008c0108002887f41bc21f446d865a363a1ecc51507b1119e18683a083f330646b8832d1acd075e0fc81d688a3234c19d88ea887f2d345ad43fb870e2dda0ebcb9717c2111c0eb41f98b8e07e40eb43e3839a3eba1c6cb4b16ad0d1e77c85f31fc90b5e8b285a4823f096408f85f284cb15ec8c140f393023f24876818905ee3fac4bc8f3e818b03cc51880c5071a0992062c0c504ca03cc2ed82b10b4a1c843588a251b9e289a062c0c50816099616b826501e617e44bd8a25058a0b3450e885508da413451442d784ca0c3416b426585ae03cc13280f3018a03a42d0812702e216a439387290ec21d8c5158a23146617dc36d82d885af03cc0628a2d2166289420091bf1ef103ce16b80f313050b5e16b80f322050b5e16b8347071b10140624365947e357a16bc0f305ae2c44062834708022b3457b857d0b461c9c2fb80e9024e1e0c3c287290db60b6455d902d074e1934575434781e62b741a38af7018a102c2ed8acd162a409c6f9434781e6) (ReplayFast.packedGroup 6 0x17740b847ef87021fba59ad07b0a9a29d2597c583087a1982179c11d05e529762c0851521f129660378e269457161c2bf8a5c939b110480a49c780863a9a4dccd7318360cb46b44935883a117a43fca2b0861214618480248f071e0c3b447fb866e144478789a48fcf176c1708e510fce07cc0f6819e8fcf0c244bc47199c363552389c17718f51b5624084dd0b1a382c8c546b9939a03122b0c59b16d22742243c59b09020c24186918b1b162102217c561210110261968002819f0dbc17b80cf06b23bc41bd8c1f201e155a067c36f22fa0bdc2048379085e121c0678481121a382c1bd8934895b06bc00f40cf819e3cd2136c07d207d000e0018038819f1024217837905ee033c782901f228d03b63898c00819f121c06781af048d033e17b84871f0610242a68d5506ee17747038b8b085e17842ec837906de14ec00f89c714b201ec78c8093094612b406280ed04d2091c0ff826d10fe214400180730e321ae401c85ff0c12189c35680cf1c42328235cc07308da201c19682310daa33c465b44ad9c0e091c0ff87e7054209a435c89b912721fec256846d10fe201c2df846317c51f9e0fc8aaa890f0bdc25380251de2121c2ee8171203a015c410880c8813102479a476b8fce1dac6418c5b004e3a74696459f8bba167a596c5731b7202647f5403d80de00f2519cb4f16ba14745aa4947805e011472241d984420764818486d946642c44d081a1128d0586436816115f12c9e26c8551213a4492398c7310f9716a439086e1093a3f8c4d281a711791cc63988489164e166c12c8b428e632c9c76d82f70b3614ac39884890f960832593c49500a227ec76d4b239e2615bc06a4b1d88fa36ac36386e3092d0ce61d7833891bf1c8438f86c51b4a237a588cf9d001d2bde0608c7a9433203c05e487b8c4e1a0c1ee887b20811f6e3ed82390ff9242e1f388c284eb22d413a8ade88870c3422144f38ad2286213ec20109e6146413e48ff91fe241423f890a956f07b48e043318ace0cc2549c1ed091918b6184849f0c59254e659801e90ff21fc65c418f835e063a382c59d0e091f662cb849f0fb1207e1a8881e9217239448588d311d6254c48244d784ba135a544ce071de11a46348870a950b120c0074a7f8b36136c89b8d8b16e529de186802494e717cc5ba4a6989064082484c44108ca3d0c88a48878a32375a284c4891b661422125c43d04951f661e787cd86162422054c88701522dfa0e5c59103960a420d4c1a90f9a069c3ec470d8e1a3e124e2c9c515091c1612e8704943315b42b88a188ba30e3c2e8473f871e36021fdc73f17be0fec5ac4a4d84b20b8477747cf9e1a0d4451541a983521f3a520c869033d0f8e2cb83e2947315dc89d47319db60ddc3984a33892a2eba26bc3bb09ad288e2cd85f314fe0a540e68b1c8d7b07b4506418f891a096c0c786bc863b14cc7e542a3a0be007a028c32f0546014424a8a230aaa0c72511c32f018a0a8c1a590ec863b014c18e898090d30c1c43442a3892a1684150832f018a01442ec8b7d0546139c17488690372340400e905f03a6153476890b085470d2c76d4051865e288c151849500a211d40298283028d28c608b82c294570e0428342a3865e168424a80510546069483d8e93083610641d785e30b2a37c2507cb8713450a8e2d0849500a20a8c27584950372093c5074a279086029c3ed4051865e0d6c09385a1092a03a41508a2303fe014c51383c3016e10040a28f5d09d632c46328c911efe01f474e8050944f16a4390832f1446014c06284951e5e433c4778240944712540dc824f0b420a842758a0f9a9634041b08209034e243a502ca0f0ada28124b4cc1912d2319250bccc713e1283e1a88e30940b40841c08f8a93f73a1471c8fea939f1ca436d87270bee1c843508eeb05b121a64e789788cc73ee470d8662865f0314434832f228e40ec4c5c1f10a6a0d2c285432f90d20314197903b2236451c78d81f1069e27646d382d3131527668a385110a32354c58f432f8bb2451c2f089d910d20cbc81d90bb018a27dc169911b0e6610f487e49f783e20d3c4c5d1c51ddd0cbe4c585a50e3e369481d911b133e03144ce832f12f527660628869228e25bc81d465588f619524e7c1f313f5246e21c891a937714446a948df9ea2237c7e7496f86a203544ff856d1409256e6f48a1102523cc2438c7010a5121a643482cd018a256c4348195033626ac8b09149207627844d1486992b606540cd80c510e24584434914713c240ea4adc195033637cc473c8f30e410656012886711ce06524a4c1e12205239e47389491759254e2239072929340ec8a390251cd6440a473d03b228e239c4a490bd1cd6440c4ad911b05c239440f289531491256e89e910292a717ac8178f96929340ec8a38e6b0bb6440c89e911a91eb122448648e7818a451c81d905d03e208cc7f48b1f1f723f2c113911b0a223dcc78d44f188f62f92246c48d09e11a761ea869c869f123c1a748a989022cfa2f7c2310bdd227e2ca8b709117165c59345d3856a174a2e8c5810ba120fe166883e86cb1b841b2432f91ce3d4416985111a69031e063832e8d3314647de432fa3260e1c7f1843d08820d7c34c832e8fc70b2c44543c786aa030a012c443090200941e3830b079e243236cc95b16d10f1e22183c7226e00943f186d9150d)) (q (ReplayFast.packedGroup 6 0xf2055cd1b180e14ec036843f06ee0df468f8d191a3a3dac1ae860f0c2618ac356839908c2022c66184bd096a137c048c2f5082210641e7817f0ae5022e0048c8106c60f541fa89f5194902266038cef06c6343c11b8dea80b70da402b82f706c63d3c79b89fb08020ffc0b8836f0111004e1bb801300970dbc68d4013980e01b40488d170012320401383d506c6179c01c86250c7617fc30086830c1a0c7c00980ab194a0fc468e808b19a2016c65f8155025e3fc47fb804b0e2e04441e1841d06b607fc155916b1bce0c541bd88f081170024640813308c6022a02dc3d51a2e024403683630012320401380390bfe1a0c18f8013015632941f88d1d07d603fc655837b1a2e0d8c0048c81004e01b401c85ff005e00fc6908d1f01763454118805a81770d8c0048c81004e01b401c86090d5a180c7548ea11a1e127c40a8ff50c22111440440ab86c6179c6de9041010d02461c2843e810f0de468e403d80da00246408cbf025e01fc0138363070e301c38b80390043180431080aa801300840048d1f07a602fc048872c80130024603846106c6345c01e8d1b087e01cc1e9808706b62cfc1ca84a90d56180c68f8ec519de12942ef84e6810f01cc010800908c20d8c02b830f18ae0bdc32f8d190c120d748bf403d9a2e0024010847308d6334468e83d3007a03ec2078ca507ba021c1f0403d8042401462b83d3001211ac68e847319a20d8c3b686af01760d9c65f8f191a3204ac21187c280430024238802118ae04f4668813b197e05240208127001211841b18d1b00ee05a432186470c061ab407b8d17005e389c603843f007a3b1408a839b046a33bc5c58d0e81ef03dc603411586b60e5207bc2f50042315c09e8cd1027632fc0a4800908c20d8c0938d1b00ee05a43228d1f07a60c3c1f2814317190086004812708c2011c603802119a203dc68d808b087e0bd41e99051061d022e03383630cbe022c3028d1d0c8a25ca07bc471001100866038021024e00241b18137197e045465280f708e6346c4b5815101a60d6c7a7415187ea10fa08ac473180e019c014803f020a346c603806706c6182c2ff8f6b0cbe34641bb843e820b05441b186270c6a1b747178f6705aa09a415582e31a29034e32f80671d55022e03b83630cbe18043068f6b16ad00ae015808587023482004c3d3001210442da8d1e8013022c0428d1707a60f546038009062a034c082840701f6334465289611a360e842ec804f017d034e1e9808b017902263208d1a80130f5404580851a2e0f4c60380091a36472c7448ca5010e36dc6684087980e0d8c1b58c5706ce346468f82ef00ce413c1ad8115064a12a40df83d7029617fc75e86270d021c3c0698341010e02242c3847f0a3e1baa0dfc4e909ce154c5a94115980e019c010835b0d0a183402581270256426c65f400987aa021468b8363065a00246688b5512c23474652846301f62012004c363010a345c1ea85e71b7a01cc196808b07a6041400480bb0d1a04f4304865f18ad00261ad80851a2e0f4c1b18d5b063e34640048f370072315c3008b7f0c1a32fc0258607024e36d4652408b811632940468cbf06c606fc1ea86070c5218341e98dcd06b61d140428d17022a36dc6688c0700de258468d836b1d76315a08ac58f022906fe1e98745082216b408ac80f093e347a042c3d30e5a0bd4187835b170e32fc04280bf003201ec047808b194a045424081e7037e203a08ac15105ea0d8c1bb832b06fa0dfc3778d1907aa347430384230c5218dc343811506860aac0fe8fc68123024404782f5093e36ec1f9880e810b0f4c39682f5061e058c0428c9f016200641e9872d05ea0c3c0b18363172e127c241884f033e07ec1bb837f1f8e1f5a5cbc72d05ea203c25384bd07e70fcc195408587a61cb417a801f1df202f41e9872d05ea0c3c0b18127170e32fc1b1837d01f6041468e8c07194a33440378085171a0f940c590db198610442c68b72971b18141b18cef22ba091c6874b8787a60bd4187808d017e04ec8284b7f811a04dc05f4b7186c6117c40b8d1c8a9f153c68f4b6d8bba106a5aec47519a12d1e6dd8d1e86c70d8c66880e9168d25ae603802107aa0e1417b82f51a32345c21f896b1b892d6e00a8ca486c7301c0ae836296b302541fa8014832305340a58d15032232925aac3ed16aa345a5abc3791a312d561ea83f112c232925a9c4a5046d2d468328d0a86c70d8c07480f119022d3e0458e08969b0ae46854b43911a073a59fc073072a1aac721860322e9254e0298fd3070a0f6a339c4dd0ce522561bc837321d9208608d89168fa728140cf467f835e2342339c591090225742b9881d111a19ca2e4c835112a028c3e9416182c21ff22d5c34b1d2a3c3a0b1c1631e9a050c04685ab168626022d5c3090959058e4a9830900a605144108b3f1676120c7b785ab0bc6058c33f8f63013615cc1a585c8967f208402984771fa916ae029814510422cec2418b3f013616aa5a1cb3b0499254e5a383090162254c5a18b4b89c205c25a1cb47061202c459f48219686208425284e1034920861848cb312a62d1c5a180530162051408b809b0132208425190ac96870c245a18b4702da05c40298cb312a60c340588145022e026404d88210946104484c8924968705c45a14b4788ea05d25a1c4a503492cfe25681a49677) (ReplayFast.packedGroup 6 0x32940ac80390056343c29e82250bde34940688cf11a2a16f48e3823704d20bac76a84a51d6100e60ac8c0700e6348401480031a3201140048c8106c6342c7e389c70456180c7f786170e5e1c0434385290a46111c1c48342805700541be8d1d194a056460380731a4200a40018d19008a00246408363005617fc30186270c6a46dc1368d1504d23d6c1718113197d00ae00a837d1a3a32940ac8c0700e612a40048c81004600a40018d19008a0d8c397802b1a2a08c42f7853b0712092482381ff009a315a015c24d0bb20b9c8ad82e8804300246408c07005200540018d1906c60dfc69080211a3601cc015837d07ea3474652808b00fa0564314862b1eca271c30682251a16343c12381ff04221c0c62b402b8056005468f8cc3097a12d41be80910bae13743968003081a3bdc5b8402b801a2d72010c371002b00540068cd12332008200ac43f1a3600ac0018d19002a345c6ad868d0c12016a00ac015001a334401080ff02dd00561ea800d19a200840018d19001232041b18127180e008c07f8013002a32fc01c846f08e6347468d843f02aa108c03981ac807300340ba8cd0805f0ae40fe4021994a345c0018d19001232041b18c07004600e4010803d1ab5008601c80091902301c0118021194a01f40018d191a2e0bbc017804506c610fc1ba8d2106e634740ac90410bda18a431881790d0e1a341a0832509da3f1c28f861900e2019c6878c57042207da01ccc070042329468b83dd1a3a00e41b9843e8073002464080230006346468b82ef06c60dcc68d8073007217fc30486830d021ab47208341072e144c042403d8d121a346de860900ba309a010cca50042346c1ad800d19a211cc2a783a080430d6c0018d19001a33441ae8c5700ae41640938cbf004200ae0398c0680430e140048c810006346468b802f008a0d8c603843f004600e408285fe801b0d8c015814f001a346c010807708c6315c01e835b00ae049c0b4864300be00ac0068d1b08c601dc0108c57007a0d6c02b812700b210e40ae80030012320417a904306220f0c77b8141009632940758023180d012e7098093238a09cc2568ab6807b00f40148c06807b00ac0068d1b08c601dc0018d19029e01140048c8106c600f409a8e26807b00340108c570056346c2318077029e0d8c025805f06fe3484112822b1a1e342c01e905b0a76049c1cc85fd02d1017e006843f0c06003468d807700b7002464083630e5e301a025c00d0056346c2318077029e0d8c0b5403d801a008462b822b208e342a006c02b029e0024640836300960034652803d198a18ac321805b00be059a02dc02b001a329401e8009190201f40018d19029e01141b1861900de301a01ec3dd00b5003602580031a3200ac0a78045001232041b18c070052008c037807f197e347c1b8800d1a2e10741778e13007a034452c89470876390c19284a90b6a06fa01ec3751a4208c41158b4d1a2900360068c071a3e01fc65f806f0052012c0018d190056053c0ae804506c60dc468b803d0636020452c86170c3a118422086870e020cfc1ad83a10a7615242938d20807b347c03f8cbf02ba02040018d1905de301c68f806f0052012c015814f008a0d8c52c89470c2e187c2308e430d0e1b3c192833f068a113c1ad851d007a0e82040c09300120dd46908225046208ac6878d151a16154c7c39047028d01fe603806f0012320402580031a3200ac0a78363084618fc32d400d8096301c0018d190056053c0048c8106c600a4011806f007217fc30286830d020034322816906ea0dc46908d1705de356c720843b0a3e0d1202dc3711a2d012e0048c81024e04cc8028c56805734741be802b087e0dcc68e402b9a3a0dcc1b1800919023474603802300de00e430486ad0bfe180c1be8d171a36008462b804b194a052c015404b9a3a008462b8d1b00b62a741be8d1700063464177836300123204603802300de00e42ff86830642161430486ad0c0600bc022802b029206440a68cbf1a2a024c7ae8381051e348439284ab003e05e42f2808101061cd41d5402b800634641778683064200bc02286dd0056343c1c08d21138e146c685804b072d00860048c810266008202dc37d1a2e000c68c800919020f541f88d5b00b63292036c5dd0821016e6df8cc480970d6c7c440138012320403d807d16b5000e0048c8106c6012c62b801306ee345c1b78d1b004201b4099812f19a232fc603843f000617fc00a8ca510f6021a00ac0930029012e025836900b2015c17b830f0bf60f0c0048c81180e008c093805b06ee345c1b1832d00e600e43008621015a01ec03e807f003e329465f8cb301ce37d42da87d9081604c2024c07f025240e474d403d8a923482013cfeb0a0d00861b18089180e00f46878021238e01240ff8026804300f46878c0701120024640802100fe32fc03e8ca506c61294055871703fe08145a840ab887e054417a83e5065637d47ae83cf0d2d0226044803d807a0932013c2051cea342a010c03d1a3601b40048c81004e0d8c60380211a320d747b580d30c1e10fc3118d1f015a0f0c1f2824d011100866038d1b00da00246408027008e0d8c1bb8d17087e10240108716807b14ec68d80091902009c1b18c070156197c06985ff0c120d743568d1900260ddc68b808700da0e6c1b18e2110f6334465280150126))) (q (q (ReplayFast.packedGroup 6 0x48212dc013000a1004102825b03e216547898b2305820ddc2e98b3c84b713ec789826101bd081620082b3113d00162eb8013018a004c4258401000a10042ed8175109617642ed820522260e82102c84b0bb210042ed8013075e444c1fd8595056e0a9c4228d6a832739e410e418d9096060e19788668123124446c4075836a063446c406f803e47147ca406380de01d460740138b3a004c1d78db9024606d2009c4010326060c091859d075e018c7b0906106222604009406384b6064c09185fb00c6060c1fe83ff0b3a0ebc7f28f6120c20c441b58053040a0244194420589861314102425b875e096c031819303060ff41ff80bb0b3a086c7f29173055e24dc2f1837906f6378a157c2af05aa1334154824d0aaa07e43f682e31e3e0fc41c142e385163aa42d742d589a60fd417142af9a6214dc2f14063855e085c09183ff00c50abe0c981831fca12dc1d7863d04b602ec546859d01ba135c017829a8327048c1ff84e707fa048c1ff8183017616741d782af060e3f9449884931f32064c10d8a3b06d60b5430882eb040b0aa4427820485d7167440c83f50536192417342d5855e0c1c05d812303063f94249819307fe0b541fa82ea85ab0abc18383af0306048c1ff80bb0b3a3f942498f9904360dac15481f8855f048c0c180bb0b3a1c6c7f2425b84b6048c1ff8183017616741d783fd1fca0b541778e03003e124c05a84c7055e3ff42e785e2855f16741d781831fca02ec0918e030926133425b801f07fa0ffc1ea82a902ee004c2aa82ae85df060c7f2825b07fe0bae1548d4885ab060c7f2825b05aa0b8e82a8d4885ab060c7f2848b12e9096e09181830b3a0ebc06e87250622007c7cc8a3b04b5048e20081230b3a060c1d783d1074a03741a340b982e202e212dc27f0171060e1ff82d504b6097400f83471d260ff417a8401060e3fac12c856f01761674154818305c60bac0e88d6d109e3b0c22842eb91da477426742d584b6097400f83471d260ff4200830704b20b540ca42e389ce151c59342d587a61fa44704183874213ac0fc861105aa060a16bc37503f10b568369071051f0e04529418389c61f12091c3ff055102ee1e980ba81b7152c1d040bb87fa02ec12e825b1fd6100406d8ec32376097412c812481b702ec12d825d01b6007c17a83ff080215bc7f58507060e0ff412c819502ee21cc4008375032a060c07685bb10b9036e05d825b04ba0d1c0da40bb9fca124424780db149a07c46a188b1003e02ec79040db8802036c7f2848f092205ac326828f0246135c00f428f87fa08a60ba8f4c81b73f9475c80b30ec20ffc08a40bb85ce02a60f887ee80c71544275401387fe006c20083fd02ee41ec12e83af0b3a0454154828f0e0a3c840318013096e02a40ca880119c102a6517845d0bc5024613f845508ba0dcc1be838108720eec12e801902e60b5420084071b9a1d145b2827b07a2100412e801903a2036c16980910152230439982f1104902a61148919161a2c6c05d851d01522092048c8af045228cc399809085ab09fc06e82d50b7216bc0fc87ec85ab03741ea82a9055d045606e825d0032167408a42af9ae230646588ce112c2359a13fc27f0fc90a3e1dd825d099a1c1213fc01b00321aa43a287eb0776097400c83d114f909ee4ae84a3104d09b64af8f1e84af058c81d42498d7a067a09fc13f0d3a2ea2123c1a70cd908e62cd88ac8457077c67e420582ee22bc64480ec83f720cc1c3883883ef0b2c4cf4081823602020f3c9d317a107761848e92837f0b343e041ad8fbe069c3e840a58b920294053882e8353127c4074191871e242203eca0500f905fe1578b4282f30de41e3408f811e02fa005c533001505be2b488a282d7120c42a416984ee23e20b3c4811966253c3b482590f050566500899e82ab4304528415188fe3eb20a5c5f70d4a1b9424b84790be9052626d8280827b00d4604413783ba000a09ad03514f504ce11c88c2825f1f6c3e8412b83e61232094c5191ee504561548502822714544e641058a6a29d207fcf07141503ee28c84f10da214fa07bc5bb19b503ae368916c81a70ec478b40d184b212ca05dc9a50a3a286a056c8a519fd02ae6a68d0303be306a048c25710e9021e2ce808681172c34472831b118d02162f080850fa6451a044c0fb169d00860d48020810f0a4c06d82a8810b17642f08349136e0214761808700a61774044811f057a0b4c21c8919109502261748089203d021e1a485e1010e04742ee81ed003e3b0c044c3070821021e21b85711f2a0efa042c96f018644d42188ef7077a26dc00f80850aa2085413f4085a12210d421883bd203e3a0c89a801f1dee15c42b48217035e3a8a041c11b0a2a09ec5e981e5066e02064fc82c280d714cc6a9406980d201ac66b407f8b4219da03ec1630ac901ce2d487210dc23f8c4d24067874e237a02fc16312fd017673a8d5480b7023409d80b880b30704001404d8af20b5c2584009801223f2025ce870a0900f611c8890807321b481e91570057239c2d440298b521c84797911c80431f743f081a10fa9005663f8c8703be2fca009c90d1fe500362bc8a2a8013146428a88fa8007005401083d506fe330c0068cd10026000c5ac80ff01ca13cc5a34003802a0df468e8c0706e2346c0398d210952002464080230052000c68c804506c6) (ReplayFast.packedGroup 6 0x10401f8c4d020605d2070c0d9007e010c07082b90b723172070c6bd022e036403a8bc50bae0d9c0b18045007e010c1b68c61050e275c0f6802f06ea319c637837318da16fc3de87b922463ba203ac0d9007e011403a804318c207c40af80e1087217742eb81b306e61dbc635838b0f0d038603a8045007e0364636804318c207c42eb80e10bba101c0af81d7027604e43bd40e181b206dc03a80d9050e1774022803f02be010c63082b9022e07b40f882bb0bae25e401f804501c213fc18087810a7231a40e88c5881c3011401f828704de31441dc80e108be3124636881701de2fba03ac15f01b2175c1bc807506b20bf40af85dd0ef6062c3b7407584823dbc03a415f81b2049408d82870082010c01f8c4b03da1a2c1a9801e81b3175c06c41199e26098408240d98bba014c06c8787027604643bd8045007e05ac34f81bc8277010402287b70f621e7c09d8eeb07fe1a7c86987a28233046406c878700a61dec48b8139808a07143cc866b0f3903663bd878700a60364092c767058a1d7206cc8210ede1e1406c878a8233175c2ee812502721dec08c81f30236014c0af41f39d72141c28681ef0702285a09cc5dd0bae014c022803f02721dec0b5869f0f0e06f6770876e82d71de43618041008a3bfc3af4139824a17742eb8053022e068c0b5843908be0ffc0d9876f037a07143dd87af0f42256409c41c58082011401f8ee101b21a7c54887ac837b0104022803f0f7e1ec43d18ee11dda3dea0d9c0410f361ecc3da87b7038a1eaa0d1ceb901a905ae09285dd0bae0104022804302d61ecc3da87b70f563c4428a86f90b821b2c3d28ed707fe2b1a0b5c0530082011401f876f0316163c1ff816b0f7e1ec43d18ee11dda3b5a0b5c16b0f5a03643d7416b808a010c21e8d3d05760ae40f6872512f104ee0208045007e1efc3d887a91dc23bb473241258bba175c029837902d61dec3b7813b06b2006c09282fd03171e2c3c38045007e3b8406c869f0d861e9a09dc76f023604ea0b5c16b04261854029877f0426062c18e87808317066c3b78045007e11ec7eb406b822e07c403580910c3505ae0b585fb0b6a3bc20b5c5d70bba014c3bd876f0276046c8b5415f8ede04ee3c3878501b21d7a09cc7910f2e1e343c980d91551029605287d081b3011401f80431e163b82056c495018a0144056813b1c723a147f48135224203641c385a90e421a841af83370272283a06ccfe915ea12542d080c5027601241978051017202bc7428e39026a291c2d287210dc2125c23c80d91f7504ee0008945015a000402482d10afa04ec2f5893a827710e419780c50276057c890893312ad057e2d287210e4e1ca437086a10d261b6c0638de48277125430885d90b521c9c0a5897e815b0004028893d00a2031424a8e391d0a04d40569120826b3fac0f889ff0cba142a056c5a10092014424a80b9018a02b47428e391fd63ae42838511156245ec32a81348273012406285a10e620f7c2f14135958214c455c40af876a0ecc15740ad80a22ad2024c051018a01248598aaf144a2a6c2be83871fd2169c56587210e4e1a840a5835f147a2b3a024d0b3158d00de162899880472ef40118d9880670b144cd4023821a0cdc5914001800204d412a40018cca00cc09c81ff0b42067c00084010046123c1fb918d054e0f4c16580371506383c3ef4023827207fc0cf80010046125418840379be61ca436d82cb133e3cc44ce402380a224ac00c84f4800304d409c81ff236a168416587c70e660b4c0008023057e096402889e3054d008e09c82cb133e46d419e400183fe04e4165899f026a067c8da87c70e660b4c22f83c3059e000412c82bd166207cc05b80e9182e323c39982d319ee0b2c2bb81ff092a008c05786250c0a012466f81b3006e068c056404982ba393a000c135059604e40ff82cf0b42106415583c301d202dc8da899f0f8e117c3998cf7191e08c44cd82d1133a149416d91a1177a01dc0008048827304d40ff8de52272447209ac2cb006607dc2d487290db61c9c2fb85bd059e07fc4c8875d0eb613b409a89970bb2269c11782d90b8641dc112815f02ca082430e916110e104d60ff8b7d00a20b84434802881b714fc7a08464806707fc8a34031806600c445740b98026063402dc05b07a610041fe91ba80b70ffc02d4099818a26d202dc3fd00b600142f1405b80b604ec05a8401000a004c04c81810bba05c42a685510172031475c85c703de009a05cc29f1182213c10781b503163c9417290cb1ac1026602d813b043a02d40c9801f0bba100405c8e9280b7004c02d83ff018a100415383fd195606dc09c85af0ffd016e1ff840100260a9c1fe80050bc6013c02d831105ee0bd417d81bd01aa036c2a381f92241016e1fe8401045100162ed800504b6100404c805b036e014c108816b1e89016e131825b080200140098205026a16541d780b500b6007c6f8906884c7096c0028013040a04d413180b5055f024400f42638802176c8dd409984b610042ed80050026081409a80990122007c05a91ba81330abc0028013040a04d42ca816b1516473404c8263095a07bc10b42af84b616541d7898102c63a3212dd03b040b00144c5800503e2081478982c10ade293a102c005040a15bc7aa4205840a045c0028595075e27a2102c0050026081412d8f6f1c72)) (q (ReplayFast.packedGroup 6 0x1694393814b018909e6137826b15a109be88e826f1592177c56385d715a609e45668a250b062a6c11c8acf071e0a1c1428314850f09bc56485df158e175c5698279159a28942c18a9b04722b3c1c78ac5087a375c2888d53219d0a164b786c11006259213cca250b062a6c11c8acf071e11f43738515165e35bc21c8441158a0cdc7608ac284df175c54d8239159e177c563838f09ba2894569858304de2b3433083d9165e10e42208803158a2b0c0b38f7710f109be26e858d04de05fc8048e8713320b2c49f81631ede217c1648a6284df120438c84d084d703144cc82c514c63dbc88e42639aa62b3211cc5d9223a17845698ac7047210e421e8ac513320b1453189df213d08e62ee8ad115a608e467b87330a2209ac1698d35219d09767b790ce847317644cc8239159a433c113914c8473433c88e8ad313320974564847d0bba08e48578ad084bb13b426d81670bba2b4400e80c48473069c459408b978e25ea02ac8eb120a2394469808b0d3623da00ec01d059601520dbce05193e0f0202ac1b70902166c12c85730472015412dc2051b3901560db823914ee29fc12d825d090229dc2cd82590ae60ed42d08ee5000e015212eca7f036e08e453b90d504b705bc6e38e508473166c0db81f5090209642b983a30b521c8435883c5127d07d62cd8481036e0964102881d003a07d42fc85db02c609642b983a30b521c84358835701364004169823922361ccc22390fc84730f1443b4205835e2a4a0fac59b13a206de00e81b70b521c8435882c5219e373c53241b796fa06dc53b401d803a0c3410289a703ea26544cb83891bfe22420fac1f51356243c11c89a50db2007211cc01d040a269c53b85a90e4e17dc0db891303762442102c1f50902007453b859b0bc2136c4cf830b16e6192c4f9845f1aea09dc5ba41f583ea17644d341f5803a29dc102890f036f06bc5b4418584ae2df200ec01d0bf105be298848104b20b840b78efc81b3267c2d485a12076049c3ad89cf01d2105200ec4810b3616a439385f70e421ac42d085e10bb6007416989a701b207d425c8185047206dc28441858b521c8435885e10bb60074169825b03ea1c7c6d28f6f030a112c8198df883eb07d44d3425b8bc2176c00e89a705a6096c0b1825d134a430c88d425d82c625da12dc5db003a0b4c2f080d904b6269c240859b0b521c9c2fb825d097208e611c8da90a222284779892284bb269c8ca89a484b700742f085db01b2269c2d082d30902166c12d81b70a1226948618a5684b709e414585a102c6226412d40d9803a12042cd85a101b2121c0b1918b11320a2c13c825b882e11d408540d981b200720fac9a52186112a06cc59b16e60a1475b401d8bb600746f2801d01b2451c66e8b7c81b317844d385a90e3e369439086c5133a03644cd401d8b521c8435885db003a112c2f089a70e3e369436281f51392398c4ed41f581b2373c4e540d9888e466c52e87fb1b2d007624080d90b3600740c2c025035e12042ed859b0b521c9c2fb881d04ba00940d785e1134e40ec0fa81850b9a285a0fac9a512fa44840dd899681b312042cd80d903ea058c81d801d84b2407c00e881c83eb036403ed14700fa2df206cc5db01b240cc4d540d98bb616a439086b1089617844d384810b3616a438f8da5236633dc4d285111e1e355445681cd01b207d46a9903a83eb16a438f8da52366269467b85111aaa27640fa40d982c607d412c80d884ab25045268a648453168401c42098cfa06f2102c1ff007a176c4cf85a90e4e17dc2a2838f1f4500fe01f888e83ef00fc16c41f3807e34aa0e2c03f0ca5019601f8064837b00fc30e4017807e005a099c03f1c210156240859b00aa462480440559f46166c127825905260b4c240865722b23bf4252802514ee08dc09983f906fa0dc41bb835721220152099c8bf049e36a40998d45181a0cb47b84133963204cc4a841b78b3609640db84eb22ae12dc42882590b3615cc0e6801f013600940e682590016465a0dbcc9f000d06ce20c801308350686103894e81d703ac5da418b8b7a057a0b5c035066a03d4347415f8bae2bc207ec29b01f303e407e8146827b176c056413b92aa250a09cc1c104d2231409e41258b324022084cac915a612fc5654103822e135a077c1f105e63c4a070cf39221d01a62b18fa080c7058c7e48b3514750116031806918a5010e084847502ed01060f68d9c807f1d748438103027603bc3c3803f008a010c09c87210e3e1bcc6d280410f163c443c281251a860b4c6d390bf01c1010609c87210de61b1409d80ef0f0e00fc0208045024a09645268e5115021e1435c81ed0ef23ba43c08ed70efe467c3b9413b8eba421c01f80c502761dfc7b79088827700fc3b1857d018a0104022832f0b4a1c84362812510421de476b842b0ee60ea402d877481df17840af80ef0efe04ec3ae40ef833603bc3a3803f004a1d740b1874d03421d620afc15f0f0a05ac3bf803f01de0ccc3a3416b9eea3ce4774415f8ef603bc3a3803f02be1dfc05680010eb21d74162876704b217644108eef0f161de41698fc282bf1d7416287671ede421a09dc1a70e9904e62d4803f807e040e3a380ef859a1d72070c9bb0f0100fe3c485df007d03662b982bf060a026c1e04075814e2b1a01fc03f210e1d7201fc12501b201d40708143028a) (ReplayFast.packedGroup 6 0x17842ec804308be021406981790bba10dc08e8ef9023a02cc2f084a7095a0c2c20840438166177401785d900860fb41f88401024a013c02282a104b203b2022c84f238e042c047909b20d5010e05985dd005e17641f783f10802013c0218899020e22a406288c0808700bc1f8810b016600bc1f681250bb21774027802f08720a8427e82d311821ccc59c402f816632cc017804304b2209c251802f008602cc6598259104e120400985d91496058c2ee80ec808700bc0598cb30086059c0e94043816600bc0b385dd0542000c06280d6805f17640598045094e06640178b730ad6166c021837f06e2155c1078f24808714bc269402f808a17642f0802f00da010c05984a7239e4714256809b0b3e15ca036c02f00ab17641744043861601b2017c04501861784021802f06160be48bb8410805f096405984a70bc212b401782c3022e026c049808d22ee13240b990d6805f02cc25384ad04b232cc109802f136e37346ce8ea107a60272021c259016601140cc84a70186176465985e103fe40042ee82bd009e083c109805709f603441488575024212b404689b700f60aa407480571b9a0f0c021876b00aa02fc2d24121803604820ccc0b3196607440598cb3039e02cc65985e116d201b202bd1350ab901162b38485008a2cec240856d0202015c2ee884a80af031480f80d0808b1764174856d01861774218805702e2212c2f081b3082229dc186804480af030c2408cc30bba0e0c2aa839f02e2128c02b40b3894a02ca045c08b1121035e06b88c081db212c2d480bf8e3e369439086f3163e446c8d49102816702cc0d0816309c21784184830d238a17640cc80bf2136280c13f80ec833302cc18684e10bc2106c2f080b302c6068418491c502e6127c04284e109b6071427d810b01da0a8431681ed02d206620e2c5e10166068418491c509c20b0c15f81ed05d218b407641a184ae02ca076c30d0821035e58681c1146902ce27080251696212a02bc057043901162a6830b035e01148a08d9d0be612b43548efd01ae02740e889dd052101162888269035e17840ff854720760aac12c81a10786004c1858d9d0bba117c2568efd055201ec06b80b303a20dfc074830d013a14b40b983752282015c4ee8bf90ed622bc47f80ed100e24e445e81c503d601141328ca703e6344a0d0d03b0bba178412c81af0342248420841a187020dfc2f090e6825307c479a8e9e81f708142408259104e07d201bc0fb006e2b2c88e804d15a204a40e4848103ea00944cc81af058a298c12c81a0839308e45678129155e03ec0268ad10b521c9c2fb87210de6447401b8acb159242840ec8ac7045e14444cc82c514c607246a98ad3159a394454081e50dfe3b620ecc99904722b3c07d804d15a216a439385f704d21dc416290cf0bb62b4c0e48f730a7e369c67b822300f2056c08441c9a23a00dc5658239159e144428a826282534474094826b159104a64cc804d15a216a439086e1223a0b1453190a100a612747f1819b04822b32026c5b90bae177c01b8acb01f62b4c867804d039a447412c823913322b3c4598a9b0b362b1c1c781291592069c39f8acd09123c4c06a857301360c1400f412981f6096488e8037159608e456784811eaa209c5668113158501362ef80fb006e2b2c2cd908305a6096454d911d04722b3c56385d1158637f40268ac909ba059a026ca9b0fe208e4567838f133205ac4594037a23a08e4567804d0a262b3401b825d15910136867911d009a2b4c01b8ac903923e1439c873b0dda17dc7b78acd02522b440268ad30afe08e42548acf09da11fc29c84af125e0c5c1c28a9b137216ec23641c981f609641698eef159a076411181c883b308e456780fb04b201344938ad2839303ec13482ab04722b3c0268ad304b20b4c7778acd08fe0af40f284f90de21cec88a815b05ba19f437987090ee214fc0dec079037904a60268ad301f609a411c8acf0ee2369c16990cf05560964094893f1dde0af414c8acc825321240ad8129044608ec084c20905b901362eb8ad10af2175c5688239159e414c13c80fb133208e456782c514c6293435c8acc806f03ec1348239159e11ec4cc810915a216a42bc91611cd20b2c39385f7006e01342a0853f00f20764110823e806f00dc569899904722b3c07d82cb127e144c5668a4d21990426143803784722b3c24a84a90b7a072401b81091165072611c8acf0afe14647c28d39116500de11c8acf0a3200dc0e4853e806f08e45678519006e15040e4c7090dc2266489988b2806f056c07d82690ee2088c03c81bd0cfa00dc16e40fb82962b442ef8239159e052c5688a2504de2b2c2c38a9b158e0e3c86780fb15860a1421c8887050d03ee54d8239159e2b1c1c781c91592052c568826f159603ec1434285a1422a6c11c8acf158e0e3c0a58ad104de2b2c7bb8ac5050a0a1e2eb8ad2850b10f476e41c9944a09bc5658587153608e45678285155e0e241438ad30a42221c401843903922b1c0c8843d15862b147bb90a0839309bc5658a250392070445941c9850a2abc1378acb153608e4567828715a61a6438586ed144a161c28c814b15a207242018ac2850f052c84b4285a23a09ae0b190a08297052c1358ac882972a6c11c814b159d09e67ab893e84df08e4567827915922a6c1378ad1029728942be8051155e)))) (q (q (q (ReplayFast.packedGroup 6 0x9a0b2c00715de16a4390840b055211c46b88389137e03d4465413b95de16a4390813b034e267209dc89706ca235a096c8bf034e27ba015c02b15dd049e1c48006824b093482e41199b92057a07fc19115e103f609d8aec81c309a40c1407980f2059423440d59b06047477c404184b2165c72880410ae501b64a9841e800f03f42ef899502322a9409380d51542049407e8aad153e10f400383ff153a177403640d594924744890406d81fe2a8c554812501c203545568581135e2a9c7d1806d1491049e1e7800681ff001c07e80d50b2238ac1858a7281c303f40cd8e2b02d1001e0038a95149203fc0938aa91f46001c55180e1036e05ba07fca491f460354036c1212241001e08c8aa501fa038406a84dd0bae001c14e8407215213046ba400781aa03f4715806d01fe327c07e8e2b0b2213742ee88af049e32bc00391c681ff03f471580d50902104c26e81af104e09ec2f98e87011a0a3c10f406d81fa035426e8591082601b413b895d011901b6240806d039a209a070c0fd0bae03f407080d502ce19cc6f38561224103865228aa3115e2654556885b1f46448441081c901c22a9a06aca4902ce03f42c68995034209bc06a8aa309ba0c2c1628a5f125622345b940d5a242059c0d0826f144226541298125155a160c55080fd0bba2aa406a8aa7033e11f428a805b153a11041a68fdd0e6e0cdc38a8fa7025903560b381a104de26545108aa101fa12248da8a9f2322016c06a8a9d066e103407f87ec834326545108aa1024a2ab40b3912103422a8c8c882530b0607140e086f503922a7c1d386750dbe441c24d41c981fa17744108aa901062a9a0e2c58323220704371891f220e3f6a0e0c47908fa2a9c4108d5301aa2a7c288833721fd06de4a98aa6834344841e18995024a2ab48c880fd0bba2aa40b18f6f125205ba0b4d1071545059e55281199492049c0b3811902d22a9a08cc0fd0bbe04620ccc6f5030b0e9c48f416f954e2a7c55091af1531046609383a11552046407e812502ce12a4093838d0a7235cc2db8d8e82d32aa40b48fa302c6254c551416782ce05a60928aac82cf049c55485191f46059c85f873722421b847b78aa31e92204438641679f460b4c8908eef224e27fa093c5dd01f904962eb80fc82332a641c58aa081fb3e8c52481192242048408c8fa322423dbc55580fd0859048612c8f131eaa045c75c4119955604642d487210dc23f8c5534119954e29248908aab0232048455180c50b521c9c2fb815d024a049a0aec163004a06bc03d8107090a24aa093caab02320484551802f15522d240b18b2507161e5429f838d024e2a7400e82b11e7637545ca8a9e824f049c02d85a9083603a44e74125955604640908aa3005e2aa40b18025035e066c45781271be637b428a82ad0e421c9c11e8da719ee199c36286f30bee0b4c21c91a512f2277c260805b0cf60494125878f16422d1459b82071b623e8412888c904cd0496369899e8243270c50a4119932a2a8c5559191018a292455585a90e3e369455385e11552058c2ed88af004a06bc55691210aee3cf4156825905a62a944bc82070039018e0f88062820f01ec2cb8a77035e36743e641058dea1ce421040459ede011207ecaa301b31784056407b809201ec4a480fd0bb601ec4c8804901ae01ec06280d920760b8412c88dd1e020af40b481ed01a2047446840fd8092219a03dc0490b4201ec024903b009203b67b7914681b739d403f40d98092036406d8531228e1b3481d40db81b201242ed80c5132203ec81d40d98092219c02490b3214101ee0c680ed228d012603d804901b2168401c82a1018a036c3198003110a0b445d181c106c1036e7788c9f1cea14d42e340d9818a022e08c811702090126024807b018a2df40b18091039e22142d082a10006176c2ec8127029600b4012819b01b20564045857d0b4e1ca436d87270bee1c84333825304ce29c435f80a703ed03664bd82c5143901262ed807b00922e4203dc5d900f6168406c8a4d007201ec7288a81149a3c0412c82e10b42035c24189030fce00940b78e07010e06da06cc0d9030a048206cc6bf219e176c06c815900f642cc5c885a90e521b6c39385f714e2422c83b822f087205742888d551f0206241098a1710990366012812080f7176401b807b0c72058c08380e9024e176c06d8a8114e21afc07e88a701b1036e03d863902c6041c074812701b6176c0ac86bf01fa26744d289591329036e17080da81fb16a416287290db61c9c2fb815914e21afc3b281f681b701ec31c8163004a06bc08380d71ca2096407d88dd0426074407e407b8bb617640908a8105c216a439486db0e4e17dc390861100f6036c56786b10dc2398c7f18bc081b7035c79780db158d01ee2ed85d90242184454082e10b521ca436d87270bee1c8406b807b1606036e1c780da820f176c08389908243433c8598b90820f16842ed81b281db293481d40d78bb6162c855409da1c6351a04cc4a11131023e2be857910ae261a046ce87024901ee5d5892d158d01b624084d4808b00bc04c4043a07600be2f08043008a00bc2b5856f06722db2017c5dd005e0e041be80b3196601140b381d100860aa43838b0d018a16743828e7d052d011602185e11925010e2ec8045008606640598cb302ce0742022c5dd0bc2013c0b94043805e) (ReplayFast.packedGroup 6 0x114252804d00ba006c20583a1018a120c2d080070312143c15081f8809b0134062804503620044022848303123d12026c011018a01142d08f6f054a01e42ed8615041e386c172805b01ca12948e38475009901e602d841880bb0c340084045818a01740008011004a29dc0228163209a447202ec011090629dc03d8025008a058c50287cf07460edc15885a50e423cac1634045931a004200dc0c50022168403c804501660a8400d40458022011402e84db0b4201ec027808f0b461c8435880c90002398c43c40c9802201e42d0804500f6013c042828c80bb00440a4801100f2011402e851100f626cc2f080c90b4e0004390871f0d623694065405d80ba3bc2065c07b1cc62b1c7a88f9280f300442d0804500f600941878e05009e04a481d4045802201140a480c4808b00440228443197a0312022c0110b4205c4022903a802301e4056832f0196176c06980e312fa16840038079065e032c05680d30816176c07182e5054e370c6b08c19002200d41f340d380f2014418a40cf8aee15f451b40cb8002032c03d80371cc61adc3948df31b3e28da065c079065e032c05b8282819701e4056840b00f2000405683fd018a168415380510196024407284751c7204d42d78eae819702b41fe91bf0b461c7c35d813d04e202b41fe82df05a2193c6f2407980f228b407080cb15b2016c81e40cb945a15f400380cb15e6169c38f86bb0e421b140708079018a033c00091b51721033e21d83a91b3237dc338833715fe3b6c58140cba07a01e451680e10b42016c20585e115b2039415387f901961caa03cc5a100f60314564818d207a2e44410807920960002049c821000101e66f98a5480af2814000404ba11641dc03c814f0265006e2418007072207e41b585aa80170004005801b032e3554241839105ae001a00dc0c901a6006c2418feb10fd006e06484830722001c00d85d90bb60e840fc401b8192034c07584330126120c2188ef1165a006402b801b00962a240678f4f05ce475a067c0c901a603ac218801900ae012c2f182e7019d03ae1aa89ac8193120c7788a69019206241df83811e19002e000800b01d632cc1df80fd06fa0d5421840fd81d632cc1df80fd003623d414080ff023307e400340ff88e20e8207ec01f13e20bd4003837303f103ae7788483103e03ac185864b0cc603f473a8b411e4903f6778880b0906207c075830b0c96198c140800700960ddc2f1847103f103ae79a871c81b305fc432404d8fa2242c226404b8bba177c2418007072207e41d0837514d1012612691c6804f001c1d08e8703f1000607e8ae90092009c514804d00022bac025863300b222da000c0fd15d2036457280010bba2bb40138a29000e03ac45b404b81fa2ba402587f50092009c5148007027222da07ec0010092115c013804b0fea036407e83ff090216342dc8a19150605d42d740fd8092000400385dd15da0364572838f00961fd40138a2915aa104c065830d074216e40728cac809700040b58001080e001c00085dd15da2b54025811915d1012e07e80490002009c22b899d0596250c0b1804a81fb1034000404981fa0004003804915da0e3c0b540fd800205a457380ff15d200040c58af107b62bac244853b116e26740d382c51f1a299c7aa80fc81ff00040e1815e804f009c026c5b90001009e000816b01fe1fd445b899d000205bc0138ae7048e060a013c02715e203fc3fa88b7009a2ba44ce80010bba2bb400384570596250c0b18ab30d321a445e1416f916e001c07f87f5006a00040af84610b7a262422f8c1681ff00042ef8ae5009a2ba42ee80ff15d904660c8815e81ff001c00084070bae03fc56a404d8002046457384dd009a177c2eb829d15ca2bc420390a9131235d2026c00102de013408c8ae7000e22dc24084dd133a16443fa8035014e28645fa416f8002046457385dd15da001c45b84dd061a177c20683a10dae1fd401a8c24823300040b48001023205ae2ef8ae48233001c000838f02de2b5408c804d081a22dc4ce800702d61fd20b7c8b7000205bc0c1c3ff009905be003800103162bc44ce81a70e7e2bac29d84571fb20b1407e812114cd05a62ee8aec82cf0c2c2f940d98bbe0002024c5dd0001009e2de815f0003000457885d9004d000600085bd004e115c0278ae680032bbc00080d9004d000644e85b3004e250c00084ed005e01220b2c053136d0126573800103c22bba000c45700922bbc2de80270bc2013c4a1800115cd04ee0298966825b17840d9404980922bbc013845700b62bac56a85e115ca4254169899d1a86220a024c04915de2b9c082d0b3006d01262de8027009e115a015cf6f005d009e0138aeb00560414576402b80922bbc22b802b02c6009401380c515e2128c083410595de009c06285a90e3e369439385f704d215dc6f691b31e7a46944ce82c50446056c3bb82dd0cfa06f2024c04915de009c2d487210dc226947f189ea809300ac577802708ae0414024805b15ce2bac8128ad4820b2bb45778af10aee009c06285a90e460b145738aeb14ce145412c810480572674576802b15e22a7c07e8aef1dbe0b2c2ed89628057009c5768aef0e7a03f46f64027804e2b9c5f38f6f0b65009e24a8039005604ec24a84eb000e00ac0cd8457034a2bbc2d4812d01221c9c2fb81650dae14fc71c85111d72)) (q (ReplayFast.packedGroup 6 0x5340698337084a10a41d681110c7601943a88a410e85034e1868f0f033e20d2054c0a91be61c8435880d31cc60002069c029004a22247da80d5105902a6014802511123ed4069882f01aa0004054800681ab046c71d40d39112001c05480010fc63ed41d891d1165102a6028802908c2168472c91a1117e05c40fd407f80f620fa039c48300fe214400e812b129d014601188bb1172178445f836103fe176c7da8f6f0b521c7c6d287270bee1d2c461803f117900a645d8023892a00443e5802300a206540148fe90242283c08280730b362a3a039c4950b4213ac39884e680a316a4054872080470414014807300a2008c2d487210dc23f8c07a88f3033626c4064ca3b018f07b405dc30704e501ce02880230b521c840f082c500e623ca028c5a90e420144054c19b11e501460288029034a00a40288125207501462d080a900a204b401440a9805202ec063903b03e202a4458834b0a5a0e7c1c140c7947627542aa81ef01622f1205dc0291302417481d4073834e22aa011c05100e6035406480d500e60144014802306a2021406c85d91db6047c1df8bcf0f9e3afc173856702020a6a011c05101aa03840148073004602ec03d899f018e446a011c05100e6035407080290bb200044cf85a90e421b1401180c7818e0b4c6a1903a8047279c01180d281c3178406a80730192014206cc1ef04850326064903a81ab16a439086e1005203542f091090349035601480730b42035409d85e281ab267c0148053092a17644d381a5000e06d476f82330325034e4298993021e279a064c9a70b521c9c2fb87210dc200a40f88259058625bc526834f1b4223d400784790932066c10b82330a82276488d40c78b521c7c6d28da71bf23f0c28880c6815b10c4000402980522df424a80110b521c8437080c9015a408c8c640c9a28e2df407180010bb60322056d14716fa0b7c05680cfa36a0002056c9ed015a2df40648fed177903266f280c91be5032e2f0897e819303245be80ad13da16a412c843d0e42109c3708a3e81932df424a83fd05be06ac12c8010818f246c00040b3926e0592048c1170345020e0418ac90122165c72881ed10ce096439282728123178c0098ad90bae001c5838af3071e044a041cb0300db2b3c03680570246024420585df055213a466180828123015c02e8d9d04b20244047859122ee279433f40918122024e25180408123015c02e81d11b3a048c04884a322ed02460eb845f0a7213a466190191615023e06a80410bc5020e00381f908e21062036c05700ba22fc0e8824d00da13a434a406d846e16ec34a405d84b206bc0f6894d2381015e12c825b1df900ce2ee83a08037006c2ee8bad13360b14532805715b200cc56e8adf00da2ac445a910f0dbe1ba40478ae30a2a020c50f800080670b7c00d85df15ae00cc53281f10122266c02b8ad915be0b7c0368ab1116a449402e82330e12170a02bc2df00ae3dbc5b04057975a2d840368ab115be015c56b838b15ba0b7c00d800701262b6c23f8bb50a2621bc3848d6f00021bcc19b84f9014f0794040409389ba38ac65985610da901b616f806d15b2058c5d6406d916a266c0478ae300360b1416582cd00ba29944a088610e12014c2ef85dd15ae2b7c4a9806d15ba26240f88219097e08cc56d85410a223f2a047c5d70035015e2ef801b93362e9c4cd809300362b640b1819c80372b840538a390126023c39086b11336006c3f982cb1282014c1628f7914ca2b740318057124a02dc01b40a78126023c39086e113362b8403d804d014e2b6416582c504aa3f8c56e40a7861a01ea049c08f0e4e17dc390800713362b845588093009a029c57180b315b2009425185d915be0b141c48a650a8a010413a40b39336017445a40a795c2024c00d87f3011e1ca436d87270d261c8435086e1000e029c56c80c708162b5a053c5bd15c2024c026808f0e4e17dc003804f003a2b7c34c8ada8127266c570803700f62b8c89c82cb15b2250403c88b4811f16a4570407993362b841628a6500563dbc56f8add018a0ab400e8ada80bb1b8403c913315b5006e00d8ad900ba0412036c085140a2b7c0368adc80af3de4731805715b9017600d805d15b1006e00d899b058a2994074801d15b6266c2d4871f1b4a1c8437985a1059625047b782a915ba0f8c047405d8b42017200dc0e90035017602e899a811f2dac571404b845e170c112804a80bb2b840478add0b521c84370805d1ee9023e5708bad0596250402681211a4501e603c8ad7034e0b1453286c50dc23dd41658add128207c424489e10a1a2b8c84083370abe0b347e7809310c101e603c85df15c101e60d382c514ca1b8424a8f7505962b744a0822703e227846a98adf15c628e42888da720a60b4c1198b8880bb069c45a404588e212940fc400b809a00dc0088045018a1294008904d0015006e02680450336006c3e888910b521c840a5803d814e080c421401b800e0044022801b018a1684153803d006a3dbc757403d894a306200dc01b12fe013403d85a90e4e1964022819b000e00dc067805d05961f7c1b0803d03c50176513890e809b00444c68011008a0174062804d081601e405984a500360e84003808f094a036446240b38616120c4958f831e89023e185801f0816120c64f808f1ae2471c3a0408f9382084c7a240798022) (ReplayFast.packedGroup 6 0x1455f4045800a2dda021c005135101060028b12807f001451a403d800a2c6a01cc00516f100a60028b82804b001452d4023800a230200ec0051701004e15c82e6802309cc0fe400b998e0002004c3b10001001600480050052004c2d081310045001601c80290046058c00580048013002400890ce8017102c37780408013010c2d487270bee008c01c802902c6004c008801d0012265c507803f12f900262d48721004600a401c8163004a066c0088009007a3aba004c011001616a439086670052008c01c8163004a066c00280130c2a084c021853b035e00242d08925013e02c413382ed12fa094449080788087004402185e114e1010e011802900261684021804f134d010e01180110052004c2d082c50086013c54b40438b5200e401180110052058c0128159035e00142418067000203ac50b4023804600445c8403980222df2009c01116fa01ec026800500f61764009801d0b4213a42cb8009007202bc7464039950e253434a8211131d004e241810680230014008807b0bb200742d08013009a00e406d8e50802300a400280430022048411480438052007400285a11ede013c06d8a84805300148a3804b1ede21640148023134100fe34c8006805340ec0768004803b00a400284891eaa008c00e8b90805308a400ec0050912002c00e859b007e00a483c8f170ae500a601f800b003a00a42f98327080a010601280070b420aa4022403f8b420014005801d005200fc5b2848900820144428895d008623d2028c4a5007d010e202895f055217c201fc59b091201447784029800a002c00e8b650b3600a4244803f1de20d1c021805184f625740e684d48087166c0138eb704ee023201fc03f094a009201fc0050016007401f818f0c59010625d81cd054500fe252800b000a00a40398b7c80171684150800a8053001489b88e91cea136c76d913711d214ac1078c74800b00142d0802902e2001401f802900862642002c00521aa00fe0208051007e00a400281632235014601f8029000a0314020805f00a225f202fc00500be00fc2f085a90e421bcc58a8b19161e3f348ec911b12fa0cdc053405f818a00a401f85e1000a017c00e8ac1000216a439086f316322c3c4fe8b1480bf00a40128041035e00fc02f80052235017e01f8005005216844be825900a2248408a80b10205010601f80051bc900fe020803f228d010601f903b018a00a401f8df3000a096402880be807f15dc01485e1001200fc012819b00820314003805f134e29c40368b6f1be61c843588dcf0ffa101400d405f818a017c6f987270bee0ab40dd8ab9132e0144337405f818a37cc39385f7134a0b1455d8699161229bc028c05701f5010601f80cb1be61c9c2fb8009000e01444a581bb127900fe0048041007e014682b90b4807f01040148163007e00246f9871f1b4a01448d9898280a301440628269000211242ac8ded0eae243c11e8235058a0422028cdf30e3e36942bb8f3d0ab1010601485e100bd00fe03e8029809600140118b070aee00a406285a90e3e369439385f704d2008c0048b010efa2c0c6f691a51e7a46cc11a815b037a19f416e8023171d00a62f080c5000a00a401f8041016616a412c871f1b4a0194028800119ba046c1698f15170901960118b0680a31c8c011843d03564464423805100b62d8c19d8b9a80a32dec19d8b5e8053008c48e4005805200142ed804180462bca014c5db018a01ec028802900820014049815880a300a48a34041861a0652014c005018a01ec2d0802904b20b8415f81171df201040cf8ee50a0100a62ed8158800b176403d8029000a0314028801d061a00940498a710b521c9c2fb8e5300ca0b144cb8bb1134501965368bb114c1014603d8029018a008c2ec89a100a20b145354051960211841e180828097008c433403f80462e42014c461132100261b080091f6a3dbc014401380f62934026400980523ed4004805108c216840178013009a015c02e81d1007e241c2cb82e102ba023c068403f802601342d487270bee3ed40148057000e00bc45f800900a211845da889b12020b340ae883a80273ed4014802f117e07fc004805100f622843aa82cd00fe16a40b187270e5223542fb86db0096273a004c051001211040548fb500523dbc01788bf007e001c1c7918711b6238c009804c80133ed401480a91ede37cc38f8da5005e22fc01f85bd19ee46cc00488db00ae013201fc02901523ed47b78065005200fc012819b00a237cc39486db0e4e17dc05485771f6a00bc45f80770ea626944678b6f03ed01de2bb80511be61c7c6d280a91f6a00a401788bf007e1c9c2fb81ff1ebe46cc8d28f3d1bda1d3c2228393044604ca032c029007e01446f987270bee02a47da82cd11263dbc01789a51ebe22fa01fc0511be61c7c6d287270bee02a40ff8fb500ca0b343a48077000202144b788bf007e269203bcdf30e521b6c39086c50d62256a032c0290152058c0288df30e521b6c38f8da50e421b143588fb505561d0c0698001087a2e4c50891a11ea23cc46fc863b02a608c403b806481a700a405481630e8637cc38f8da50e4e17dc0ff8fb5010a25bc45f803f107902a67da805108c202a406980010fa62ca2069ca0700a210f4054888900523ed415584611be646843998cf70e421ca4169851104621b1436d8f3100ee))) (q (q (ReplayFast.packedGroup 6 0x13b444a80f303da0dd42ea80bb01ad0006009800d00860044014802b005e00fc04082bf0ae20214000403f8bb200fc2ea859301a6020a01fc005087200e623e803f0096006c129833b0b1229e2017c5d900b6176c769843901c6011a015c011000a004c23e801d03ca13e437a86e30086008e887802280530044002801308fa00740f2851109f21bcc384800d0bb2176c02f8051045e012a012c00d0bb60044002801308fa13e437c86cb021a020402f804b1cca3e84012401d801a0af42b58571002217647468a86802700340458040801b00342f0802f008a00bc015800d002602042f0803907fa0134014801d074e015a026c5e1007b09347e44029801a00e41fe8011000a11f40178081021a00a428a804b0676454c03d4039803600ac169802f010204346f0803c8057003402783fd005e020401583a9003500ae006804f07fa00bc040810d0bc20044002802b057a28341288259011e02ec01c804580d6010201cc47d0dee1b1c6d5804a805700341fe802f010204342f08011000a07940f8804108fa031c01586f90de21b2c39d8dab009a00e452e8044809f00bc040804f1dde010402a80578022001423e802f0102043400685e100f601e4191915300960cdc1ce90ec80ab0e9c01b404f805e0204070800d005e0aec040810d0bc2013c36380550082024419b8ed7006d015638586c71b56012c7e4823300a201e421580630a85013e008804304b2001402a804108fa013a02ac00d005e1784035404f807a247c01f402f801a00bc2058011009e38e4704800d08ea0502027c0530286032423b81451b9602d45e2402f801a0044002802f00a6050c23b814502da28241b680bd066e47140618f1303ca01048918ed8805f004418a402b89f23ea4068400d802200140158041001a020401e85e3005e09241609001057e07942b8856b0ade02a4000833706ee10e470b8ed901061bc401f896d0e76160c793402b801a02040f882c1005e178a006c00d009e00ac0f882c1005e0142015c02b001a00f400880050082015c017805500ca0cec025406580860b040f2900108fa3b6401f8199006d015e028804f8a76178a006c5e3021a02cc025802f007a0044002805f001a010423e804f0d8e1b243788fa903ca0af4021805504b201ec0c2803e801b10f4017822713fe34d46a18083066e144400690ef1dfd013e19d8eff130a3e84032805b158d00a601c80cd005100ae05985e28023013c008802b1ede01040b1805680f3014428a803c80af012c028803d024e02b2027c011005602bc05385e28023176c01581631ede036406d804f0022165c12c8e511bc6079402c808300ae3ada02cc511008211fc27c805100be1be402580d50d4e0cec11991311dc1009601b805b00350046027802b01b2176c0b18f6f0082093410b81ed0022020c6cd80248023058c2c985371f6e0bd40088e86809f06bc01580d901b6176c0b18f6f008201e404181d1010e00961508023004a016402740878b2e096472882e111ba0a6c043888b042603e203cc5db00f214dc6f14079849a0a8401181cf074201e404e40258542000c041808d08fe0164435802481b700ac21c85db1ede01040b180db01c7012c19d805100f63acc364805f0d4a1bea070c3a700f5036e2ed8f6f0616173c124892a81b3020405785cf057e15c41bc80a8815f0204005c0af00160004181806e81ab034c0a886f30e120144509805e81a7144c02840af810202ba059c5dd005e27dc05940ada1e61c448d2407780ee02b2068c0450a2a00e2067c0c51ae103361d38b1c800f0cd400340cb8632001a062c32d000d00d601a8006817f0e3c00340b98636001a000c433000102be21a8000815310dc00040a788a60002042c45b0001020608d800080ef0edc000405d840a0172034c9d92075018e1c2817c80ab17642f08084808f1164000402f8bb200bc02385e1014d011e01780471ede02e2023c5e101521764474808300aa09641618f6f021a001423d80470482066c296850b066e0d540008077085241fc3634047815200bc023805504b20b0c0908e6b042a018c08e80ef1026171c0c380cd0a8e471c01140638bb202a40238055024239ac7b79184808f018c033402f8bb2019c017812105d100be054802f0436011c05780410bb202040008ea5021a01ec025833b00d102060338179010100be2ec802e80e70e1c003402f815e02a42f082d3005e04a401e88e90106001423d819b0afe126c03386df1042369403985c4805f00bc03380bf02363ac205fc0af033601040178005000202fc086807b00960e9c6d740bf815202fc16140c384c228c205fc02f04be06d2057c0a900ce3f242aa80ae815302a415c80c300ce07c401785e10bb202fa061c14300cd02a603f80670bb20ba409085e10152176401580af017f021418a40af80c624dc87640a98bc205cc05485d900560dd41cf836f062a02140f8850a8153176417340a780ce021602d80a700a601fc042845f018633240c980ba814f01fc02d804b00be006c0208007235a033a049d085000100160028b04811f001409f408d800a0552041c005161901fe00289b480fb0014406407b800a2b4203cc00507f501de002824480e700148a5406d800a455a033c005109501960028b9880bf001457d4051800a2c5a027c005148501360028b668097) (ReplayFast.packedGroup 6 0x132c08c400b8026002400e801900160e8471f82e7007e006c0e680390ada010c1b8806480870dd400540398032019c89584891256156c0cf401b8012002c01f82e7002600648ad803909dd002e0098019001200fc08c801b221600e4005915880730fd44e2401b8026006401f8119001215b400a83e905fe07341068412802b006427983eb0be1004e0068018801f03040bb85e88013017c00e800f0026002400c805b002a0fa41fa83a504b200e200ac043018a000408c805119fa01bc0ed804b049d003e0098009009a000400c801d049a0dd4024833100d6006c17380ab046e3e740e8800f22aa011c00a805d04f90126000801900b60fac080823700a20122023c237211a0742009c00900260fd40268175008e1f42009c00900aa0314021805700b203c4029801900260dac1b3804707e20374044806300ee32346478e7f18f1011e02685af008e1bf2031c089028d0166029803f19c1015e004804d0fa1015601f8d6680a7013471f403980320b9c035400980320034004401b8032016c00d806b09ee0b9a006c03f0019006e00c8e070be1002600e8cc30036002424a84e50231006e2098009092a006402d83711c7e0e841ba828306d60f3c272824d1d1a0404648887d1da21c1c0a3883a8013002400e801b082600e405f8467008500e600d8413001200741868013008601cc55e401b8826002400e801900b6006c2418b1102ce3eba00dc01d0a7201d43fb88b9006a306a004caff0036206c4148823017211043e8800919863592004c4130032016c49a837d001204047468c13200e000a00dcb0715fe22ec00d8af3006a02e42208c1706fa304a00cc01d0072014c026806301be00643288cab0002073c01f804923760112029c03f0072014c02480e7012a00ac1748f5d1406242c6b040538072039c01c805303aa016402a8095012e15cc240874480a7039401c402780020074013402380020134011403980f2015c00e8039002222e403d807d00a60e840218af9024e2ad203ec07d15f1014e029803f0302012203ec24f037222044de8cf480f701a4705801e80f301e403d87d1007e007445f80bf0086013400d802b11860dcc2208d7480f70074126803f1832471c6a581df1c16340203cc0e9002205d4038c03f0df9017e01f8c1880af004400e805f00ae22e202fc02b00ae22fc05f804305d2075401f824d00063584658915f1832352c7e0822d02ae38fc03880e90c5d015e0ea803f009100e600e8057002200e402a817707a616bc0ea803b00aa1f44024830d09c9015e01c8055002205dc02b805f07a616ba02fc055003e016402f83cf1d19017e3e8803f109d00860dc8021025e33d202bc05900720f3c7f9403b80aa0e843208042807300ec418801d00f2015c01c824d03aa017a03ac07515f9017e8e3823700be026202bc0590902015c44c8c9080f3027c01cc011007205cc0854039802200ec418817700720304648805717e600741268c8703aa04da022c0c102ee02946448c7a807720c400e803f183223bc680824d03be352a012c177004a00e601d8044804b03040bb803919122ccc01b83cd0d6a1b9401d80250fbd01d60f385190f9101be1158d44805300a41d0804280bb007402e819e80db12d4106400581ee0012006c00d000901ae0e5800480d338ac0024067a2ee0012032d1050009018e201800480bf16c4002405b8b22001202cc58d0009015e26e800480ab10340024051894a23ba027c5b90009013620380048097253400140479c120a0c00285b10351010e0218004808b19e43ef40438b6a35c2020c035183100fe2da8004807b00142ef8001003600744cf89a7017e044c4e68069134900ce0028035006616ec5f94039800a177c38940238402008a019c03517e9001e0038f2f0d1d00be03a899e8057175c0024029817e049c4664025885e19a2011c17702c22bda00fc0050b1a13745b9401d8bba0012009c033000900462ef8005800a019a006c29d0bbe03a42eb840d080e177460c80111ace003406283a106b60dac009824d1a96007468083751c0e1c1c8e3857a803b319400f8c1880270a7460c80111ace00342ef85dd07420dac632835b081a03a4009801d1a0209346a5801f83be082c4b4401d83ba0c4a009c37521e9004614e8407081a175c2c8837706e20bd4661837f10560c3c1b6872d0be6007c5118841090215cc04d82e71cee0b0a006c0cf1831002e2b7856b09a20dfc836400187fe019c1ff805b00fa0ffc000400580fe0006036800d0002165c12c8725000200341708e5103da25e2000c00d0bb2000400e8005057200f2002c01d0286014c0a28001001a172c2e785db002200140098175016e02c4037800b0e4a0ad451d819b079200da00ec00d0002173c00685db001a004c02185d900220074057800500960cec028805f006e0e9c37d86a30dc61acc1e58f74803b004400280130086016c049803900be10ec00d4001801a007400085db03ca083c0118025005200ac21c85d90026038c042402b8872004c00680430022001402d80390109009600e81e50002083c011800d0bb2176c008801309da010c2b585930b2a0afc0418081004a016401f4029803a0794000820f0046003401485d4804700340088005002611f402180c901ae22542ea851109f21bd4371802280030074000800d0026)) (q (ReplayFast.packedGroup 3 0x6c00581770082218a00fc009003e0024240801300320a2c144804280371f7c00581be8027002400c80130522456c1734013801200640e6803f001605dc00c800900b6004c00d802119c22ccc1e781ad1d1a3402010c1770df9006e00e830d0dfa00ea009c019004a104c034827b004d002e00580130032002400d802100720a24021848b0902271400083128087006402d826d12e100e600c805b00c213641fa897080430024009800b003605d4038803f0032016c14a801d20e2008419390c88043104c1bb8371007643b4186824d0041006e1ba803f0016004c004801b0032016c148829300c22cac4b8401b8012) (q (ReplayFast.packedGroup 2 0x1140078033006a00bc05f8007006d000e00a801f0036002c0bb801900b6000c01a8bff166624540d38e8d1805000e209801500420064004863d000600b400f801b001605dc00e84a900b609a446188bf191200f40148bff060e00c47468ccf02f6071c70c851718f601b405080a3000a005c06588368043) (ReplayFast.packedGroup 1 0x9e00ac0088019001a004c00c805b000215b41f589708003004c00c8001051200240f480208003007c00d800b003a000c00080230182)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30304 : (runProg 6 (evenMask 217) (s30304,get4 s30304 0) p30304).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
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
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h52 h64 h66 h84 h90 h96 h98 h100 h103 h108 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u94 := (R u30 Z1500 30)
  have u34 := (R u98 Z1712 98)
  have u39 := (R u103 Z1977 103)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u68 := (R (R (R (R (R Z190 u66 66) u67 67) u72 72) u84 84) u100 100)
  have good : Claims4 f s30304 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4837 u32 32) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1077,(R Z5404 u90 90),Z1077,Z1077⟩,⟨(R u108 Z2272 108),(R (R Z6791 u52 52) u68 68),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3352⟩,⟨⟨(R u1 Z395 1),Z5029,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1376,Z5551,Z1376,Z1376⟩,⟨(R u121 Z2535 121),(R Z7097 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3620⟩,⟨⟨(R u108 Z582 108),(R Z5186 u84 84),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u65 Z1701 65),(R (R Z5639 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2758,(R (R Z7529 u28 28) u52 52),Z2758,Z2758⟩,Z3823⟩,⟨⟨(R u1 Z825 1),(R Z5319 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u103 (R u71 Z2023 71) 103),Z5786,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u57 Z3030 57),(R Z7796 u52 52),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4451 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4882,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1135 7),(R (R (R Z5431 u32 32) u96 96) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2308,(R Z6869 u68 68),Z2308,Z2308⟩,Z3413⟩,⟨⟨Z443,(R (R Z5087 u84 84) u90 90),Z443,Z443⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z5591 u32 32) u96 96) u100 100),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2590,(R Z7200 u52 52),Z2590,Z2590⟩,Z3672⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z5206 u90 90),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R Z1788 u39 39),(R Z5656 u100 100),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2847,(R Z7596 u28 28),Z2847,Z2847⟩,Z3859⟩,⟨⟨Z875,(R (R (R Z5346 u32 32) u90 90) u96 96),Z875,Z875⟩,⟨(R (R Z2082 u72 72) u100 100),Z5810,(R (R Z2082 u72 72) u100 100),(R (R Z2082 u72 72) u100 100)⟩,Z3071,Z4579⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4924 u32 32) u96 96),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1205,Z5456,Z1205,Z1205⟩,⟨Z2407,Z6896,Z2407,Z2407⟩,Z3470⟩,⟨⟨(R (R Z492 u66 66) u90 90),(R (R (R Z5125 u32 32) u84 84) u96 96),(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5607 u32 32) u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2649,Z7340,Z2649,Z2649⟩,Z3722⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5238 u32 32) u96 96),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1894 u39 39),(R Z5685 u100 100),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7686,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R (R Z3999 u32 32) u96 96)⟩,⟨⟨Z926,(R Z5366 u90 90),Z926,Z926⟩,⟨Z2131,Z5832,Z2131,Z2131⟩,(R (R Z3232 u61 61) u64 64),(R (R Z4738 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z4982 u32 32) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1280 121),(R (R Z5510 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2454,Z6976,Z2454,Z2454⟩,Z3525⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R Z5160 u84 84),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1592,(R (R Z5623 u32 32) u96 96),Z1592,Z1592⟩,⟨Z2703,(R (R Z7451 u28 28) u52 52),Z2703,Z2703⟩,Z3776⟩,⟨⟨Z771,Z5276,Z771,Z771⟩,⟨(R (R Z1948 u46 46) u54 54),Z5717,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2946 57),(R (R Z7739 u28 28) u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4317 u32 32) u96 96)⟩,⟨⟨(R (R Z995 u28 28) u52 52),(R Z5386 u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z2210 u44 44),Z5851,(R Z2210 u44 44),(R Z2210 u44 44)⟩,(R u128 (R u126 Z3304 126) 128),(R Z4793 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4848 u100 100),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u30 Z1087 30),(R Z5408 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u108 Z2280 108),(R (R Z6816 u52 52) u68 68),(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3359⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1381,Z5557,Z1381,Z1381⟩,⟨(R u121 Z2544 121),(R Z7126 u52 52),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3647⟩,⟨⟨(R u108 Z591 108),(R Z5191 u84 84),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u98 Z1744 98),(R (R Z5643 u32 32) u96 96),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7566 u52 52),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3827⟩,⟨⟨(R u65 Z843 65),(R Z5323 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2042,Z5791,Z2042,Z2042⟩,⟨(R u57 Z3034 57),(R Z7840 u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4463 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4893,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5435 u32 32) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z6883 u52 52) u68 68),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3424⟩,⟨⟨Z459,(R Z5108 u84 84),Z459,Z459⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z5595 u32 32) u96 96) u100 100),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨Z2613,(R Z7248 u28 28),Z2613,Z2613⟩,Z3689⟩,⟨⟨Z653,Z5214,Z653,Z653⟩,⟨(R u103 Z1808 103),(R Z5669 u100 100),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R Z2851 u39 39),Z7624,(R Z2851 u39 39),(R Z2851 u39 39)⟩,Z3863⟩,⟨⟨Z882,(R (R (R Z5350 u32 32) u90 90) u96 96),Z882,Z882⟩,⟨(R u57 Z2095 57),Z5816,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z4619⟩⟩,⟨⟨⟨Z268,(R Z4944 u90 90),Z268,Z268⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),Z5477,(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨Z2417,Z6911,Z2417,Z2417⟩,Z3491⟩,⟨⟨Z500,(R (R Z5137 u84 84) u100 100),Z500,Z500⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5611 u32 32) u96 96),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2657,(R Z7361 u28 28),Z2657,Z2657⟩,Z3738⟩,⟨⟨(R u7 Z707 7),(R (R Z5242 u32 32) u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u103 Z1899 103),(R Z5692 u100 100),(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨Z2910,(R Z7694 u28 28),Z2910,Z2910⟩,(R (R Z4125 u84 84) u90 90)⟩,⟨⟨Z942,(R Z5373 u90 90),Z942,Z942⟩,⟨(R (R (R Z2160 u34 34) u44 44) u58 58),Z5836,(R (R (R Z2160 u34 34) u44 44) u58 58),(R (R (R Z2160 u34 34) u44 44) u58 58)⟩,(R u128 Z3242 128),Z4748⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z4986 u32 32) u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,(R (R Z5514 u32 32) u96 96),Z1341,Z1341⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z7016,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3568⟩,⟨⟨Z546,(R Z5165 u84 84),Z546,Z546⟩,⟨(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R Z5627 u32 32) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96),(R (R (R Z1604 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7481 u52 52),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3784⟩,⟨⟨Z780,Z5291,Z780,Z780⟩,⟨(R u98 Z1957 98),Z5724,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u121 Z2956 121),(R Z7753 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4421 u32 32) u96 96) u100 100)⟩,⟨⟨Z1044,(R Z5390 u90 90),Z1044,Z1044⟩,⟨(R u108 Z2217 108),Z5868,(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3319,(R (R Z4800 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4863,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1105,(R Z5412 u90 90),Z1105,Z1105⟩,⟨(R u108 (R Z2289 u100 100) 108),(R (R Z6839 u28 28) u68 68),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,Z3378⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1388,Z5564,Z1388,Z1388⟩,⟨(R u121 Z2551 121),(R (R Z7135 u28 28) u52 52),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3654⟩,⟨⟨Z620,(R (R Z5196 u90 90) u100 100),Z620,Z620⟩,⟨(R (R u98 (R Z1761 u66 66) 98) u100 100),(R (R Z5647 u32 32) u96 96),(R (R u98 (R Z1761 u66 66) 98) u100 100),(R (R u98 (R Z1761 u66 66) 98) u100 100)⟩,⟨Z2825,Z7581,Z2825,Z2825⟩,Z3831⟩,⟨⟨(R u65 Z851 65),(R Z5334 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2048,Z5795,Z2048,Z2048⟩,⟨(R u121 Z3048 121),(R Z7852 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4487 u100 100)⟩⟩,⟨⟨⟨Z155,(R (R (R Z4908 u32 32) u84 84) u96 96),Z155,Z155⟩,⟨(R u7 Z1149 7),(R (R Z5439 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6887,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3430⟩,⟨⟨Z467,(R (R (R Z5116 u32 32) u84 84) u96 96),Z467,Z467⟩,⟨Z1461,(R (R Z5599 u32 32) u96 96),Z1461,Z1461⟩,⟨(R Z2635 u52 52),(R (R Z7255 u28 28) u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3708⟩,⟨⟨(R u30 Z658 30),(R (R Z5222 u32 32) u96 96),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R (R Z1842 u34 34) u44 44) u52 52),(R Z5676 u100 100),(R (R (R Z1842 u34 34) u44 44) u52 52),(R (R (R Z1842 u34 34) u44 44) u52 52)⟩,⟨Z2862,(R Z7641 u52 52),Z2862,Z2862⟩,Z3875⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R (R Z5355 u90 90) u100 100),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R u121 Z2115 121),Z5820,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u108 Z3105 108),Z4647⟩⟩,⟨⟨⟨Z272,(R Z4949 u90 90),Z272,Z272⟩,⟨Z1235,Z5492,Z1235,Z1235⟩,⟨Z2428,Z6940,Z2428,Z2428⟩,Z3503⟩,⟨⟨Z515,(R Z5145 u84 84),Z515,Z515⟩,⟨(R (R u30 Z1521 30) u32 32),(R (R Z5615 u32 32) u96 96),(R (R u30 Z1521 30) u32 32),(R (R u30 Z1521 30) u32 32)⟩,⟨Z2661,(R Z7413 u28 28),Z2661,Z2661⟩,Z3757⟩,⟨⟨(R u7 Z716 7),(R (R Z5246 u32 32) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1905,(R Z5701 u100 100),Z1905,Z1905⟩,⟨(R u128 Z2922 128),(R Z7716 u52 52),(R u128 Z2922 128),(R u128 Z2922 128)⟩,(R Z4149 u84 84)⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5377 u90 90),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u108 Z2166 108),Z5843,(R u108 Z2166 108),(R u108 Z2166 108)⟩,Z3254,(R (R (R Z4755 u32 32) u84 84) u96 96)⟩⟩,⟨⟨⟨(R u7 Z340 7),(R (R Z4990 u32 32) u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),(R (R Z5518 u32 32) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u128 (R u108 Z2497 108) 128),(R Z7029 u52 52),(R u128 (R u108 Z2497 108) 128),(R u128 (R u108 Z2497 108) 128)⟩,Z3579⟩,⟨⟨Z557,(R Z5173 u84 84),Z557,Z557⟩,⟨(R u1 Z1674 1),(R (R Z5631 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2732,Z7494,Z2732,Z2732⟩,Z3801⟩,⟨⟨(R (R Z806 u72 72) u79 79),Z5305,(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨(R u103 (R u71 Z2010 71) 103),Z5736,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨(R u121 Z2963 121),(R (R Z7761 u28 28) u52 52),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4429 u32 32) u96 96)⟩,⟨⟨Z1058,(R Z5395 u90 90),Z1058,Z1058⟩,⟨(R u108 Z2222 108),(R (R Z6729 u52 52) u68 68),(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3326,(R (R Z4828 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4869,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5416 u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u108 (R Z2293 u100 100) 108),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,Z3385⟩,⟨⟨(R u65 Z430 65),(R (R Z5081 u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1392,(R (R (R Z5587 u32 32) u96 96) u100 100),Z1392,Z1392⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z7170 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3663⟩,⟨⟨Z632,(R Z5200 u90 90),Z632,Z632⟩,⟨Z1767,(R (R Z5651 u32 32) u96 96),Z1767,Z1767⟩,⟨Z2830,(R Z7591 u28 28),Z2830,Z2830⟩,Z3839⟩,⟨⟨Z859,(R (R (R Z5342 u32 32) u90 90) u96 96),Z859,Z859⟩,⟨(R Z2054 u39 39),Z5800,(R Z2054 u39 39),(R Z2054 u39 39)⟩,(R u121 Z3058 121),Z4523⟩⟩,⟨⟨⟨Z163,(R Z4914 u84 84),Z163,Z163⟩,⟨Z1195,(R Z5445 u100 100),Z1195,Z1195⟩,⟨Z2401,(R Z6891 u28 28),Z2401,Z2401⟩,Z3445⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R (R (R Z5120 u32 32) u84 84) u96 96),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨Z1487,(R (R Z5603 u32 32) u96 96),Z1487,Z1487⟩,⟨Z2645,(R Z7285 u52 52),Z2645,Z2645⟩,Z3715⟩,⟨⟨Z680,Z5234,Z680,Z680⟩,⟨Z1877,(R Z5681 u100 100),Z1877,Z1877⟩,⟨(R Z2873 u87 87),(R Z7651 u28 28),(R Z2873 u87 87),(R Z2873 u87 87)⟩,Z3883⟩,⟨⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R Z5361 u90 90) u100 100),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R u121 Z2123 121),Z5826,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u128 (R u108 Z3116 108) 128),Z4691⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),(R (R Z4966 u32 32) u96 96),(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R u121 Z1274 121),Z5505,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2439,Z6965,Z2439,Z2439⟩,Z3512⟩,⟨⟨Z523,(R Z5152 u84 84),Z523,Z523⟩,⟨Z1571,(R (R Z5619 u32 32) u96 96),Z1571,Z1571⟩,⟨Z2665,(R Z7444 u28 28),Z2665,Z2665⟩,Z3761⟩,⟨⟨(R u7 Z723 7),Z5260,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1922 u69 69),(R Z5705 u100 100),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u57 Z2939 57),(R Z7734 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4203 u32 32) u96 96)⟩,⟨⟨Z971,(R Z5381 u90 90),Z971,Z971⟩,⟨Z2202,Z5847,Z2202,Z2202⟩,(R u128 (R u126 Z3292 126) 128),(R Z4768 u90 90)⟩⟩,⟨⟨⟨(R u7 Z344 7),Z5015,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1372,(R Z5530 u100 100),Z1372,Z1372⟩,⟨Z2507,(R Z7058 u28 28),Z2507,Z2507⟩,Z3606⟩,⟨⟨Z575,(R Z5177 u84 84),Z575,Z575⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5635 u32 32) u96 96),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7520 u52 52),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3808⟩,⟨⟨Z811,Z5312,Z811,Z811⟩,⟨(R u103 (R u71 Z2018 71) 103),Z5752,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R u57 Z3020 57),(R (R Z7768 u28 28) u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4439 u32 32) u96 96)⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z5399 u90 90),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z2230,(R Z6757 u68 68),Z2230,Z2230⟩,Z3337,(R (R Z4832 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4838 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u30 Z1078 30),(R Z5405 u90 90),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u108 Z2274 108),(R (R Z6796 u28 28) u68 68),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3353⟩,⟨⟨(R u1 Z396 1),Z5033,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1377,Z5552,Z1377,Z1377⟩,⟨(R u121 Z2538 121),(R Z7105 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3642⟩,⟨⟨Z584,(R Z5187 u84 84),Z584,Z584⟩,⟨(R u65 Z1703 65),(R (R Z5640 u32 32) u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2761,(R Z7530 u28 28),Z2761,Z2761⟩,Z3824⟩,⟨⟨(R u1 Z827 1),(R Z5320 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u103 Z2024 103),Z5788,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u57 Z3031 57),(R Z7830 u52 52),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4453 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4883,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1137 7),(R (R Z5432 u32 32) u96 96),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2310,(R Z6875 u68 68),Z2310,Z2310⟩,Z3415⟩,⟨⟨Z452,(R (R (R Z5089 u32 32) u84 84) u96 96),Z452,Z452⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R (R Z5592 u32 32) u96 96) u100 100),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u98 Z2596 98),(R Z7205 u28 28),(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3674⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R Z5207 u90 90),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨(R Z1790 u39 39),(R Z5661 u100 100),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R Z2848 u39 39),(R Z7603 u52 52),(R Z2848 u39 39),(R Z2848 u39 39)⟩,Z3860⟩,⟨⟨Z877,(R (R (R Z5347 u32 32) u90 90) u96 96),Z877,Z877⟩,⟨Z2083,Z5812,Z2083,Z2083⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z4587⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4937 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1206 u32 32),Z5462,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2408,Z6898,Z2408,Z2408⟩,Z3471⟩,⟨⟨Z493,(R (R (R Z5126 u32 32) u84 84) u96 96),Z493,Z493⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5608 u32 32) u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2651,(R Z7343 u28 28),Z2651,Z2651⟩,Z3733⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z5239 u32 32) u96 96),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1895 u39 39),(R Z5686 u100 100),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7688 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,(R Z4049 u84 84)⟩,⟨⟨Z938,(R Z5370 u90 90),Z938,Z938⟩,⟨Z2136,Z5833,Z2136,Z2136⟩,(R (R Z3233 u61 61) u64 64),Z4743⟩⟩,⟨⟨⟨(R u7 Z312 7),(R (R Z4983 u32 32) u96 96),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1282 u90 90),(R (R Z5511 u32 32) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2463,(R Z6990 u52 52),Z2463,Z2463⟩,Z3545⟩,⟨⟨(R Z543 u67 67),(R Z5161 u84 84),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R Z5624 u32 32) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96),(R (R (R Z1600 u79 79) u87 87) u96 96)⟩,⟨(R Z2713 u100 100),(R Z7452 u28 28),(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3778⟩,⟨⟨Z773,Z5285,Z773,Z773⟩,⟨(R (R (R Z1949 u34 34) u46 46) u54 54),Z5719,(R (R (R Z1949 u34 34) u46 46) u54 54),(R (R (R Z1949 u34 34) u46 46) u54 54)⟩,⟨(R u57 Z2947 57),(R Z7740 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4319 u32 32) u96 96)⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z5387 u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z2212 u44 44),Z5852,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u128 (R Z3315 u96 96) 128),(R Z4794 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4852,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1088,(R Z5409 u90 90),Z1088,Z1088⟩,⟨(R u108 Z2281 108),(R (R Z6827 u52 52) u68 68),(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3372⟩,⟨⟨(R u65 Z415 65),(R Z5063 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1384,Z5558,Z1384,Z1384⟩,⟨(R u121 Z2547 121),(R Z7128 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3649⟩,⟨⟨(R Z593 u68 68),(R Z5192 u84 84),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨(R u98 Z1746 98),(R (R Z5644 u32 32) u96 96),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7568 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3828⟩,⟨⟨(R u65 Z845 65),(R Z5326 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2044,Z5792,Z2044,Z2044⟩,⟨(R u121 Z3045 121),(R Z7846 u52 52),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4467 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4896,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5436 u32 32) u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6884,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3425⟩,⟨⟨Z461,(R Z5111 u84 84),Z461,Z461⟩,⟨Z1447,(R (R (R Z5596 u32 32) u96 96) u100 100),Z1447,Z1447⟩,⟨Z2625,(R Z7251 u28 28),Z2625,Z2625⟩,Z3691⟩,⟨⟨Z654,Z5215,Z654,Z654⟩,⟨(R (R Z1815 u67 67) u100 100),(R Z5672 u100 100),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨Z2852,(R Z7625 u52 52),Z2852,Z2852⟩,Z3864⟩,⟨⟨Z883,(R (R (R Z5351 u32 32) u90 90) u96 96),Z883,Z883⟩,⟨(R u57 Z2099 57),Z5817,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u128 Z3102 128),Z4623⟩⟩,⟨⟨⟨Z269,(R Z4945 u90 90),Z269,Z269⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z5479,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,⟨(R Z2425 u39 39),Z6920,(R Z2425 u39 39),(R Z2425 u39 39)⟩,Z3498⟩,⟨⟨Z503,(R Z5140 u84 84),Z503,Z503⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5612 u32 32) u96 96),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2658,Z7367,Z2658,Z2658⟩,Z3739⟩,⟨⟨(R u7 Z710 7),(R (R Z5243 u32 32) u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u103 Z1900 103),(R Z5698 u100 100),(R u103 Z1900 103),(R u103 Z1900 103)⟩,⟨(R u128 Z2912 128),(R (R Z7695 u28 28) u52 52),(R u128 Z2912 128),(R u128 Z2912 128)⟩,(R (R (R Z4137 u32 32) u84 84) u96 96)⟩,⟨⟨Z943,(R Z5374 u90 90),Z943,Z943⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z5837,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩,(R u128 Z3244 128),Z4750⟩⟩,⟨⟨⟨(R u7 Z337 7),(R (R Z4987 u32 32) u96 96),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1352,(R (R Z5515 u32 32) u96 96),Z1352,Z1352⟩,⟨(R u108 Z2485 108),Z7022,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3569⟩,⟨⟨Z547,(R Z5170 u84 84),Z547,Z547⟩,⟨(R (R Z1605 u79 79) u87 87),(R (R Z5628 u32 32) u96 96),(R (R Z1605 u79 79) u87 87),(R (R Z1605 u79 79) u87 87)⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z7486 u52 52),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3786⟩,⟨⟨(R Z783 u32 32),Z5292,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u98 Z1963 98),Z5725,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u121 Z2957 121),(R Z7754 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4423 u32 32) u96 96) u100 100)⟩,⟨⟨Z1046,(R Z5391 u90 90),Z1046,Z1046⟩,⟨(R u108 Z2219 108),Z5871,(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3321,(R (R Z4813 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4865,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,(R Z5413 u90 90),Z1108,Z1108⟩,⟨(R u108 (R Z2290 u100 100) 108),(R (R Z6841 u28 28) u68 68),(R u108 (R Z2290 u100 100) 108),(R u108 (R Z2290 u100 100) 108)⟩,Z3380⟩,⟨⟨(R u65 Z424 65),(R (R Z5077 u84 84) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1389,Z5565,Z1389,Z1389⟩,⟨Z2556,(R Z7136 u28 28),Z2556,Z2556⟩,Z3656⟩,⟨⟨Z621,(R Z5197 u90 90),Z621,Z621⟩,⟨(R (R u98 (R Z1762 u66 66) 98) u100 100),(R (R Z5648 u32 32) u96 96),(R (R u98 (R Z1762 u66 66) 98) u100 100),(R (R u98 (R Z1762 u66 66) 98) u100 100)⟩,⟨Z2826,(R Z7586 u52 52),Z2826,Z2826⟩,Z3833⟩,⟨⟨(R u65 Z853 65),(R Z5339 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2050,Z5797,Z2050,Z2050⟩,(R u121 Z3055 121),(R Z4499 u100 100)⟩⟩,⟨⟨⟨Z156,(R Z4910 u84 84),Z156,Z156⟩,⟨Z1182,(R (R Z5440 u32 32) u96 96),Z1182,Z1182⟩,⟨(R (R Z2344 u110 110) u125 125),Z6888,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3437⟩,⟨⟨Z470,(R (R (R Z5117 u32 32) u84 84) u96 96),Z470,Z470⟩,⟨(R Z1473 u61 61),(R (R Z5600 u32 32) u96 96),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R Z2638 u52 52),(R Z7256 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3710⟩,⟨⟨Z663,Z5225,Z663,Z663⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5678 u100 100),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u103 Z2863 103),(R Z7643 u28 28),(R u103 Z2863 103),(R u103 Z2863 103)⟩,Z3880⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R (R Z5356 u90 90) u100 100),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u121 Z2117 121),Z5821,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u108 Z3107 108),Z4659⟩⟩,⟨⟨⟨Z293,(R Z4951 u90 90),Z293,Z293⟩,⟨(R u57 Z1239 57),Z5493,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u103 Z2429 103),(R Z6944 u52 52),(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3505⟩,⟨⟨Z518,(R Z5146 u84 84),Z518,Z518⟩,⟨Z1553,(R (R Z5616 u32 32) u96 96),Z1553,Z1553⟩,⟨Z2662,(R Z7421 u52 52),Z2662,Z2662⟩,Z3758⟩,⟨⟨(R u7 Z719 7),(R Z5250 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u103 Z1908 103),(R Z5702 u100 100),(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨Z2923,(R Z7725 u52 52),Z2923,Z2923⟩,(R Z4173 u84 84)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5378 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u108 (R u98 Z2177 98) 108),Z5844,(R u108 (R u98 Z2177 98) 108),(R u108 (R u98 Z2177 98) 108)⟩,Z3257,(R Z4758 u84 84)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z5000 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1364 u28 28),(R (R Z5519 u32 32) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u108 Z2498 108),(R Z7034 u52 52),(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3591⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z5174 u84 84),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u1 Z1675 1),(R (R Z5632 u32 32) u96 96),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2735,(R Z7499 u52 52),Z2735,Z2735⟩,Z3803⟩,⟨⟨(R (R (R Z808 u72 72) u79 79) u96 96),Z5306,(R (R (R Z808 u72 72) u79 79) u96 96),(R (R (R Z808 u72 72) u79 79) u96 96)⟩,⟨(R u103 (R u71 Z2012 71) 103),Z5737,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7762 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4431 u32 32) u96 96)⟩,⟨⟨Z1067,(R Z5396 u90 90),Z1067,Z1067⟩,⟨(R u108 Z2223 108),(R (R Z6738 u28 28) u68 68),(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3328,(R (R Z4829 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4870,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5417 u90 90),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R (R Z6847 u28 28) u68 68),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z3386⟩,⟨⟨(R u65 Z431 65),(R (R Z5083 u84 84) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1393,(R (R (R Z5588 u32 32) u96 96) u100 100),Z1393,Z1393⟩,⟨(R (R (R Z2585 u34 34) u54 54) u58 58),Z7179,(R (R (R Z2585 u34 34) u54 54) u58 58),(R (R (R Z2585 u34 34) u54 54) u58 58)⟩,Z3666⟩,⟨⟨Z635,(R Z5201 u90 90),Z635,Z635⟩,⟨Z1773,(R (R Z5652 u32 32) u96 96),Z1773,Z1773⟩,⟨Z2832,(R Z7592 u28 28),Z2832,Z2832⟩,Z3840⟩,⟨⟨Z864,(R (R (R Z5343 u32 32) u90 90) u96 96),Z864,Z864⟩,⟨(R Z2055 u39 39),Z5803,(R Z2055 u39 39),(R Z2055 u39 39)⟩,(R u121 Z3059 121),Z4527⟩⟩,⟨⟨⟨Z164,(R Z4916 u84 84),Z164,Z164⟩,⟨Z1198,(R Z5446 u100 100),Z1198,Z1198⟩,⟨Z2402,Z6892,Z2402,Z2402⟩,Z3446⟩,⟨⟨(R Z488 u66 66),(R (R (R Z5121 u32 32) u84 84) u96 96),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨Z1490,(R (R Z5604 u32 32) u96 96),Z1490,Z1490⟩,⟨Z2646,(R Z7290 u52 52),Z2646,Z2646⟩,Z3716⟩,⟨⟨Z683,(R (R (R Z5235 u32 32) u96 96) u100 100),Z683,Z683⟩,⟨Z1879,(R Z5682 u100 100),Z1879,Z1879⟩,⟨Z2878,(R Z7658 u52 52),Z2878,Z2878⟩,Z3884⟩,⟨⟨Z917,(R (R Z5362 u90 90) u100 100),Z917,Z917⟩,⟨(R u121 Z2125 121),Z5827,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u108 Z3117 108),Z4711⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R (R Z4979 u32 32) u96 96) u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1276 121),Z5506,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u103 Z2441 103),(R Z6969 u52 52),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3519⟩,⟨⟨Z529,(R Z5153 u84 84),Z529,Z529⟩,⟨Z1572,(R (R Z5620 u32 32) u96 96),Z1572,Z1572⟩,⟨Z2693,(R Z7446 u28 28),Z2693,Z2693⟩,Z3762⟩,⟨⟨(R u7 Z725 7),Z5266,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1924,(R Z5706 u100 100),Z1924,Z1924⟩,⟨(R u57 Z2940 57),(R Z7735 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R (R Z4261 u32 32) u90 90) u96 96)⟩,⟨⟨Z973,(R Z5382 u90 90),Z973,Z973⟩,⟨Z2206,Z5848,Z2206,Z2206⟩,(R u128 (R u126 Z3293 126) 128),(R (R Z4771 u32 32) u96 96)⟩⟩,⟨⟨⟨Z387,Z5016,Z387,Z387⟩,⟨Z1373,Z5533,Z1373,Z1373⟩,⟨(R u57 Z2509 57),(R Z7072 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3610⟩,⟨⟨(R u108 Z576 108),(R Z5183 u84 84),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R Z5636 u32 32) u96 96),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7522 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3818⟩,⟨⟨(R u1 Z814 1),(R (R (R Z5314 u32 32) u90 90) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u103 (R u71 Z2019 71) 103),Z5775,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R u57 Z3021 57),(R Z7780 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4443 u32 32) u96 96)⟩,⟨⟨(R Z1074 u69 69),(R Z5400 u90 90),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z2241,(R (R Z6762 u52 52) u68 68),Z2241,Z2241⟩,Z3339,(R (R Z4834 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4842 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1079,(R Z5406 u90 90),Z1079,Z1079⟩,⟨(R u108 Z2275 108),(R (R Z6804 u52 52) u68 68),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3355⟩,⟨⟨(R u1 Z398 1),Z5044,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1378,Z5553,Z1378,Z1378⟩,⟨(R u121 Z2541 121),Z7115,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3644⟩,⟨⟨(R u108 Z585 108),(R Z5188 u84 84),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u65 Z1704 65),(R (R Z5641 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2764,Z7552,Z2764,Z2764⟩,Z3825⟩,⟨⟨(R u1 Z830 1),(R Z5321 u90 90),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z2030,Z5789,Z2030,Z2030⟩,⟨(R u57 Z3032 57),(R Z7832 u52 52),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4455 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4886,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1139 7),(R (R Z5433 u32 32) u96 96),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z6876 u52 52) u68 68),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3417⟩,⟨⟨Z453,(R (R (R Z5102 u32 32) u84 84) u96 96),Z453,Z453⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R (R Z5593 u32 32) u96 96) u100 100),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u98 Z2602 98),(R Z7217 u28 28),(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3675⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R (R Z5209 u32 32) u96 96),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨(R Z1791 u39 39),(R Z5662 u100 100),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R Z2849 u39 39),(R Z7616 u52 52),(R Z2849 u39 39),(R Z2849 u39 39)⟩,Z3861⟩,⟨⟨Z878,(R (R (R Z5348 u32 32) u90 90) u96 96),Z878,Z878⟩,⟨(R u57 Z2086 57),Z5813,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z4595⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4939 u32 32) u90 90) u96 96),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1207 u32 32),Z5473,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2411,(R Z6899 u52 52),Z2411,Z2411⟩,Z3472⟩,⟨⟨Z496,(R (R Z5130 u84 84) u100 100),Z496,Z496⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5609 u32 32) u96 96),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2652,(R Z7353 u28 28),Z2652,Z2652⟩,Z3735⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5240 u32 32) u96 96),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R Z1897 u39 39),(R Z5688 u100 100),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7690 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R (R Z4069 u32 32) u96 96)⟩,⟨⟨Z940,(R Z5371 u90 90),Z940,Z940⟩,⟨(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),Z5834,(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2157 u34 34) u44 44) u46 46) u58 58)⟩,(R (R Z3234 u61 61) u64 64),Z4745⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u39 39),(R (R Z4984 u32 32) u96 96),(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R u30 Z1305 30),(R (R Z5512 u32 32) u96 96),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R Z6999 u28 28) u52 52),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3550⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R Z5163 u84 84),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨(R (R Z1602 u79 79) u96 96),(R (R Z5625 u32 32) u96 96),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z7459 u52 52),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3780⟩,⟨⟨Z776,Z5288,Z776,Z776⟩,⟨(R (R (R Z1950 u34 34) u46 46) u54 54),Z5721,(R (R (R Z1950 u34 34) u46 46) u54 54),(R (R (R Z1950 u34 34) u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7751 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4369 u32 32) u96 96)⟩,⟨⟨Z1023,(R Z5388 u90 90),Z1023,Z1023⟩,⟨(R Z2214 u44 44),Z5862,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3317,(R Z4796 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4856,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u30 Z1090 30),(R Z5410 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u108 Z2284 108),(R (R Z6829 u28 28) u68 68),(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3373⟩,⟨⟨(R u65 Z418 65),(R Z5066 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1385,Z5559,Z1385,Z1385⟩,⟨(R u121 Z2548 121),(R Z7131 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3651⟩,⟨⟨Z599,(R Z5193 u90 90),Z599,Z599⟩,⟨(R u98 Z1755 98),(R (R Z5645 u32 32) u96 96),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7576 u52 52),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3829⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5327 u32 32) u90 90) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2045,Z5793,Z2045,Z2045⟩,⟨(R u121 Z3046 121),Z7847,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4471 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4904 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5437 u32 32) u96 96),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2321 u61 61),Z6885,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3427⟩,⟨⟨Z462,(R Z5112 u84 84),Z462,Z462⟩,⟨(R u30 Z1449 30),(R (R (R Z5597 u32 32) u96 96) u100 100),(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2632,(R Z7252 u28 28),Z2632,Z2632⟩,Z3696⟩,⟨⟨(R u30 Z655 30),Z5218,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1825,(R Z5673 u100 100),Z1825,Z1825⟩,⟨(R u103 Z2854 103),(R Z7630 u52 52),(R u103 Z2854 103),(R u103 Z2854 103)⟩,Z3866⟩,⟨⟨Z887,(R (R Z5352 u90 90) u100 100),Z887,Z887⟩,⟨(R u57 Z2102 57),Z5818,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u128 (R u108 Z3103 108) 128),Z4635⟩⟩,⟨⟨⟨Z270,(R Z4946 u90 90),Z270,Z270⟩,⟨(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),Z5480,(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1233 u72 72) u84 84) u87 87) u96 96)⟩,⟨(R Z2426 u39 39),(R Z6922 u28 28),(R Z2426 u39 39),(R Z2426 u39 39)⟩,Z3500⟩,⟨⟨Z512,(R Z5141 u84 84),Z512,Z512⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5613 u32 32) u96 96),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2659,Z7385,Z2659,Z2659⟩,Z3754⟩,⟨⟨(R u7 Z713 7),(R (R Z5244 u32 32) u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1902,(R Z5699 u100 100),Z1902,Z1902⟩,⟨(R u128 Z2913 128),(R Z7696 u28 28),(R u128 Z2913 128),(R u128 Z2913 128)⟩,(R (R (R Z4139 u32 32) u84 84) u96 96)⟩,⟨⟨Z958,(R Z5375 u90 90),Z958,Z958⟩,⟨(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),Z5841,(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58),(R (R (R (R Z2162 u34 34) u44 44) u46 46) u58 58)⟩,(R u128 Z3246 128),(R Z4751 u84 84)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z4988 u32 32) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,(R (R Z5516 u32 32) u96 96),Z1358,Z1358⟩,⟨(R u128 (R u108 Z2486 108) 128),Z7024,(R u128 (R u108 Z2486 108) 128),(R u128 (R u108 Z2486 108) 128)⟩,Z3570⟩,⟨⟨Z548,(R Z5171 u84 84),Z548,Z548⟩,⟨Z1659,(R (R Z5629 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2719,(R Z7488 u52 52),Z2719,Z2719⟩,Z3787⟩,⟨⟨Z797,Z5293,Z797,Z797⟩,⟨(R (R Z1974 u110 110) u118 118),Z5729,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u121 Z2961 121),(R (R Z7757 u28 28) u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4425 u32 32) u96 96)⟩,⟨⟨Z1054,(R Z5393 u90 90),Z1054,Z1054⟩,⟨(R u108 Z2220 108),(R Z6713 u68 68),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3323,(R (R (R Z4826 u32 32) u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4867,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1114,(R Z5414 u90 90),Z1114,Z1114⟩,⟨(R u108 Z2291 108),(R (R Z6843 u28 28) u68 68),(R u108 Z2291 108),(R u108 Z2291 108)⟩,Z3382⟩,⟨⟨(R u65 Z427 65),(R (R Z5078 u84 84) u90 90),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1390,Z5571,Z1390,Z1390⟩,⟨Z2560,(R Z7156 u52 52),Z2560,Z2560⟩,Z3658⟩,⟨⟨Z625,(R Z5198 u90 90),Z625,Z625⟩,⟨(R (R u98 (R Z1764 u66 66) 98) u100 100),(R (R Z5649 u32 32) u96 96),(R (R u98 (R Z1764 u66 66) 98) u100 100),(R (R u98 (R Z1764 u66 66) 98) u100 100)⟩,⟨Z2827,(R Z7588 u28 28),Z2827,Z2827⟩,Z3835⟩,⟨⟨(R u65 Z854 65),(R (R (R (R Z5340 u32 32) u90 90) u96 96) u100 100),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2052 u39 39),Z5798,(R Z2052 u39 39),(R Z2052 u39 39)⟩,(R u121 Z3056 121),(R Z4509 u100 100)⟩⟩,⟨⟨⟨Z161,(R Z4911 u84 84),Z161,Z161⟩,⟨Z1189,(R (R Z5441 u32 32) u96 96),Z1189,Z1189⟩,⟨(R (R Z2345 u110 110) u125 125),Z6889,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3441⟩,⟨⟨Z473,(R (R (R Z5118 u32 32) u84 84) u96 96),Z473,Z473⟩,⟨Z1484,(R (R Z5601 u32 32) u96 96),Z1484,Z1484⟩,⟨Z2642,Z7262,Z2642,Z2642⟩,Z3712⟩,⟨⟨(R u30 Z664 30),Z5229,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R (R Z1844 u34 34) u44 44) u52 52),(R Z5679 u100 100),(R (R (R Z1844 u34 34) u44 44) u52 52),(R (R (R Z1844 u34 34) u44 44) u52 52)⟩,⟨(R u103 Z2865 103),(R Z7649 u28 28),(R u103 Z2865 103),(R u103 Z2865 103)⟩,Z3881⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R (R Z5359 u90 90) u100 100),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨(R u121 Z2119 121),Z5822,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u128 (R u108 Z3114 108) 128),Z4663⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),(R (R Z4953 u32 32) u96 96),(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R u57 Z1242 57),Z5498,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u103 Z2432 103),(R Z6949 u28 28),(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3506⟩,⟨⟨Z519,(R Z5147 u84 84),Z519,Z519⟩,⟨Z1564,(R (R Z5617 u32 32) u96 96),Z1564,Z1564⟩,⟨Z2663,(R Z7434 u28 28),Z2663,Z2663⟩,Z3759⟩,⟨⟨(R u7 Z720 7),(R Z5256 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u103 Z1911 103),(R Z5703 u100 100),(R u103 Z1911 103),(R u103 Z1911 103)⟩,⟨(R u128 Z2924 128),(R Z7730 u52 52),(R u128 Z2924 128),(R u128 Z2924 128)⟩,(R Z4185 u84 84)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5379 u90 90),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z2189,Z5845,Z2189,Z2189⟩,(R Z3263 u125 125),(R Z4762 u84 84)⟩⟩,⟨⟨⟨(R u7 Z342 7),(R Z5001 u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1365 u28 28),(R (R Z5520 u32 32) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u128 (R u108 Z2499 108) 128),(R Z7043 u28 28),(R u128 (R u108 Z2499 108) 128),(R u128 (R u108 Z2499 108) 128)⟩,Z3598⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R Z5175 u84 84),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5633 u32 32) u96 96),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2738,(R Z7512 u28 28),Z2738,Z2738⟩,Z3805⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u96 96),Z5308,(R (R (R Z809 u72 72) u79 79) u96 96),(R (R (R Z809 u72 72) u79 79) u96 96)⟩,⟨(R u103 (R u71 Z2013 71) 103),Z5748,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨Z3018,(R (R Z7766 u28 28) u52 52),Z3018,Z3018⟩,(R (R Z4435 u32 32) u96 96)⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5397 u90 90),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u108 Z2224 108),(R (R Z6746 u52 52) u68 68),(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3333,(R (R Z4830 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4875,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5418 u32 32) u96 96),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2295,(R (R Z6854 u52 52) u68 68),Z2295,Z2295⟩,Z3388⟩,⟨⟨Z436,(R (R Z5084 u84 84) u90 90),Z436,Z436⟩,⟨Z1430,(R (R (R Z5589 u32 32) u96 96) u100 100),Z1430,Z1430⟩,⟨(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),Z7185,(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2586 u34 34) u52 52) u54 54) u58 58)⟩,Z3670⟩,⟨⟨Z644,(R Z5202 u90 90),Z644,Z644⟩,⟨Z1779,(R Z5653 u100 100),Z1779,Z1779⟩,⟨Z2836,(R Z7594 u28 28),Z2836,Z2836⟩,Z3854⟩,⟨⟨Z866,(R (R (R Z5344 u32 32) u90 90) u96 96),Z866,Z866⟩,⟨(R u103 Z2058 103),Z5805,(R u103 Z2058 103),(R u103 Z2058 103)⟩,(R u121 Z3060 121),Z4539⟩⟩,⟨⟨⟨Z166,(R Z4917 u84 84),Z166,Z166⟩,⟨Z1201,(R Z5452 u100 100),Z1201,Z1201⟩,⟨Z2404,Z6894,Z2404,Z2404⟩,Z3449⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R (R (R Z5123 u32 32) u84 84) u96 96),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5605 u32 32) u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2647,(R Z7292 u52 52),Z2647,Z2647⟩,Z3718⟩,⟨⟨Z689,(R (R Z5236 u32 32) u96 96),Z689,Z689⟩,⟨Z1888,(R Z5683 u100 100),Z1888,Z1888⟩,⟨Z2888,Z7675,Z2888,Z2888⟩,Z3885⟩,⟨⟨Z919,(R Z5363 u90 90),Z919,Z919⟩,⟨(R u121 Z2126 121),Z5829,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3211,Z4719⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4980 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1277 121),Z5508,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u103 Z2444 103),(R Z6972 u28 28),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3521⟩,⟨⟨Z535,(R Z5155 u84 84),Z535,Z535⟩,⟨(R Z1574 u32 32),(R (R Z5621 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2694,(R Z7448 u28 28),Z2694,Z2694⟩,Z3763⟩,⟨⟨Z758,Z5269,Z758,Z758⟩,⟨Z1928,(R Z5707 u100 100),Z1928,Z1928⟩,⟨(R u57 Z2941 57),(R Z7736 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4263 u32 32) u90 90) u96 96)⟩,⟨⟨Z976,(R Z5383 u90 90),Z976,Z976⟩,⟨Z2207,Z5849,Z2207,Z2207⟩,(R u128 (R u126 Z3301 126) 128),Z4778⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5018,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1374,Z5540,Z1374,Z1374⟩,⟨(R u57 Z2512 57),(R Z7080 u52 52),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3611⟩,⟨⟨Z578,(R Z5184 u84 84),Z578,Z578⟩,⟨(R u65 Z1698 65),(R (R Z5637 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7524 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3821⟩,⟨⟨(R u1 Z817 1),(R Z5317 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u103 (R u71 Z2021 71) 103),Z5778,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u57 Z3022 57),(R Z7785 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4445 u32 32) u96 96)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R Z5401 u90 90),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u108 Z2269 108),(R (R Z6769 u28 28) u68 68),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3341,(R (R Z4835 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4846 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u30 Z1081 30),(R Z5407 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u108 Z2278 108),(R (R Z6808 u28 28) u68 68),(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3357⟩,⟨⟨(R u1 Z401 1),Z5052,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1379,Z5555,Z1379,Z1379⟩,⟨(R u121 Z2542 121),(R Z7118 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3645⟩,⟨⟨(R u108 Z588 108),(R Z5189 u84 84),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u98 Z1743 98),(R (R Z5642 u32 32) u96 96),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7558,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3826⟩,⟨⟨(R u65 Z840 65),(R Z5322 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2041,Z5790,Z2041,Z2041⟩,⟨(R u57 Z3033 57),Z7834,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4459 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4888,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1141 7),(R (R Z5434 u32 32) u96 96),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z6881 u52 52) u68 68),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3422⟩,⟨⟨Z456,(R Z5104 u84 84),Z456,Z456⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R (R Z5594 u32 32) u96 96) u100 100),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7246 u52 52),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3677⟩,⟨⟨Z652,(R Z5210 u100 100),Z652,Z652⟩,⟨Z1805,(R Z5665 u100 100),Z1805,Z1805⟩,⟨(R Z2850 u39 39),Z7618,(R Z2850 u39 39),(R Z2850 u39 39)⟩,Z3862⟩,⟨⟨Z879,(R (R (R Z5349 u32 32) u90 90) u96 96),Z879,Z879⟩,⟨(R u57 Z2089 57),Z5815,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z4607⟩⟩,⟨⟨⟨Z247,(R Z4943 u90 90),Z247,Z247⟩,⟨(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),Z5474,(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1229 u72 72) u84 84) u87 87) u96 96)⟩,⟨Z2413,Z6900,Z2413,Z2413⟩,Z3475⟩,⟨⟨Z499,(R (R Z5136 u84 84) u100 100),Z499,Z499⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5610 u32 32) u96 96),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2655,(R Z7359 u28 28),Z2655,Z2655⟩,Z3737⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z5241 u32 32) u96 96),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u103 Z1898 103),(R Z5691 u100 100),(R u103 Z1898 103),(R u103 Z1898 103)⟩,⟨(R u128 Z2909 128),(R Z7692 u28 28),(R u128 Z2909 128),(R u128 Z2909 128)⟩,(R (R Z4071 u32 32) u96 96)⟩,⟨⟨Z941,(R Z5372 u90 90),Z941,Z941⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5835,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,(R (R Z3235 u61 61) u64 64),Z4746⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z4985 u32 32) u96 96),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5513 u32 32) u96 96),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7003,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3564⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z5164 u84 84),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R Z5626 u32 32) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96),(R (R (R Z1603 u79 79) u87 87) u96 96)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7472 u52 52),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3782⟩,⟨⟨(R Z779 u32 32),Z5290,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u98 Z1951 98),Z5723,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u121 Z2955 121),(R (R Z7752 u28 28) u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4371 u32 32) u96 96)⟩,⟨⟨Z1032,(R Z5389 u90 90),Z1032,Z1032⟩,⟨(R u108 Z2216 108),Z5864,(R u108 Z2216 108),(R u108 Z2216 108)⟩,Z3318,(R Z4798 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4862,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1103,(R Z5411 u90 90),Z1103,Z1103⟩,⟨(R u108 Z2287 108),(R (R Z6837 u52 52) u68 68),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3375⟩,⟨⟨(R u65 Z421 65),(R Z5072 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1386,Z5562,Z1386,Z1386⟩,⟨(R u121 Z2550 121),(R Z7134 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3653⟩,⟨⟨Z609,(R (R (R Z5195 u32 32) u90 90) u96 96),Z609,Z609⟩,⟨(R (R u98 (R Z1760 u66 66) 98) u100 100),(R (R Z5646 u32 32) u96 96),(R (R u98 (R Z1760 u66 66) 98) u100 100),(R (R u98 (R Z1760 u66 66) 98) u100 100)⟩,⟨(R Z2771 u125 125),(R Z7578 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z3830⟩,⟨⟨(R u65 Z849 65),(R Z5330 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2047,Z5794,Z2047,Z2047⟩,⟨(R u121 Z3047 121),(R Z7848 u52 52),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4485 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4905 u84 84) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5438 u32 32) u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2339,Z6886,Z2339,Z2339⟩,Z3428⟩,⟨⟨Z466,(R (R (R (R Z5115 u32 32) u84 84) u96 96) u100 100),Z466,Z466⟩,⟨Z1458,(R (R Z5598 u32 32) u96 96),Z1458,Z1458⟩,⟨(R Z2634 u52 52),(R Z7254 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3707⟩,⟨⟨Z657,Z5221,Z657,Z657⟩,⟨(R (R (R Z1839 u34 34) u44 44) u52 52),(R Z5675 u100 100),(R (R (R Z1839 u34 34) u44 44) u52 52),(R (R (R Z1839 u34 34) u44 44) u52 52)⟩,⟨(R u103 Z2857 103),(R Z7632 u52 52),(R u103 Z2857 103),(R u103 Z2857 103)⟩,Z3868⟩,⟨⟨Z897,(R (R Z5353 u90 90) u100 100),Z897,Z897⟩,⟨(R u121 Z2112 121),Z5819,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u128 Z3104 128),Z4639⟩⟩,⟨⟨⟨Z271,(R Z4947 u90 90),Z271,Z271⟩,⟨(R (R (R Z1234 u72 72) u84 84) u96 96),Z5487,(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,⟨(R Z2427 u39 39),Z6926,(R Z2427 u39 39),(R Z2427 u39 39)⟩,Z3501⟩,⟨⟨Z514,(R Z5144 u84 84),Z514,Z514⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5614 u32 32) u96 96),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2660,(R Z7401 u28 28),Z2660,Z2660⟩,Z3756⟩,⟨⟨(R u7 Z714 7),(R (R Z5245 u32 32) u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1903,(R Z5700 u100 100),Z1903,Z1903⟩,⟨(R u128 Z2921 128),(R Z7703 u52 52),(R u128 Z2921 128),(R u128 Z2921 128)⟩,(R Z4145 u84 84)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5376 u90 90),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u108 (R u98 Z2164 98) 108),Z5842,(R u108 (R u98 Z2164 98) 108),(R u108 (R u98 Z2164 98) 108)⟩,(R u128 Z3247 128),(R (R Z4752 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z4989 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1359,(R (R Z5517 u32 32) u96 96),Z1359,Z1359⟩,⟨(R u108 Z2487 108),Z7026,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3572⟩,⟨⟨Z551,(R Z5172 u84 84),Z551,Z551⟩,⟨(R u1 Z1672 1),(R (R Z5630 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2731,(R Z7491 u28 28),Z2731,Z2731⟩,Z3789⟩,⟨⟨(R (R (R Z805 u72 72) u79 79) u96 96),Z5296,(R (R (R Z805 u72 72) u79 79) u96 96),(R (R (R Z805 u72 72) u79 79) u96 96)⟩,⟨(R u103 (R u71 Z2007 71) 103),Z5731,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R u121 Z2962 121),(R Z7760 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4427 u32 32) u96 96)⟩,⟨⟨Z1056,(R Z5394 u90 90),Z1056,Z1056⟩,⟨(R u108 Z2221 108),(R Z6725 u68 68),(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3325,(R (R Z4827 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4868,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5415 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u108 (R Z2292 u100 100) 108),(R (R Z6845 u28 28) u68 68),(R u108 (R Z2292 u100 100) 108),(R u108 (R Z2292 u100 100) 108)⟩,Z3384⟩,⟨⟨(R u65 Z428 65),(R (R Z5080 u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1391,Z5585,Z1391,Z1391⟩,⟨(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R Z7165 u52 52),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u34 34) u52 52) u54 54) u58 58)⟩,Z3661⟩,⟨⟨Z631,(R Z5199 u90 90),Z631,Z631⟩,⟨Z1765,(R (R Z5650 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2829,(R Z7590 u28 28),Z2829,Z2829⟩,Z3837⟩,⟨⟨(R u65 Z856 65),(R (R (R Z5341 u32 32) u90 90) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2053 u39 39),Z5799,(R Z2053 u39 39),(R Z2053 u39 39)⟩,(R u121 Z3057 121),(R Z4511 u100 100)⟩⟩,⟨⟨⟨Z162,(R Z4912 u84 84),Z162,Z162⟩,⟨Z1194,(R (R Z5442 u32 32) u96 96),Z1194,Z1194⟩,⟨(R (R Z2346 u110 110) u125 125),Z6890,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3443⟩,⟨⟨Z479,(R (R (R Z5119 u32 32) u84 84) u96 96),Z479,Z479⟩,⟨Z1485,(R (R Z5602 u32 32) u96 96),Z1485,Z1485⟩,⟨Z2643,(R Z7276 u52 52),Z2643,Z2643⟩,Z3713⟩,⟨⟨Z679,Z5233,Z679,Z679⟩,⟨Z1871,(R Z5680 u100 100),Z1871,Z1871⟩,⟨(R u103 Z2868 103),(R (R Z7650 u28 28) u52 52),(R u103 Z2868 103),(R u103 Z2868 103)⟩,Z3882⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R (R Z5360 u90 90) u100 100),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R u121 Z2121 121),Z5825,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u128 Z3115 128),Z4671⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z4961,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨(R u57 Z1248 57),Z5502,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u103 Z2438 103),(R Z6961 u28 28),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3508⟩,⟨⟨Z522,(R Z5149 u84 84),Z522,Z522⟩,⟨Z1566,(R (R Z5618 u32 32) u96 96),Z1566,Z1566⟩,⟨Z2664,(R Z7442 u52 52),Z2664,Z2664⟩,Z3760⟩,⟨⟨(R u7 Z722 7),(R Z5257 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1914,(R Z5704 u100 100),Z1914,Z1914⟩,⟨(R Z2927 u118 118),(R Z7732 u52 52),(R Z2927 u118 118),(R Z2927 u118 118)⟩,(R (R Z4201 u32 32) u96 96)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5380 u90 90),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z2200,Z5846,Z2200,Z2200⟩,(R u128 (R u126 Z3291 126) 128),(R Z4764 u84 84)⟩⟩,⟨⟨⟨(R u7 Z343 7),Z5012,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1369,(R Z5523 u100 100),Z1369,Z1369⟩,⟨(R u128 Z2500 128),(R Z7051 u52 52),(R u128 Z2500 128),(R u128 Z2500 128)⟩,Z3603⟩,⟨⟨Z573,(R Z5176 u84 84),Z573,Z573⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5634 u32 32) u96 96),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7515,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3806⟩,⟨⟨(R (R Z810 u72 72) u96 96),Z5309,(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,⟨(R u103 (R u71 Z2016 71) 103),Z5750,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R u57 Z3019 57),(R Z7767 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4437 u32 32) u96 96)⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z5398 u90 90),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u108 Z2225 108),(R (R Z6754 u28 28) u68 68),(R u108 Z2225 108),(R u108 Z2225 108)⟩,Z3335,(R (R Z4831 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4876,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u7 Z1132 7),Z5423,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2306,(R Z6866 u68 68),Z2306,Z2306⟩,Z3390⟩,⟨⟨Z440,(R (R Z5085 u84 84) u90 90),Z440,Z440⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z5590 u32 32) u96 96) u100 100),(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R u98 Z2589 98),(R Z7192 u28 28),(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3671⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R Z5204 u90 90),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨(R Z1787 u39 39),(R Z5655 u100 100),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2838,(R (R Z7595 u28 28) u52 52),Z2838,Z2838⟩,Z3858⟩,⟨⟨Z871,(R (R (R Z5345 u32 32) u90 90) u96 96),Z871,Z871⟩,⟨(R u103 Z2059 103),Z5809,(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z3069,Z4551⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4920 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1203 u32 32),Z5455,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2405,Z6895,Z2405,Z2405⟩,Z3469⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R (R (R Z5124 u32 32) u84 84) u96 96),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5606 u32 32) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2648,(R Z7322 u28 28),Z2648,Z2648⟩,Z3719⟩,⟨⟨(R Z699 u94 94),(R (R Z5237 u32 32) u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1893 u39 39),(R Z5684 u100 100),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7685 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,(R (R Z3997 u32 32) u96 96)⟩,⟨⟨Z921,(R Z5365 u90 90),Z921,Z921⟩,⟨(R u121 Z2128 121),Z5831,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3231,Z4727⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z4981 u32 32) u96 96),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5509 u32 32) u96 96) u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2450 u79 79),Z6975,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3524⟩,⟨⟨(R (R Z540 u67 67) u79 79),(R Z5156 u84 84),(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨(R Z1577 u32 32),(R (R Z5622 u32 32) u96 96),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2697,(R Z7450 u28 28),Z2697,Z2697⟩,Z3775⟩,⟨⟨Z765,Z5275,Z765,Z765⟩,⟨(R (R (R Z1945 u34 34) u46 46) u54 54),Z5711,(R (R (R Z1945 u34 34) u46 46) u54 54),(R (R (R Z1945 u34 34) u46 46) u54 54)⟩,⟨(R u57 Z2945 57),(R Z7738 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4311 u90 90)⟩,⟨⟨Z982,(R Z5384 u90 90),Z982,Z982⟩,⟨Z2209,Z5850,Z2209,Z2209⟩,(R u128 (R u126 Z3302 126) 128),(R (R (R Z4786 u32 32) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u1 Z392 1),Z5020,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,Z5544,Z1375,Z1375⟩,⟨(R u57 Z2518 57),(R Z7085 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3613⟩,⟨⟨(R u108 Z579 108),(R Z5185 u84 84),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R u65 Z1700 65),(R (R Z5638 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2745 u61 61),(R Z7528 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3822⟩,⟨⟨(R u1 Z823 1),(R Z5318 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u103 (R u71 Z2022 71) 103),Z5784,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u57 Z3029 57),(R Z7789 u52 52),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4447 u32 32) u96 96)⟩,⟨⟨Z1076,(R Z5402 u90 90),Z1076,Z1076⟩,⟨(R u108 Z2271 108),(R (R Z6783 u28 28) u68 68),(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3351,(R (R Z4836 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30304 ok30304)
