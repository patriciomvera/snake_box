import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s26011 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116992772206690358) (lf 90117) (lf 90117)) (node (lf 90068884478223274941366282) (lf 119858981978166) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16174882961) (lf 765688905285664780) (lf 16174882961) (lf 16174882961)) (lf 1657386792527921200)) (node (node (lf 42334217805837) (lf 963856087935844376) (lf 42334217805837) (lf 42334217805837)) (node (lf 1080969475564880016) (lf 9150666034429723279432) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 48933972287513) (lf 909809593067159572) (lf 48933972287513) (lf 48933972287513)) (lf 761917)) (node (node (lf 10182981046451145187332) (lf 15301640216) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 15235342531) (lf 136354072559706) (lf 15235342531) (lf 15235342531)) (node (lf 2105561) (lf 8560036930209727168534) (lf 2105561) (lf 2105561)) (lf 3244331)) (node (node (lf 6375596059) (lf 100067101294636) (lf 6375596059) (lf 6375596059)) (node (lf 13490512009) (lf 7453160220494521352200) (lf 13490512009) (lf 13490512009)) (node (lf 66528037642341) (lf 8781695105466144456742) (lf 66528037642341) (lf 66528037642341)) (lf 3506539))) (node (node (node (lf 1597575) (lf 1117002667811340360) (lf 1597575) (lf 1597575)) (node (lf 11611234445) (lf 112163071557696) (lf 11611234445) (lf 11611234445)) (node (lf 14698569875) (lf 6125012663782550487052) (lf 14698569875) (lf 14698569875)) (lf 958563)) (node (node (lf 81605370723245044590002182) (lf 11543085080) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 135801968320663) (lf 8855464088253328293964) (lf 135801968320663) (lf 135801968320663)) (node (lf 1794139) (lf 747685501624123412) (lf 1794139) (lf 1794139)) (lf 3514795)) (node (node (lf 13745439023113) (lf 9150359765465805717532) (lf 13745439023113) (lf 13745439023113)) (node (lf 117111478853765) (lf 16107044970) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678076773038304280644) (lf 6125039693076896153626) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3440961)) (node (node (lf 87045020344130017658339344) (lf 7822338316140471222316) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 927853687049044106) (lf 7305631303900850290696) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136905372803301) (lf 8781623053369664536624) (lf 136905372803301) (lf 136905372803301)) (lf 3473785))) (node (node (node (lf 1122437) (lf 1117010364392734806) (lf 1122437) (lf 1122437)) (node (lf 4228243495) (lf 9150666030031676768320) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 7969741114352389636108) (lf 1761367) (lf 1761367)) (lf 958565)) (node (node (lf 1187857) (lf 1080973869248479256) (lf 1187857) (lf 1187857)) (node (lf 11732417495893667069982) (lf 8855419056655101018196) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6241820701) (lf 882802288551657492) (lf 6241820701) (lf 6241820701)) (lf 3293455)) (node (node (lf 10671595675) (lf 9150485866255372320796) (lf 10671595675) (lf 10671595675)) (node (lf 98531217785703672605851654) (lf 5682227753418909384712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61029942616103) (lf 6494001599448057430048) (lf 61029942616103) (lf 61029942616103)) (lf 3490125)) (node (node (lf 1400995) (lf 8855401020266358947884) (lf 1400995) (lf 1400995)) (node (lf 13758931085) (lf 7305703361494888349704) (lf 13758931085) (lf 13758931085)) (node (lf 7315742797) (lf 8781695121958818873412) (lf 7315742797) (lf 7315742797)) (lf 100064618266648))) (node (node (node (lf 4899151881) (lf 136348502524010) (lf 4899151881) (lf 4899151881)) (node (lf 4362477613) (lf 9150548940839411433544) (lf 4362477613) (lf 4362477613)) (node (lf 135804653068487) (lf 7969876222341210996748) (lf 135804653068487) (lf 135804653068487)) (lf 13872496543863466164312)) (node (node (lf 1450129) (lf 14227767320) (lf 1450129) (lf 1450129)) (node (lf 12953575601) (lf 119861129461846) (lf 12953575601) (lf 12953575601)) (node (lf 14967070935) (lf 999910174259494932) (lf 14967070935) (lf 14967070935)) (lf 3375389)) (node (node (lf 85837127663781805736280076) (lf 117658213859356) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 40136939708425) (lf 855758700151996424) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805189808295) (lf 7969903254934091546656) (lf 135805189808295) (lf 135805189808295)) (lf 3277151)) (node (node (lf 127005875298467) (lf 131952938975276) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 7453376393276635529224) (lf 13893198023) (lf 13893198023)) (lf 62129856929895) (lf 900805696441352220)))) (node (node (node (node (lf 548875) (lf 900825483422728203) (lf 548875) (lf 548875)) (node (lf 11745452195) (lf 8855473083357955145782) (lf 11745452195) (lf 11745452195)) (node (lf 5839167571) (lf 891789696731086860) (lf 5839167571) (lf 5839167571)) (lf 16175194345)) (node (node (lf 95118293082253) (lf 1080949679992307736) (lf 95118293082253) (lf 95118293082253)) (node (lf 34638307581975) (lf 8412670172889455689804) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900403601361141784) (lf 1071939182068416532) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 1941725)) (node (node (lf 84023517438318590189256710) (lf 136347495776280) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 42336097181763) (lf 1080989262411546724) (lf 42336097181763) (lf 42336097181763)) (node (lf 1153043565163249824) (lf 7453277321781414592534) (lf 1153043565163249824) (lf 1153043565163249824)) (lf 3375405)) (node (node (lf 10805829787) (lf 7896071249239915102252) (lf 10805829787) (lf 10805829787)) (node (lf 13490495625) (lf 8781325793804024987656) (lf 13490495625) (lf 13490495625)) (node (lf 8121032805) (lf 8560262121186212380714) (lf 8121032805) (lf 8121032805)) (lf 3375473))) (node (node (node (lf 1335443) (lf 963882479503720524) (lf 1335443) (lf 1335443)) (node (lf 15906250925) (lf 9150539929242110165056) (lf 15906250925) (lf 15906250925)) (node (lf 102762974726248130400632900) (lf 7305604284502109274124) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 974931)) (node (node (lf 1433745) (lf 963875879145439256) (lf 1433745) (lf 1433745)) (node (lf 16711688375) (lf 126457528238156) (lf 16711688375) (lf 16711688375)) (node (lf 122610245066907) (lf 891800691847462932) (lf 122610245066907) (lf 122610245066907)) (lf 3227913)) (node (node (lf 48929945346057) (lf 9150404801462079504412) (lf 48929945346057) (lf 48929945346057)) (node (lf 125908377182341) (lf 675614719150833672) (lf 125908377182341) (lf 125908377182341)) (node (lf 13134604257418583777348) (lf 7969714100451206758426) (lf 13134604257418583777348) (lf 13134604257418583777348)) (lf 3547567)) (node (node (lf 10625612834976674545680) (lf 918828889097732140) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 1679437) (lf 7010510420318724866056) (lf 1679437) (lf 1679437)) (node (lf 1117024664621465828) (lf 8191237178713918963774) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3219847))) (node (node (node (lf 1613957) (lf 14630838362) (lf 1613957) (lf 1613957)) (node (lf 11879702695) (lf 8043699260418551283784) (lf 11879702695) (lf 11879702695)) (node (lf 52232641372183) (lf 7305676342096147333132) (lf 52232641372183) (lf 52232641372183)) (lf 8121147479)) (node (node (lf 2214731785) (lf 963882476215304216) (lf 2214731785) (lf 2214731785)) (node (lf 12953575599) (lf 9150611997831264501844) (lf 12953575599) (lf 12953575599)) (node (lf 14832853197) (lf 1044931877552914452) (lf 14832853197) (lf 14832853197)) (lf 3227925)) (node (node (lf 14698111123) (lf 918820093004709916) (lf 14698111123) (lf 14698111123)) (node (lf 127007083520195) (lf 6493884492663606050824) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108608643239) (lf 7305676353091263610912) (lf 128108608643239) (lf 128108608643239)) (lf 3473749)) (node (node (lf 15235113123) (lf 119858310889516) (lf 15235113123) (lf 15235113123)) (node (lf 8707854107422429315212) (lf 8560081958509419560968) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194605) (lf 8560262136579375169606) (lf 7584194605) (lf 7584194605)) (lf 109960491499544))) (node (node (node (lf 900799099506311300) (lf 1117024658043895920) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 4362477585) (lf 9150566955237920948296) (lf 4362477585) (lf 4362477585)) (node (lf 9076798002144061571222) (lf 8560181039900245147660) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 17249018103)) (node (node (lf 1812127763) (lf 117654858416152) (lf 1812127763) (lf 1812127763)) (node (lf 17248559281) (lf 126458199326806) (lf 17248559281) (lf 17248559281)) (node (lf 14967038111) (lf 1044957166320730132) (lf 14967038111) (lf 14967038111)) (lf 3178785)) (node (node (lf 87971467575436) (lf 119857237147676) (lf 87971467575436) (lf 87971467575436)) (node (lf 57730333745221) (lf 972852292208459784) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076843046387410583718) (lf 7010555472807673069606) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3375461)) (node (node (lf 1035927981061849222) (lf 7822320307239519846454) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 8781541966586139164680) (lf 16040714439) (lf 16040714439)) (lf 132507192058063) (lf 10469212171)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12885426187) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131661) (lf 131953610063926) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430150867) (lf 1044912086343385100) (lf 14430150867) (lf 14430150867)) (lf 16175177961)) (node (node (lf 7526974222789667537028) (lf 900814488306286616) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11437512784544503480342) (lf 116561923440716) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564384969) (lf 855768595756695572) (lf 14564384969) (lf 14564384969)) (lf 2105585)) (node (node (lf 118209782145171) (lf 16643981336) (lf 118209782145171) (lf 118209782145171)) (node (lf 55531042086981) (lf 131956697071716) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 7969849206241004863510) (lf 7181492323) (lf 7181492323)) (lf 3522861)) (node (node (lf 10671579287) (lf 9150449846254446313516) (lf 10671579287) (lf 10671579287)) (node (lf 8560262138234951729288) (lf 7305604282303086018568) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7584161865) (lf 7969876242132420296752) (lf 7584161865) (lf 7584161865)) (lf 3482023))) (node (node (node (lf 1089541) (lf 963886877550231636) (lf 1089541) (lf 1089541)) (node (lf 1433647) (lf 981890278997311552) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400518164) (lf 7231844329804901122060) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 811091)) (node (node (lf 1695883) (lf 1080969471201902616) (lf 1695883) (lf 1695883)) (node (lf 1556650) (lf 9150666036628746534988) (lf 1556650) (lf 1556650)) (node (lf 999920078253867162) (lf 1071944679626637332) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195149)) (node (node (lf 48930482233353) (lf 864776897476165660) (lf 48930482233353) (lf 48930482233353)) (node (lf 8412670170696942895236) (lf 82471626653716) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15369789637) (lf 7231916395095520575514) (lf 15369789637) (lf 15369789637)) (lf 3260743)) (node (node (lf 10805813393) (lf 7896161321232462676012) (lf 10805813393) (lf 10805813393)) (node (lf 12249124504285601103884) (lf 8560036922513145774088) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1117024664621449416) (lf 7969885260326791331908) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 3441021))) (node (node (node (lf 319495) (lf 1117018060974129252) (lf 319495) (lf 319495)) (node (lf 12819226795) (lf 9150503904843137646664) (lf 12819226795) (lf 12819226795)) (node (lf 119311441748167) (lf 7231916387398939181068) (lf 119311441748167) (lf 119311441748167)) (lf 16712130791)) (node (node (lf 10805715085) (lf 1117004865827602456) (lf 10805715085) (lf 10805715085)) (node (lf 864796144030826654) (lf 1117009263874359380) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810589) (lf 891820483057057812) (lf 1810589) (lf 1810589)) (lf 3227927)) (node (node (lf 18143888236557) (lf 7896161312436369653788) (lf 18143888236557) (lf 18143888236557)) (node (lf 7896134315035445444742) (lf 7969624018563054534664) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 135805324288167) (lf 8560081971703559094304) (lf 135805324288167) (lf 135805324288167)) (lf 3178841)) (node (node (lf 1876141) (lf 125355869110316) (lf 1876141) (lf 1876141)) (node (lf 7449731147) (lf 7969849198544423469064) (lf 7449731147) (lf 7449731147)) (node (lf 16175177957) (lf 8560289168072744091736) (lf 16175177957) (lf 16175177957)) (lf 117657073008664))) (node (node (node (lf 221195) (lf 16643981323) (lf 221195) (lf 221195)) (node (lf 132503030849709) (lf 8855464086054305038408) (lf 132503030849709) (lf 132503030849709)) (node (lf 1777753) (lf 693636807732150292) (lf 1777753) (lf 1777753)) (lf 17249018073)) (node (node (lf 14161207443) (lf 1026940568519524376) (lf 14161207443) (lf 14161207443)) (node (lf 5033730115) (lf 131955757547606) (lf 5033730115) (lf 5033730115)) (node (lf 1827033) (lf 7231844335302459260950) (lf 1827033) (lf 1827033)) (lf 3227943)) (node (node (lf 120957017759884) (lf 126454307012636) (lf 120957017759884) (lf 120957017759884)) (node (lf 12101532535098123534404) (lf 5682272789415183171592) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 62129454243941) (lf 8560145025396877279270) (lf 62129454243941) (lf 62129454243941)) (lf 3506533)) (node (node (lf 7046750217) (lf 9150503894947532996662) (lf 7046750217) (lf 7046750217)) (node (lf 16174932169) (lf 8560262102494514708488) (lf 16174932169) (lf 16174932169)) (lf 1080995317645164718) (lf 963864887317676076)))) (node (node (node (node (lf 1335429) (lf 963880280748900424) (lf 1335429) (lf 1335429)) (node (lf 11068532865974057410572) (lf 900825485704495168) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 14698602707) (lf 7231799293808627335180) (lf 14698602707) (lf 14698602707)) (lf 141303419314353)) (node (node (lf 139275) (lf 1026915279751708696) (lf 139275) (lf 139275)) (node (lf 12282290327) (lf 8855419052257054507084) (lf 12282290327) (lf 12282290327)) (node (lf 16711885013) (lf 972862187813158932) (lf 16711885013) (lf 16711885013)) (lf 3195139)) (node (node (lf 963870385950048390) (lf 8043555121041219354652) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 125908377182403) (lf 9150666050922397696102) (lf 125908377182403) (lf 125908377182403)) (node (lf 15504007363) (lf 8560172038198548529174) (lf 15504007363) (lf 15504007363)) (lf 3162431)) (node (node (lf 14966579351) (lf 8412616112101741101100) (lf 14966579351) (lf 14966579351)) (node (lf 99740291233317385788735498) (lf 8559982879317617229832) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 128108608659657) (lf 7969885249331675054128) (lf 128108608659657) (lf 128108608659657)) (lf 3375481))) (node (node (node (lf 1409392645) (lf 14227767307) (lf 1409392645) (lf 1409392645)) (node (lf 7449485359) (lf 125357211287616) (lf 7449485359) (lf 7449485359)) (node (lf 120960776315090) (lf 8560009903114404757516) (lf 120960776315090) (lf 120960776315090)) (lf 2023635)) (node (node (lf 1433759) (lf 963880277192015896) (lf 1433759) (lf 1433759)) (node (lf 4362575917) (lf 963886875604074580) (lf 4362575917) (lf 4362575917)) (node (lf 6241869909) (lf 972868784883023892) (lf 6241869909) (lf 6241869909)) (lf 3162383)) (node (node (lf 1269787) (lf 7822320292945868685340) (lf 1269787) (lf 1269787)) (node (lf 47834058006599) (lf 1044953868658344024) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676933) (lf 8560172040397571784730) (lf 15906676933) (lf 15906676933)) (lf 3195211)) (node (node (lf 1335331) (lf 8855392013067104190508) (lf 1335331) (lf 1335331)) (node (lf 112713566560397) (lf 7969759126551875895304) (lf 112713566560397) (lf 112713566560397)) (node (lf 109412288167125515646877738) (lf 8191327254005001420868) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3383707))) (node (node (node (lf 1368199) (lf 1117019160485757030) (lf 1368199) (lf 1368199)) (node (lf 16040583343) (lf 9150539933640156676168) (lf 16040583343) (lf 16040583343)) (node (lf 119311441649815) (lf 8191147079233580695564) (lf 119311441649815) (lf 119311441649815)) (lf 16577781943)) (node (node (lf 11879456905) (lf 1026937269984591896) (lf 11879456905) (lf 11879456905)) (node (lf 1441187619047702560) (lf 136353669906516) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1826911) (lf 909835981346619412) (lf 1826911) (lf 1826911)) (lf 3522841)) (node (node (lf 33537319477261) (lf 9150539909450900865052) (lf 33537319477261) (lf 33537319477261)) (node (lf 8486466157489704943750) (lf 720650709317615624) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 127008828350631) (lf 7969876233336327274528) (lf 127008828350631) (lf 127008828350631)) (lf 3440987)) (node (node (lf 3691372583) (lf 1080958476085968940) (lf 3691372583) (lf 3691372583)) (node (lf 1695947) (lf 7969876220142187741192) (lf 1695947) (lf 1695947)) (lf 15906676909) (lf 136348502523928))) (node (node (node (lf 1269899) (lf 864776894657298456) (lf 1269899) (lf 1269899)) (node (lf 864788446912544912) (lf 126457259802696) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526426882121) (lf 792716001010696212) (lf 66526426882121) (lf 66526426882121)) (lf 1007707)) (node (node (lf 10182728842672787832836) (lf 1035953265466703896) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 14161584323) (lf 1080983764853407834) (lf 14161584323) (lf 14161584323)) (node (lf 17248805025) (lf 6494001593950499291158) (lf 17248805025) (lf 17248805025)) (lf 3457321)) (node (node (lf 4228128799) (lf 9150666010240467468316) (lf 4228128799) (lf 4228128799)) (node (lf 119310502125765) (lf 6493929528659879837704) (lf 119310502125765) (lf 119310502125765)) (node (lf 66528037642343) (lf 7969885243834116915238) (lf 66528037642343) (lf 66528037642343)) (lf 3359083)) (node (node (lf 1333122667527847944) (lf 8486466144289054965814) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 1974477) (lf 675616911396077580) (lf 1974477) (lf 1974477)) (lf 1974385) (lf 11543085067))))) (node (node (node (node (node (lf 548869) (lf 12214919222) (lf 548869) (lf 548869)) (node (lf 10994736874783047434250) (lf 8855464076158700388406) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1974417) (lf 792710503452540940) (lf 1974417) (lf 1974417)) (lf 132507192107241)) (node (node (lf 80999653353768227677749252) (lf 1026906483658555416) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1080969475564863632) (lf 131954818023496) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 66526426865689) (lf 972859988789870612) (lf 66526426865689) (lf 66526426865689)) (lf 14020074998952721350716)) (node (node (lf 1237015) (lf 1080990361923141656) (lf 1237015) (lf 1237015)) (node (lf 14161633475) (lf 8855473108646722584676) (lf 14161633475) (lf 14161633475)) (node (lf 1777825) (lf 6494019608349008805910) (lf 1777825) (lf 1777825)) (lf 3260715)) (node (node (lf 4228112407) (lf 7379562415175108132908) (lf 4228112407) (lf 4228112407)) (node (lf 128107668906183) (lf 7969669054559328321544) (lf 128107668906183) (lf 128107668906183)) (node (lf 62129454227529) (lf 8560172049193664806954) (lf 62129454227529) (lf 62129454227529)) (lf 3285391))) (node (node (node (lf 1204363) (lf 13422878792) (lf 1204363) (lf 1204363)) (node (lf 15906218155) (lf 7896161332227578953792) (lf 15906218155) (lf 15906218155)) (node (lf 8043744303020015894674) (lf 6272586616372495335436) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 958547)) (node (node (lf 1187979) (lf 12214255640) (lf 1187979) (lf 1187979)) (node (lf 1107989974220062870) (lf 9150611993433217990732) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 52233044189259) (lf 792721498568917012) (lf 52233044189259) (lf 52233044189259)) (lf 3547567)) (node (node (lf 48929945346069) (lf 94568469331996) (lf 48929945346069) (lf 48929945346069)) (node (lf 125907571875973) (lf 16643981418) (lf 125907571875973) (lf 125907571875973)) (node (lf 13134604257418583777378) (lf 7010483408616565243930) (lf 13134604257418583777378) (lf 13134604257418583777378)) (lf 3473729)) (node (node (lf 10625473221738958618640) (lf 7896125292435443646508) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 981897982156300426) (lf 7969714090555602108424) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 132506789388489) (lf 8781695110963702595632) (lf 132506789388489) (lf 132506789388489)) (lf 3506553))) (node (node (node (lf 13221568645) (lf 14362402902) (lf 13221568645) (lf 13221568645)) (node (lf 7449468967) (lf 131954281152576) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 8191102043237306908684) (lf 52232775721031) (lf 52232775721031)) (lf 958549)) (node (node (lf 1140957193) (lf 1117002666804314136) (lf 1140957193) (lf 1140957193)) (node (lf 11732417495893667069982) (lf 9150566961834990714964) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 6241755165) (lf 891809487940616212) (lf 6241755165) (lf 6241755165)) (lf 3326223)) (node (node (lf 10537361555) (lf 109961632350236) (lf 10537361555) (lf 10537361555)) (node (lf 98531217821735768226848774) (lf 5903588682303826657288) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029808136231) (lf 7231871362397781671968) (lf 61029808136231) (lf 61029808136231)) (lf 3375445)) (node (node (lf 1859747) (lf 117659287601196) (lf 1859747) (lf 1859747)) (node (lf 14832738445) (lf 7453277314084833198088) (lf 14832738445) (lf 14832738445)) (node (lf 7315742765) (lf 7969903275824812474438) (lf 7315742765) (lf 7315742765)) (lf 100059182202891))) (node (node (node (lf 79791760533807327459983364) (lf 1106026) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3288702993) (lf 117661166649416) (lf 3288702993) (lf 3288702993)) (node (lf 122609976533143) (lf 8560172032700990390284) (lf 122609976533143) (lf 122609976533143)) (lf 1693419988264583272)) (node (node (lf 1204243) (lf 981902372551442456) (lf 1204243) (lf 1204243)) (node (lf 12953575585) (lf 9150611998930776129622) (lf 12953575585) (lf 12953575585)) (node (lf 14967070927) (lf 1044946171204288532) (lf 14967070927) (lf 14967070927)) (lf 3391773)) (node (node (lf 88521223397517) (lf 981870487788011548) (lf 88521223397517) (lf 88521223397517)) (node (lf 57730333745223) (lf 882780298318872584) (lf 57730333745223) (lf 57730333745223)) (node (lf 9076870068535266394310) (lf 8560199065293870940192) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3318163)) (node (node (lf 127005875364007) (lf 136350985551916) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972619) (lf 7969885227341442498568) (lf 14966972619) (lf 14966972619)) (lf 110620845065368920025317422) (lf 981870489734168604)))) (node (node (node (node (lf 286739) (lf 954868683179196480) (lf 286739) (lf 286739)) (node (lf 783720904639398026) (lf 126456051843126) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6107603027) (lf 909804095509004300) (lf 6107603027) (lf 6107603027)) (lf 132507192074417)) (node (node (lf 112710479126669) (lf 1116978477548142616) (lf 112710479126669) (lf 112710479126669)) (node (lf 11437260579116744491030) (lf 954875278302806092) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14564384981) (lf 747682203089190932) (lf 14564384981) (lf 14564384981)) (lf 17181802716)) (node (node (lf 84023517546408279848181766) (lf 868376) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 46734412161093) (lf 1117018059967381604) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859683) (lf 7969786155846221561878) (lf 1859683) (lf 1859683)) (lf 3391789)) (node (node (lf 10805829783) (lf 8412580083304722071596) (lf 10805829783) (lf 10805829783)) (node (lf 128107668906181) (lf 5903651732698609958920) (lf 128107668906181) (lf 128107668906181)) (node (lf 7047258185) (lf 7231979457584931782704) (lf 7047258185) (lf 7047258185)) (lf 3408241))) (node (node (node (lf 1597587) (lf 1117004866834595916) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 116561118134336) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400632852) (lf 7969687071156861091852) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 974899)) (node (node (lf 1695889) (lf 1026926274868150296) (lf 1695889) (lf 1695889)) (node (lf 2040001) (lf 1080976068272013388) (lf 2040001) (lf 2040001)) (node (lf 122610245001371) (lf 972865486348091412) (lf 122610245001371) (lf 122610245001371)) (lf 3260681)) (node (node (lf 18143619751945) (lf 100066027552796) (lf 18143619751945) (lf 18143619751945)) (node (lf 8412670172896167502018) (lf 720650715021967368) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241507) (lf 8560009910810986151962) (lf 15638241507) (lf 15638241507)) (lf 3162439)) (node (node (lf 10805829789) (lf 8855355984270085161004) (lf 10805829789) (lf 10805829789)) (node (lf 42336231399437) (lf 7231871349203642138632) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080992019110461640) (lf 7969885257028256448574) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3375485))) (node (node (node (lf 1105927) (lf 14630469643) (lf 1105927) (lf 1105927)) (node (lf 12819243183) (lf 8412634141893413404744) (lf 12819243183) (lf 12819243183)) (node (lf 65427317907479) (lf 7453250294686092181516) (lf 65427317907479) (lf 65427317907479)) (lf 8121147447)) (node (node (lf 3288473609) (lf 1026932871938015256) (lf 3288473609) (lf 3288473609)) (node (lf 12953575583) (lf 125358553464916) (lf 12953575583) (lf 12953575583)) (node (lf 14832853149) (lf 1071953475719790612) (lf 14832853149) (lf 14832853149)) (lf 3326229)) (node (node (lf 8043492070650799079562) (lf 8855355975473992138780) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 127007486189767) (lf 7231754255613330292744) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407277777095) (lf 8560054950105794822176) (lf 131407277777095) (lf 131407277777095)) (lf 3490133)) (node (node (lf 1417379) (lf 1026915280154820652) (lf 1417379) (lf 1417379)) (node (lf 1695823) (lf 8781442887394336833544) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 8560289158177139441734) (lf 7315693645) (lf 7315693645)) (lf 112159246352408))) (node (node (node (lf 109960357789828) (lf 16107233392) (lf 109960357789828) (lf 109960357789828)) (node (lf 7583834161) (lf 119860189937736) (lf 7583834161) (lf 7583834161)) (node (lf 9076770979996205891734) (lf 7969903243938975268876) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 16712130793)) (node (node (lf 3422740499) (lf 1080981565829988376) (lf 3422740499) (lf 3422740499)) (node (lf 17248559265) (lf 1117010363385987158) (lf 17248559265) (lf 17248559265)) (node (lf 122610245099679) (lf 1071984262045827092) (lf 122610245099679) (lf 122610245099679)) (lf 3211553)) (node (node (lf 120957017759898) (lf 125354795368476) (lf 120957017759898) (lf 120957017759898)) (node (lf 48933166948361) (lf 999873890375335944) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870068535266164902) (lf 7231916401692590342182) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3391845)) (node (node (lf 1035927981531652230) (lf 7896107283534492270646) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040845519) (lf 7969903241739952013320) (lf 16040845519) (lf 16040845519)) (lf 132507192058031) (lf 900814492534374444)))) (node (node (node (node (lf 1106053) (lf 918844280247222283) (lf 1106053) (lf 1106053)) (node (lf 11068532865974057410602) (lf 136351656640566) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 14698586323) (lf 1071933684510261260) (lf 14698586323) (lf 14698586323)) (lf 132507057856689)) (node (node (lf 7527046280383705464964) (lf 918828887084204056) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819292327) (lf 8412679180088710447180) (lf 12819292327) (lf 12819292327)) (node (lf 16711885015) (lf 882790193923571732) (lf 16711885015) (lf 16711885015)) (lf 17248952513)) (node (node (lf 118209782210711) (lf 7379472334386467536924) (lf 118209782210711) (lf 118209782210711)) (node (lf 117111478853827) (lf 136354743648356) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504023779) (lf 7305793441184017317910) (lf 15504023779) (lf 15504023779)) (lf 3408183)) (node (node (lf 12819095707) (lf 105564659515436) (lf 12819095707) (lf 12819095707)) (node (lf 1663051) (lf 7453178234893030866952) (lf 1663051) (lf 1663051)) (node (lf 8121032777) (lf 8191237171017337569328) (lf 8121032777) (lf 8121032777)) (lf 3539313))) (node (node (node (lf 872488965) (lf 1080980467862077524) (lf 872488965) (lf 872488965)) (node (lf 3288719403) (lf 9150566950839874437184) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530437) (lf 7305631306099873546252) (lf 119311307530437) (lf 119311307530437)) (lf 679987)) (node (node (lf 1302663) (lf 12885426200) (lf 1302663) (lf 1302663)) (node (lf 1556634) (lf 131955086458956) (lf 1556634) (lf 1556634)) (node (lf 999920078253801626) (lf 792724797103849492) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244301)) (node (node (lf 10330573015638421454868) (lf 9150449837458353291292) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 8412670172895966150788) (lf 84670649942036) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307766132933) (lf 8560081968405024210970) (lf 130307766132933) (lf 130307766132933)) (lf 3342663)) (node (node (lf 12953329821) (lf 8043735273822407524396) (lf 12953329821) (lf 12953329821)) (node (lf 13758980293) (lf 6494019600652427411464) (lf 13758980293) (lf 13758980293)) (node (lf 61030076604459) (lf 8191246189211708604484) (lf 61030076604459) (lf 61030076604459)) (lf 3473789))) (node (node (node (lf 581639) (lf 15301640203) (lf 581639) (lf 581639)) (node (lf 16040452267) (lf 112163608428616) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748119) (lf 7305703363693911605260) (lf 119311441748119) (lf 119311441748119)) (lf 16712130775)) (node (node (lf 11879456909) (lf 13690830872) (lf 11879456909) (lf 11879456909)) (node (lf 1581121) (lf 14227947604) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 972885277557686292) (lf 14832804045) (lf 14832804045)) (lf 3277079)) (node (node (lf 15944730714125) (lf 8043735265026314502172) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486430125394151096454) (lf 8559919828922833928200) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608413863) (lf 7305766425083811184672) (lf 128108608413863) (lf 128108608413863)) (lf 3342681)) (node (node (lf 1876101) (lf 1035922479409578028) (lf 1876101) (lf 1876101)) (node (lf 6375989319) (lf 8560145008904202862600) (lf 6375989319) (lf 6375989319)) (node (lf 16175177933) (lf 8781695132953935151192) (lf 16175177933) (lf 16175177933)) (lf 125353386082328))) (node (node (node (lf 352267) (lf 16644137080) (lf 352267) (lf 352267)) (node (lf 132504104607919) (lf 9150611991234194735176) (lf 132504104607919) (lf 132504104607919)) (node (lf 48934106603593) (lf 720658405899026452) (lf 48934106603593) (lf 48934106603593)) (lf 16712016089)) (node (node (lf 14161240211) (lf 119853881704472) (lf 14161240211) (lf 14161240211)) (node (lf 5033746499) (lf 136353804124246) (lf 5033746499) (lf 5033746499)) (node (lf 14967054497) (lf 7305631311597431685142) (lf 14967054497) (lf 14967054497)) (lf 3260711)) (node (node (lf 1302559) (lf 1080949679992946716) (lf 1302559) (lf 1302559)) (node (lf 99135754527523827993837576) (lf 5903633718300100444168) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66527500755045) (lf 7969876236634862157862) (lf 66527500755045) (lf 66527500755045)) (lf 3539301)) (node (node (lf 7046832137) (lf 112162400469046) (lf 7046832137) (lf 7046832137)) (node (lf 1974479) (lf 8781623031379431981064) (lf 1974479) (lf 1974479)) (lf 131957436039342) (lf 1026915282100977708)))) (node (node (node (node (lf 1597573) (lf 1026930675263766600) (lf 1597573) (lf 1597573)) (node (lf 11879686315) (lf 9150485886046581620800) (lf 11879686315) (lf 11879686315)) (node (lf 14430134467) (lf 7305586270103599759372) (lf 14430134467) (lf 14430134467)) (lf 16175145137)) (node (node (lf 253969) (lf 94565113888792) (lf 253969) (lf 253969)) (node (lf 16577388711) (lf 9150566957436944203852) (lf 16577388711) (lf 16577388711)) (node (lf 136903762026697) (lf 999883785980035092) (lf 136903762026697) (lf 136903762026697)) (lf 3227907)) (node (node (lf 963870386419851398) (lf 8486276978811053899804) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 117111747322053) (lf 131956831289446) (lf 117111747322053) (lf 117111747322053)) (node (lf 15504007331) (lf 8191246163922941165590) (lf 15504007331) (lf 15504007331)) (lf 3309887)) (node (node (lf 14966841503) (lf 900814490588217388) (lf 14966841503) (lf 14966841503)) (node (lf 120410416455883) (lf 6125039683181291503624) (lf 120410416455883) (lf 120410416455883)) (node (lf 136905372803303) (lf 8560181059691454447664) (lf 136905372803303) (lf 136905372803303)) (lf 3408249))) (node (node (node (lf 4630618117) (lf 14228217940) (lf 4630618117) (lf 4630618117)) (node (lf 3154468903) (lf 126456722931776) (lf 3154468903) (lf 3154468903)) (node (lf 118761551708356) (lf 6494001588452941152268) (lf 118761551708356) (lf 118761551708356)) (lf 1859795)) (node (node (lf 1695903) (lf 1026930672914726936) (lf 1695903) (lf 1695903)) (node (lf 4362575901) (lf 8855401042256591503444) (lf 4362575901) (lf 4362575901)) (node (lf 6241869901) (lf 999890383049900052) (lf 6241869901) (lf 6241869901)) (lf 3211535)) (node (node (lf 10404098780955983101962) (lf 7896107269240841109532) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 56630151028807) (lf 1044953869060997208) (lf 56630151028807) (lf 56630151028807)) (node (lf 1062977070778040516) (lf 7969885237237047148570) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3293515)) (node (node (lf 2886000675) (lf 9150539918246993887276) (lf 2886000675) (lf 2886000675)) (node (lf 130305886871693) (lf 8560054936911655288840) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 8560262135479863541828) (lf 1941613) (lf 1941613)) (lf 9059893259))) (node (node (node (lf 1630343) (lf 15436144742) (lf 1630343) (lf 1630343)) (node (lf 8781505959783715651750) (lf 116561655005256) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 135804250415255) (lf 8560081960708442816524) (lf 135804250415255) (lf 135804250415255)) (lf 16577650871)) (node (node (lf 1187977) (lf 116555346771992) (lf 1187977) (lf 1187977)) (node (lf 11806208975238779502624) (lf 8412697199984778100822) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 12913148743045081579550) (lf 972886377069330452) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3195163)) (node (node (lf 51129505521677) (lf 116558702215196) (lf 51129505521677) (lf 51129505521677)) (node (lf 1646665) (lf 747672307484491784) (lf 1646665) (lf 1646665)) (node (lf 135805726941383) (lf 8560172043696106668064) (lf 135805726941383) (lf 135805726941383)) (lf 3473755)) (node (node (lf 6912663591) (lf 1116987273641803820) (lf 6912663591) (lf 6912663591)) (node (lf 1695943) (lf 8191237149027105013768) (lf 1695943) (lf 1695943)) (lf 15906480301) (lf 1105944))) (node (node (node (lf 1400971) (lf 900805692213133336) (lf 1400971) (lf 1400971)) (node (lf 1080969475564880044) (lf 1080973869248757832) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 48934106505241) (lf 855766396733407252) (lf 48934106505241) (lf 48934106505241)) (lf 1007725)) (node (node (lf 83418980732527781374738436) (lf 125351439925272) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15235326147) (lf 1117012562409242714) (lf 15235326147) (lf 15235326147)) (node (lf 1810649) (lf 7231871356900223533078) (lf 1810649) (lf 1810649)) (lf 3522857)) (node (node (lf 6375612447) (lf 131951865233436) (lf 6375612447) (lf 6375612447)) (node (lf 128106595147973) (lf 7010438362724686807048) (lf 128106595147973) (lf 128106595147973)) (node (lf 7584161895) (lf 8560181054193896308774) (lf 7584161895) (lf 7584161895)) (lf 3391851)) (node (node (lf 162734700625928) (lf 8855401025763917086774) (lf 162734700625928) (lf 162734700625928)) (node (lf 1679505) (lf 693631310173995020) (lf 1679505) (lf 1679505)) (lf 62129856913457) (lf 11543863340))))) (node (node (node (node (node (lf 155659) (lf 12214255627) (lf 155659) (lf 155659)) (node (lf 11745468587) (lf 9150611981338590085174) (lf 11745468587) (lf 11745468587)) (node (lf 1080977173958426768) (lf 855760899175251980) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 16175194349)) (node (node (lf 81000833945388945089052676) (lf 1035913683047514136) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3691405331) (lf 136352864600136) (lf 3691405331) (lf 3691405331)) (node (lf 66526426767385) (lf 999881586956746772) (lf 66526426767385) (lf 66526426767385)) (lf 2105581)) (node (node (lf 47832447000599) (lf 15435874328) (lf 47832447000599) (lf 47832447000599)) (node (lf 15235375299) (lf 9150621013826612281444) (lf 15235375299) (lf 15235375299)) (node (lf 17248755873) (lf 7231916392896497319958) (lf 17248755873) (lf 17248755873)) (lf 3309867)) (node (node (lf 6375596055) (lf 7527136367765052981292) (lf 6375596055) (lf 6375596055)) (node (lf 119310502125705) (lf 8191029983444245594120) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584161893) (lf 7969885246033140170794) (lf 7584161893) (lf 7584161893)) (lf 3309935))) (node (node (node (lf 1335435) (lf 13422362635) (lf 1335435) (lf 1335435)) (node (lf 130303739125901) (lf 8043735284817523802176) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 7010456379322219577356) (lf 1744981) (lf 1744981)) (lf 1007735)) (node (node (lf 1187975) (lf 900825483422728216) (lf 1187975) (lf 1187975)) (node (lf 1581239) (lf 125358016593996) (lf 1581239) (lf 1581239)) (node (lf 52232909840411) (lf 855771894291628052) (lf 52232909840411) (lf 52232909840411)) (lf 3178761)) (node (node (lf 18143619768329) (lf 7379517370382741323804) (lf 18143619768329) (lf 18143619768329)) (node (lf 125908377247941) (lf 136355548954736) (lf 125908377247941) (lf 125908377247941)) (node (lf 13134604255219359170628) (lf 7231844337501482516506) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3506497)) (node (node (lf 10625612834976808796176) (lf 8043699245025388494892) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 981896882577490058) (lf 8560009900915381501960) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 136904835899593) (lf 7305793463174249873470) (lf 136904835899593) (lf 136904835899593)) (lf 3539321))) (node (node (node (lf 1155205) (lf 14362001419) (lf 1155205) (lf 1155205)) (node (lf 7449600047) (lf 136352327729216) (lf 7449600047) (lf 7449600047)) (node (lf 52232775720983) (lf 8560036924712169029644) (lf 52232775720983) (lf 52232775720983)) (lf 2023543)) (node (node (lf 2214731789) (lf 13422362648) (lf 2214731789) (lf 2214731789)) (node (lf 1432179319744348190) (lf 119860995244116) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 1810651) (lf 909823886718533652) (lf 1810651) (lf 1810651)) (lf 3178773)) (node (node (lf 14698127515) (lf 7822338307344378200092) (lf 14698127515) (lf 14698127515)) (node (lf 98531217821735768159698950) (lf 6124949611188743929864) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108203214782563847118798886) (lf 7305658338692754096160) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391829)) (node (node (lf 11476983971) (lf 8855419034664868462636) (lf 11476983971) (lf 11476983971)) (node (lf 15906480269) (lf 7969786148149640167432) (lf 15906480269) (lf 15906480269)) (node (lf 7584194661) (lf 8560199086184591867974) (lf 7584194661) (lf 7584194661)) (lf 105557411430411))) (node (node (node (lf 79174032212100) (lf 868363) (lf 79174032212100) (lf 79174032212100)) (node (lf 7583703085) (lf 981894677043822664) (lf 7583703085) (lf 7583703085)) (node (lf 9076798002144061571270) (lf 7969885229540465754124) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1693419988264583256)) (node (node (lf 1543675923) (lf 1026938369496236056) (lf 1543675923) (lf 1543675923)) (node (lf 106115691323553) (lf 125358687682646) (lf 106115691323553) (lf 106115691323553)) (node (lf 14967070879) (lf 999917870841004052) (lf 14967070879) (lf 14967070879)) (lf 3440925)) (node (node (lf 121506840682651) (lf 8855419025868775440412) (lf 121506840682651) (lf 121506840682651)) (node (lf 48933166964745) (lf 891787497707831304) (lf 48933166964745) (lf 48933166964745)) (node (lf 9076870068535266394278) (lf 8560262115688654241824) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3342687)) (node (node (lf 819750800901554310) (lf 7379562420672666271798) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714443) (lf 8191246156226359771144) (lf 16040714443) (lf 16040714443)) (lf 13503521126143398363182) (lf 1080949681536499740)))) (node (node (node (node (lf 548883) (lf 963875882433953856) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 12214681654) (lf 1417261) (lf 1417261)) (node (lf 5704933395) (lf 972854491231715340) (lf 5704933395) (lf 5704933395)) (lf 17248952559)) (node (node (lf 112711552966797) (lf 10469212184) (lf 112711552966797) (lf 112711552966797)) (node (lf 11437512784544503578662) (lf 8855392030659290234956) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311441764553) (lf 765696601867108372) (lf 119311441764553) (lf 119311441764553)) (lf 17249018097)) (node (node (lf 84023517546408279781031942) (lf 1117024657037197336) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 55530505183301) (lf 15301689444) (lf 55530505183301) (lf 55530505183301)) (node (lf 6913040483) (lf 8560081966206000955414) (lf 6913040483) (lf 6913040483)) (lf 3440941)) (node (node (lf 12819112095) (lf 8486367059599694495788) (lf 12819112095) (lf 12819112095)) (node (lf 15638143177) (lf 6272586614173472079880) (lf 15638143177) (lf 15638143177)) (node (lf 66528037642313) (lf 8560145030894435418160) (lf 66528037642313) (lf 66528037642313)) (lf 3441009))) (node (node (node (lf 1597603) (lf 13690830859) (lf 1597603) (lf 1597603)) (node (lf 15906218125) (lf 8855401031261475225664) (lf 15906218125) (lf 15906218125)) (node (lf 102762974708232082422267924) (lf 6125039685380314759180) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1007715)) (node (node (lf 1302667) (lf 1035933474257109016) (lf 1302667) (lf 1302667)) (node (lf 16644571318) (lf 1117004865827848268) (lf 16644571318) (lf 16644571318)) (node (lf 120410684874907) (lf 999887084514967572) (lf 120410684874907) (lf 120410684874907)) (lf 3326217)) (node (node (lf 48930482233365) (lf 7379562406379015110684) (lf 48930482233365) (lf 48930482233365)) (node (lf 7822338331541218279556) (lf 747672313188892680) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 130307497681093) (lf 7231889373497756303386) (lf 130307497681093) (lf 130307497681093)) (lf 3211591)) (node (node (lf 12953329823) (lf 9150503889449974857772) (lf 12953329823) (lf 12953329823)) (node (lf 12249124504285601153092) (lf 7305658325498614562824) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 1117020816129425608) (lf 8560181067388035842110) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391869))) (node (node (node (lf 73735) (lf 14630871130) (lf 73735) (lf 73735)) (node (lf 16040468655) (lf 8486421118188385828936) (lf 16040468655) (lf 16040468655)) (node (lf 103367511432038939215151126) (lf 7969759128750899150860) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 7986798679)) (node (node (lf 3288604689) (lf 112157300195352) (lf 3288604689) (lf 3288604689)) (node (lf 12819292335) (lf 8855473099850629562452) (lf 12819292335) (lf 12819292335)) (node (lf 1810645) (lf 972881979022753812) (lf 1810645) (lf 1810645)) (lf 3162391)) (node (node (lf 1286173) (lf 9150503880653881835548) (lf 1286173) (lf 1286173)) (node (lf 127008023060679) (lf 7305541231908302716936) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407277777063) (lf 7231916398394055458848) (lf 131407277777063) (lf 131407277777063)) (lf 3539285)) (node (node (lf 1876131) (lf 8855464070661142249516) (lf 1876131) (lf 1876131)) (node (lf 5302214727) (lf 7231979435594699227144) (lf 5302214727) (lf 5302214727)) (node (lf 7315693613) (lf 8781695123058330501190) (lf 7315693613) (lf 7315693613)) (lf 116557292929048))) (node (node (node (lf 109960827576454) (lf 16107044875) (lf 109960827576454) (lf 109960827576454)) (node (lf 7583703057) (lf 8486529204579442917448) (lf 7583703057) (lf 7583703057)) (node (lf 9076798002144061472918) (lf 8560262104693537964044) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 16712130777)) (node (node (lf 5570224147) (lf 1117010363385823256) (lf 5570224147) (lf 5570224147)) (node (lf 1153027620231053472) (lf 14362165334) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 1004422578034032798) (lf 6125039690877872898070) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3244321)) (node (node (lf 990879889489084556) (lf 8855473069064303984668) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57729259970569) (lf 1044909887320129544) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870067985174806694) (lf 7969786164642314584102) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424613)) (node (node (lf 3288653833) (lf 9150485880549023481910) (lf 3288653833) (lf 3288653833)) (node (lf 1695949) (lf 8560199052099731406856) (lf 1695949) (lf 1695949)) (lf 131957436235982) (lf 900814488306286603)))) (node (node (node (node (lf 1138821) (lf 954873077803057163) (lf 1138821) (lf 1138821)) (node (lf 11068532859376786292748) (lf 7822320312737077985344) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14295916739) (lf 6124994649384040972300) (lf 14295916739) (lf 14295916739)) (lf 16175177905)) (node (node (lf 7527046286980976582794) (lf 954857684640038936) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819292311) (lf 117661435084876) (lf 12819292311) (lf 12819292311)) (node (lf 136903762043081) (lf 891797393312530452) (lf 136903762043081) (lf 136903762043081)) (lf 2105537)) (node (node (lf 819742003734659206) (lf 7527046286976412385308) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 125907571876035) (lf 1080990361923174502) (lf 125907571876035) (lf 125907571876035)) (node (lf 15369789635) (lf 7969876227838769135638) (lf 15369789635) (lf 15369789635)) (lf 3424567)) (node (node (lf 14966579355) (lf 7822320301741961707564) (lf 14966579355) (lf 14966579355)) (node (lf 58829979623499) (lf 7969687068957837836296) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789404901) (lf 8560172052492199690288) (lf 132506789404901) (lf 132506789404901)) (lf 3473779))) (node (node (node (lf 1409359877) (lf 1117009264881107028) (lf 1409359877) (lf 1409359877)) (node (lf 3288719399) (lf 119859653066816) (lf 3288719399) (lf 3288719399)) (node (lf 121510599237829) (lf 7453205258689818394636) (lf 121510599237829) (lf 121510599237829)) (lf 111830139851395718072385586)) (node (node (lf 1433735) (lf 918844280247222296) (lf 1433735) (lf 1433735)) (node (lf 1392794) (lf 136353133035596) (lf 1392794) (lf 1392794)) (node (lf 990912328639266970) (lf 882796790993436692) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260685)) (node (node (lf 10330573011789929414664) (lf 105563585773596) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 8412670172896167501956) (lf 96765278027796) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906709733) (lf 7305793443383040573466) (lf 15906709733) (lf 15906709733)) (lf 3408201)) (node (node (lf 12953329809) (lf 8412670155297269645356) (lf 12953329809) (lf 12953329809)) (node (lf 15906480331) (lf 7231889363602151653384) (lf 15906480331) (lf 15906480331)) (node (lf 109412288176133265261609034) (lf 8560181070686570725444) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3506557))) (node (node (node (lf 1122439) (lf 15301959780) (lf 1122439) (lf 1122439)) (node (lf 12819226791) (lf 8486457146985404858440) (lf 12819226791) (lf 12819226791)) (node (lf 122610110881991) (lf 7453277316283856453644) (lf 122610110881991) (lf 122610110881991)) (lf 16712130743)) (node (node (lf 1187981) (lf 963886874261880856) (lf 1187981) (lf 1187981)) (node (lf 35738356162593) (lf 9150666041026793046100) (lf 35738356162593) (lf 35738356162593)) (node (lf 14832803997) (lf 999906875724562452) (lf 14832803997) (lf 14832803997)) (lf 3293463)) (node (node (lf 18143888187405) (lf 954848890023739420) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486466154191170060422) (lf 675614712372822024) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407143526599) (lf 8560145022098342395936) (lf 131407143526599) (lf 131407143526599)) (lf 3359067)) (node (node (lf 125355869618308) (lf 8855473077860397006892) (lf 125355869618308) (lf 125355869618308)) (node (lf 7449731143) (lf 7305793433487435923464) (lf 7449731143) (lf 7449731143)) (lf 16175177901) (lf 125351036649483))) (node (node (node (lf 614411) (lf 774704900767711256) (lf 614411) (lf 614411)) (node (lf 132503030833297) (lf 125357748158536) (lf 132503030833297) (lf 132503030833297)) (node (lf 66526426882133) (lf 747680004065902612) (lf 66526426882133) (lf 66526426882133)) (lf 1153058410315186392)) (node (node (lf 115459056910483) (lf 1117012562409111576) (lf 115459056910483) (lf 115459056910483)) (node (lf 13356277955) (lf 125358956118106) (lf 13356277955) (lf 13356277955)) (node (lf 2105567) (lf 7969714098252183502870) (lf 2105567) (lf 2105567)) (lf 3309863)) (node (node (lf 2214846491) (lf 1116978477548781596) (lf 2214846491) (lf 2214846491)) (node (lf 12101532535098123517960) (lf 6124994647185017716744) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 57731273498697) (lf 8191237165519779430438) (lf 57731273498697) (lf 57731273498697)) (lf 3359079)) (node (node (lf 162734700625958) (lf 9150539923744552026166) (lf 162734700625958) (lf 162734700625958)) (node (lf 1679561) (lf 8560289124092278980616) (lf 1679561) (lf 1679561)) (lf 1080995317645164718) (lf 1080958477629521964)))) (node (node (node (node (lf 1204359) (lf 1035937874518523976) (lf 1204359) (lf 1204359)) (node (lf 97318390292621) (lf 109964048269376) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 7453160222693544607756) (lf 14430134419) (lf 14430134419)) (lf 17248952497)) (node (node (lf 647185) (lf 1080958476085461016) (lf 647185) (lf 647185)) (node (lf 16577388695) (lf 119860458373196) (lf 16577388695) (lf 16577388695)) (node (lf 16711885001) (lf 1044919782924828692) (lf 16711885001) (lf 16711885001)) (lf 3318163)) (node (node (lf 7896026205551422750854) (lf 774704904928591900) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 125907840344261) (lf 136354877866086) (lf 125907840344261) (lf 125907840344261)) (node (lf 1035953273856082082) (lf 8560181045397803286550) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3350935)) (node (node (lf 1318945) (lf 9150485875051465343020) (lf 1318945) (lf 1318945)) (node (lf 120410282221763) (lf 6493974564656153624584) (lf 120410282221763) (lf 120410282221763)) (node (lf 132506789404873) (lf 8191327243009885143088) (lf 132506789404873) (lf 132506789404873)) (lf 3424633))) (node (node (node (lf 4630683653) (lf 1026938371845161046) (lf 4630683653) (lf 4630683653)) (node (lf 4228243499) (lf 1116998268758081600) (lf 4228243499) (lf 4228243499)) (node (lf 120960574963908) (lf 7231871351402665394188) (lf 120960574963908) (lf 120960574963908)) (lf 16510632146)) (node (node (lf 1695919) (lf 1035937872303685656) (lf 1695919) (lf 1695919)) (node (lf 4094009373) (lf 9150548947436481200212) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 1044926379994693652) (lf 6241869853) (lf 6241869853)) (lf 3244303)) (node (node (lf 85232590831888008332066826) (lf 8043681221830785957916) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 56630687899719) (lf 630578715964833800) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892455) (lf 7969903251635556663322) (lf 1892455) (lf 1892455)) (lf 3342667)) (node (node (lf 6644097059) (lf 116559775957036) (lf 6644097059) (lf 6644097059)) (node (lf 14832738501) (lf 7010555456314998652936) (lf 14832738501) (lf 14832738501)) (node (lf 7584194667) (lf 8781623064364780814404) (lf 7584194667) (lf 7584194667)) (lf 85770966892568))) (node (node (node (lf 1122313) (lf 15435874315) (lf 1122313) (lf 1122313)) (node (lf 1450033) (lf 8412679177889687191624) (lf 1450033) (lf 1450033)) (node (lf 122609976631495) (lf 7305793435686459179020) (lf 122609976631495) (lf 122609976631495)) (lf 1117028512710705334)) (node (node (lf 11879587985) (lf 1080980466318344216) (lf 11879587985) (lf 11879587985)) (node (lf 1441187619047604256) (lf 981902373625217110) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1576312102422429726) (lf 999907975236206612) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3277083)) (node (node (lf 33537050976269) (lf 8043744272225569259548) (lf 33537050976269) (lf 33537050976269)) (node (lf 48933166964805) (lf 765686706262409224) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805726941351) (lf 7969885240535582031904) (lf 135805726941351) (lf 135805726941351)) (lf 3490139)) (node (node (lf 88859811120685952352403462) (lf 11543593004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1827023) (lf 8560172030501967134728) (lf 1827023) (lf 1827023)) (lf 1080994217999302828) (lf 196619))) (node (node (node (lf 1663115) (lf 918820090991050776) (lf 1663115) (lf 1663115)) (node (lf 1080961229026328720) (lf 1117002666804592712) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 66526426882073) (lf 882787994900283412) (lf 66526426882073) (lf 66526426882073)) (lf 893021)) (node (node (lf 10182981044251920580612) (lf 1080989262411497496) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 13624729795) (lf 14630600794) (lf 13624729795) (lf 13624729795)) (node (lf 14832836769) (lf 7305658333195195957270) (lf 14832836769) (lf 14832836769)) (lf 3162411)) (node (node (lf 2080595991) (lf 136349911810076) (lf 2080595991) (lf 2080595991)) (node (lf 14564270279) (lf 7231799291609604079624) (lf 14564270279) (lf 14564270279)) (node (lf 8121032807) (lf 8191327237512327004198) (lf 8121032807) (lf 8121032807)) (lf 3441003)) (node (node (lf 1400875) (lf 117659958689846) (lf 1400875) (lf 1400875)) (node (lf 1974473) (lf 720652908340871180) (lf 1974473) (lf 1974473)) (lf 13577312605488510992432) (lf 900819990092513334))))) (node (node (node (node (node (lf 286731) (lf 12214951990) (lf 286731) (lf 286731)) (node (lf 11611234467) (lf 125356540198966) (lf 11611234467) (lf 11611234467)) (node (lf 1728595) (lf 882782497342128140) (lf 1728595) (lf 1728595)) (lf 141303419363561)) (node (node (lf 81000834017446539126980612) (lf 85769020735512) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1499191) (lf 7896161338824648720460) (lf 1499191) (lf 1499191)) (node (lf 12691900403601495359512) (lf 1044917583901540372) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 2105565)) (node (node (lf 84022336846697872777953286) (lf 131948912394264) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1613893) (lf 126459138850916) (lf 1613893) (lf 1613893)) (node (lf 2105505) (lf 7305703369191469744150) (lf 2105505) (lf 2105505)) (lf 3326251)) (node (node (lf 6375858207) (lf 7822284272944942678060) (lf 6375858207) (lf 6375858207)) (node (lf 15638012101) (lf 8559964864919107715080) (lf 15638012101) (lf 15638012101)) (node (lf 66527500738633) (lf 8560181056392919564330) (lf 66527500738633) (lf 66527500738633)) (lf 3342703))) (node (node (node (lf 1597579) (lf 13422911560) (lf 1597579) (lf 1597579)) (node (lf 11879686285) (lf 8855392024062220468288) (lf 11879686285) (lf 11879686285)) (node (lf 48933972254741) (lf 7231817308207136849932) (lf 48933972254741) (lf 48933972254741)) (lf 974947)) (node (node (lf 1302673) (lf 954868679756480536) (lf 1302673) (lf 1302673)) (node (lf 2039991) (lf 8855473095452583051340) (lf 2039991) (lf 2039991)) (node (lf 104576584816600607743361050) (lf 882793492458504212) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211529)) (node (node (lf 48930482233367) (lf 8855256896282189807644) (lf 48930482233367) (lf 48930482233367)) (node (lf 117111747289221) (lf 74775045242888) (lf 117111747289221) (lf 117111747289221)) (node (lf 13134604257418382426180) (lf 7305631313796454940698) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3522881)) (node (node (lf 10625612834976808763408) (lf 8412634126500250615852) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 981897982089117834) (lf 6494001586253917896712) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 136905372803273) (lf 7969876249829001691198) (lf 136905372803273) (lf 136905372803273)) (lf 3187075))) (node (node (node (lf 13221601413) (lf 14362435670) (lf 13221601413) (lf 13221601413)) (node (lf 11879702699) (lf 7822338331533634011208) (lf 11879702699) (lf 11879702699)) (node (lf 48934106488855) (lf 7231889365801174908940) (lf 48934106488855) (lf 48934106488855)) (lf 8121147495)) (node (node (lf 3288473613) (lf 954875276826345496) (lf 3288473613) (lf 3288473613)) (node (lf 12953575607) (lf 8855464092651374805076) (lf 12953575607) (lf 12953575607)) (node (lf 14832853205) (lf 972874282441244692) (lf 14832853205) (lf 14832853205)) (lf 3195157)) (node (node (lf 10671579283) (lf 8412634117704157593628) (lf 10671579283) (lf 10671579283)) (node (lf 118210990497987) (lf 6272523563778688778248) (lf 118210990497987) (lf 118210990497987)) (node (lf 128108608643271) (lf 8560036935707285307424) (lf 128108608643271) (lf 128108608643271)) (lf 3424597)) (node (node (lf 15235080355) (lf 9150566939844758159404) (lf 15235080355) (lf 15235080355)) (node (lf 130305886822541) (lf 8191147077034557440008) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194637) (lf 8191327255104513048646) (lf 7584194637) (lf 7584194637)) (lf 109960223064088))) (node (node (node (lf 900799099506311300) (lf 1138794) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 62126769446957) (lf 8855419050058031251528) (lf 62126769446957) (lf 62126769446957)) (node (lf 8191327264458147414166) (lf 8191246158425383026700) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 1693419988130267224)) (node (node (lf 1812111379) (lf 1035945568885194776) (lf 1812111379) (lf 1812111379)) (node (lf 12953460897) (lf 8855473100950141190230) (lf 12953460897) (lf 12953460897)) (node (lf 14967038159) (lf 1044953867785797652) (lf 14967038159) (lf 14967038159)) (lf 3490077)) (node (node (lf 121506572230797) (lf 9150566931048665137180) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259986953) (lf 909801896485748744) (lf 57729259986953) (lf 57729259986953)) (node (lf 8781695141208057757862) (lf 8560289137286418513952) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3514795)) (node (node (lf 1035923583015338118) (lf 105565330604086) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972615) (lf 8560181037701221892104) (lf 14966972615) (lf 14966972615)) (lf 13503516619794991923246) (lf 1116978478555529244)))) (node (node (node (node (lf 548899) (lf 12886007872) (lf 548899) (lf 548899)) (node (lf 33538393350187) (lf 9150666024534118629430) (lf 33538393350187) (lf 33538393350187)) (node (lf 6107619411) (lf 999876089398591500) (lf 6107619411) (lf 6107619411)) (lf 16175194289)) (node (node (lf 6346382602072256233604) (lf 864785690750451736) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11437512780695877238806) (lf 9150539935839179931724) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136903762043093) (lf 792718200033984532) (lf 136903762043093) (lf 136903762043093)) (lf 2105593)) (node (node (lf 100615985488019) (lf 16107044888) (lf 100615985488019) (lf 100615985488019)) (node (lf 55531042054213) (lf 9150666049822886068324) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181475939) (lf 8781442895090918227990) (lf 7181475939) (lf 7181475939)) (lf 3457325)) (node (node (lf 14966595743) (lf 864785693569187884) (lf 14966595743) (lf 14966595743)) (node (lf 15638012041) (lf 7231817306008113594376) (lf 15638012041) (lf 15638012041)) (node (lf 8121098345) (lf 7305793455477668479024) (lf 8121098345) (lf 8121098345)) (lf 3457393))) (node (node (node (lf 7158066364012550996100) (lf 13691347020) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1062946280693907596) (lf 117660629778496) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 102762974726246480931749908) (lf 7010483400919983849484) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 1007699)) (node (node (lf 1433739) (lf 105560230330392) (lf 1433739) (lf 1433739)) (node (lf 12819194011) (lf 13691076684) (lf 12819194011) (lf 12819194011)) (node (lf 999920078253867210) (lf 1044923081459761172) (lf 999920078253867210) (lf 999920078253867210)) (lf 3178765)) (node (node (lf 48929945329673) (lf 8486367050803601473564) (lf 48929945329673) (lf 48929945329673)) (node (lf 8412634141899923931268) (lf 792710508485935116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676963) (lf 7969759136447480545306) (lf 15906676963) (lf 15906676963)) (lf 3227975)) (node (node (lf 106113677893777) (lf 112161729380396) (lf 106113677893777) (lf 106113677893777)) (node (lf 100344827939107644646129676) (lf 7969741112153366380552) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1117024664621465800) (lf 8560262132181328658494) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 3416479))) (node (node (node (lf 188423) (lf 1080989263955099748) (lf 188423) (lf 188423)) (node (lf 11745452199) (lf 918844282260521032) (lf 11745452199) (lf 11745452199)) (node (lf 103367511405016791359471638) (lf 8191120057635816423436) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 7986798647)) (node (node (lf 9731940489) (lf 1080976068271767576) (lf 9731940489) (lf 9731940489)) (node (lf 12819292319) (lf 126458065109076) (lf 12819292319) (lf 12819292319)) (node (lf 1810637) (lf 1044939574134423572) (lf 1810637) (lf 1810637)) (lf 3211543)) (node (node (lf 18143888236565) (lf 112160655638556) (lf 18143888236565) (lf 18143888236565)) (node (lf 127008023109831) (lf 7453115184498247565320) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805324288199) (lf 7305703374689027883040) (lf 135805324288199) (lf 135805324288199)) (lf 3359063)) (node (node (lf 1417349) (lf 9150611975841031946284) (lf 1417349) (lf 1417349)) (node (lf 6375989323) (lf 7305766411889671651336) (lf 6375989323) (lf 6375989323)) (node (lf 7315497005) (lf 8560262138778398425162) (lf 7315497005) (lf 7315497005)) (lf 117656804573208))) (node (node (node (lf 106507) (lf 16644104312) (lf 106507) (lf 106507)) (node (lf 106114751783085) (lf 1026930673317609544) (lf 106114751783085) (lf 106114751783085)) (node (lf 9076798001593970114710) (lf 8781623033578455236620) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249018089)) (node (node (lf 10403111059) (lf 14362001432) (lf 10403111059) (lf 10403111059)) (node (lf 4765294659) (lf 9150666042126304673878) (lf 4765294659) (lf 4765294659)) (node (lf 1827037) (lf 6493974572352735019030) (lf 1827037) (lf 1827037)) (lf 3277089)) (node (node (lf 120956816408716) (lf 9150620974244193681436) (lf 120956816408716) (lf 120956816408716)) (node (lf 57730333745161) (lf 1071931485487005704) (lf 57730333745161) (lf 57730333745161)) (node (lf 1908841) (lf 8560081975002093977638) (lf 1908841) (lf 1908841)) (lf 3457381)) (node (node (lf 7046832167) (lf 109963377180726) (lf 7046832167) (lf 7046832167)) (node (lf 1695945) (lf 8191327221019652587528) (lf 1695945) (lf 1695945)) (lf 131957436235950) (lf 954857688062918700)))) (node (node (node (node (lf 1204357) (lf 963880280480464968) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307651596) (lf 7896107289032050409536) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14295916691) (lf 6272568601973985820684) (lf 14295916691) (lf 14295916691)) (lf 17248952553)) (node (node (lf 7527046286980775231620) (lf 963864884028997656) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16577454263) (lf 981896876067078220) (lf 16577454263) (lf 16577454263)) (node (lf 14564368585) (lf 909811792090447892) (lf 14564368585) (lf 14564368585)) (lf 3187075)) (node (node (lf 963857191810515078) (lf 7822194192156302082076) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 117111747289283) (lf 15435907174) (lf 117111747289283) (lf 117111747289283)) (node (lf 15369789603) (lf 8191237156723686408214) (lf 15369789603) (lf 15369789603)) (lf 3522871)) (node (node (lf 12819095703) (lf 8043681230626878980140) (lf 12819095703) (lf 12819095703)) (node (lf 99740291179273090748661770) (lf 8191047997842755108872) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835916005) (lf 8781532981377116962864) (lf 136904835916005) (lf 136904835916005)) (lf 3252619))) (node (node (node (lf 4630585349) (lf 14228185172) (lf 4630585349) (lf 4630585349)) (node (lf 4228259887) (lf 8855464081656258527296) (lf 4228259887) (lf 4228259887)) (node (lf 990910679573217476) (lf 7969714092754625363980) (lf 990910679573217476) (lf 990910679573217476)) (lf 2023651)) (node (node (lf 1695879) (lf 954873077803057176) (lf 1695879) (lf 1695879)) (node (lf 12752076954) (lf 8043744303011894837332) (lf 12752076954) (lf 12752076954)) (node (lf 1810525) (lf 891803990382395412) (lf 1810525) (lf 1810525)) (lf 3293453)) (node (node (lf 10330573015638421438472) (lf 7527172387765978988572) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1630279) (lf 1044931878828441648) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 7453367395972985421850) (lf 15638241477) (lf 15638241477)) (lf 3490121)) (node (node (lf 864779649745649808) (lf 954857686116761644) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 13758980237) (lf 7305676339897124077576) (lf 13758980237) (lf 13758980237)) (node (lf 109412288176133265261609002) (lf 8560199085085080240196) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3539325))) (node (node (node (lf 1237127) (lf 1080990363466727526) (lf 1237127) (lf 1237127)) (node (lf 16040452263) (lf 954873079279550536) (lf 16040452263) (lf 16040452263)) (node (lf 135804250415303) (lf 7969786150348663422988) (lf 135804250415303) (lf 135804250415303)) (lf 16577781975)) (node (node (lf 10805715081) (lf 981901273039798296) (lf 10805715081) (lf 10805715081)) (node (lf 1441187619047702576) (lf 131955623329876) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832738461) (lf 1044942872669356052) (lf 14832738461) (lf 14832738461)) (lf 3326231)) (node (node (lf 33537319477269) (lf 8855392004271011168284) (lf 33537319477269) (lf 33537319477269)) (node (lf 8486466157489772093574) (lf 693629111150739464) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407143526567) (lf 7305793446681575456800) (lf 131407143526567) (lf 131407143526567)) (lf 3391835)) (node (node (lf 1368103) (lf 126455380754476) (lf 1368103) (lf 1368103)) (node (lf 7449862223) (lf 7453367386077380771848) (lf 7449862223) (lf 7449862223)) (lf 15906676941) (lf 126452897726488))) (node (node (node (lf 1155211) (lf 819740897712504856) (lf 1155211) (lf 1155211)) (node (lf 132504104607889) (lf 9150620998433449492552) (lf 132504104607889) (lf 132504104607889)) (node (lf 48934106603545) (lf 765694402843820052) (lf 48934106603545) (lf 48934106603545)) (lf 1007723)) (node (node (lf 46731190542357) (lf 14630469656) (lf 46731190542357) (lf 46731190542357)) (node (lf 13624713411) (lf 126458467762266) (lf 13624713411) (lf 13624713411)) (node (lf 1826977) (lf 8560009908611962896406) (lf 1826977) (lf 1826977)) (lf 3408169)) (node (node (lf 2214846487) (lf 10469851164) (lf 2214846487) (lf 2214846487)) (node (lf 13490512069) (lf 6272568599774962565128) (lf 13490512069) (lf 13490512069)) (node (lf 7047274597) (lf 8560172046994641551398) (lf 7047274597) (lf 7047274597)) (lf 3424615)) (node (node (lf 162734700544008) (lf 116560447045686) (lf 162734700544008) (lf 162734700544008)) (node (lf 16174915785) (lf 8781695088973470040072) (lf 16174915785) (lf 16174915785)) (lf 131407076245678) (lf 1116987274648551468)))) (node (node (node (node (lf 1335431) (lf 1080973870792310856) (lf 1335431) (lf 1335431)) (node (lf 130304007577771) (lf 9150503900445091135552) (lf 130304007577771) (lf 130304007577771)) (node (lf 14698569923) (lf 7969669056758351577100) (lf 14698569923) (lf 14698569923)) (lf 9445818464107210014896)) (node (node (lf 647199) (lf 1116987273641295896) (lf 647199) (lf 647199)) (node (lf 105015642742935) (lf 1026932872340865100) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117012018962530504) (lf 1071941381091704852) (lf 1117012018962530504) (lf 1117012018962530504)) (lf 3482023)) (node (node (lf 18143619768341) (lf 8855211860285916020764) (lf 18143619768341) (lf 18143619768341)) (node (lf 125908377215173) (lf 1117024657037197418) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 8560262110191096102934) (lf 1876069) (lf 1876069)) (lf 3408193)) (node (node (lf 35736342732825) (lf 109962706092076) (lf 35736342732825) (lf 35736342732825)) (node (lf 8043708269824413548682) (lf 7231844327605877866504) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 136904835915977) (lf 8560262124484747264048) (lf 136904835915977) (lf 136904835915977)) (lf 3449251))) (node (node (node (lf 9463472261) (lf 1080981567373705302) (lf 9463472261) (lf 9463472261)) (node (lf 7449468971) (lf 12885770304) (lf 7449468971) (lf 7449468971)) (node (lf 120960776315076) (lf 7453232280287582666764) (lf 120960776315076) (lf 120960776315076)) (lf 991349)) (node (node (lf 7600842271574581133446) (lf 109958276907032) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1564735) (lf 117661971955796) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 792726996127137812) (lf 6241820749) (lf 6241820749)) (lf 3260687)) (node (node (lf 10404368998033136959498) (lf 8486403079600620503068) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 98530627489893313900199942) (lf 5534653800828964536328) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61029942616135) (lf 8560262112390119358490) (lf 61029942616135) (lf 61029942616135)) (lf 3457357)) (node (node (lf 1368227) (lf 963864885371519020) (lf 1368227) (lf 1368227)) (node (lf 15906480325) (lf 7231916385199915925512) (lf 15906480325) (lf 15906480325)) (node (lf 7315742821) (lf 8560289157077627813956) (lf 7315742821) (lf 7315742821)) (lf 94560952975371))) (node (node (node (lf 4899086345) (lf 131950455947370) (lf 4899086345) (lf 4899086345)) (node (lf 4362477615) (lf 963880278534307912) (lf 4362477615) (lf 4362477615)) (node (lf 118211661586583) (lf 7453367388276404027404) (lf 118211661586583) (lf 118211661586583)) (lf 2039929)) (node (node (lf 1319057) (lf 1117009263874179096) (lf 1319057) (lf 1319057)) (node (lf 1441187618913386528) (lf 9150566962934502342742) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1576312102153994270) (lf 1044943972181000212) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3293467)) (node (node (lf 85837127663781805736280084) (lf 9150548916650155622428) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 57729259987013) (lf 792708304429285384) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143297191) (lf 8560181050895361425440) (lf 131407143297191) (lf 131407143297191)) (lf 3162463)) (node (node (lf 127005338427555) (lf 9150666019036560490540) (lf 127005338427555) (lf 127005338427555)) (node (lf 1958095) (lf 8781532959386884407304) (lf 1958095) (lf 1958095)) (lf 1957999) (lf 1138712))) (node (node (node (lf 1155085) (lf 954848888546885656) (lf 1155085) (lf 1155085)) (node (lf 8855301943827497320592) (lf 13422641224) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 66526426865737) (lf 891795194289242132) (lf 66526426865737) (lf 66526426865737)) (lf 892989)) (node (node (lf 10182981046450943836164) (lf 1117018059967332376) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 14161600707) (lf 131956025983066) (lf 14161600707) (lf 14161600707)) (node (lf 1810593) (lf 7969741119849947774998) (lf 1810593) (lf 1810593)) (lf 3195179)) (node (node (lf 4228112411) (lf 8855256905078282829868) (lf 4228112411) (lf 4228112411)) (node (lf 15638012103) (lf 7305586267904576503816) (lf 15638012103) (lf 15638012103)) (node (lf 7047274569) (lf 8560262118987189125158) (lf 7047274569) (lf 7047274569)) (lf 3457387)) (node (node (lf 10994466657705893576714) (lf 981884781439172662) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1646737) (lf 747674506507747340) (lf 1646737) (lf 1646737)) (lf 1657386792662171696) (lf 1080963975187660854))))))
set_option maxRecDepth 524288 in
private def p26011 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ca437d46d98e521b623aec7670eb91d2e3b3874a8e831d9c3a047378ece1cda373c7670dcd1dfe3c8877e8e7f1e4439f476f8f221dba3bcc7b90ef11dd63dc87748e3b1c743c347658e3a1d923a9c71d0ea51d8e3b187848ec31e0c3b046ef8f061bba34cc7a90d311a0e3db86828f631ed434147ad8f5a1a0a3d5c7ab0d051e563d986828d371ec434146358f2a18d2008c69b00211a6634c80109dcf05fc11e82c09cb703a40278e5a9dc305d47704ec187b63b02743c0591d0d3b9626a848e9c7b01ec71e4e3b80f638ea71fc68d1c7d0e7e03e839e812f01dc04b409380ee024a0f2c05903c90e8603e83a0874b01f41d241e980b207a20f3c05903cd07ae02c81ea841701ec105435380b60d4a08ac0570229046e02b811a823b015c08e409180ee0242047c077011d025603b80948233015c08c411780ae045a034c05500d1378e03c8de2829701e40a5435580b60d521abc05b06ad0d4602d83509c8319447204e1785fa385a705c0411c153b8e06d8e0e9dc301c4073814f02753b7e1e084048e1f1e443874edd85d61a2c2eb81d49db71a546f54ed980ae062c08a4e93892a194c33a420380e605fc101813a8e0705fc02882891d251b7629b832e89fb13f4282868a86b3016c1ac420384061c0c36e4ed781be101238dc7630e351cf638e873c9dab039408f81069da701e40ca8e6e9da3062c05f4ecf837e075235fc055008201a2050c6bf014139ce01f80551ce5384e0208e129c5701047154ea981c20f6c05f4e6f81c21b461ee80be810f39bc04346bd809a028402686bd0f2e1b4475481069d9b01cc7384ecb8e561a92764c7930e521c9c16f472d8db61cb2763ce290ad93b161ef85f29d8711042764ec180b20dfc2a983569d7f0ea4202439985e60e6275ec0e11d751ce639687a90e713aee03d8247017d0e8e03e83a29d73018447b4eb784ea02fa730c6e9034d1cbe0508e6102111ae605086b90d7a1e9c3cb86a50e5e018c001833e874f01f41d34eb580b2092405f4eaf82fe01c475742c385a60b0a759c0e1017d3ac61ee84ec9d5f03a41448e709d5b02ac1404eab8066021a361c6c301410e662d983989d530a1c0f24ea784c2290a752c6b901413a8e25284dc9d43013401b836d00c53a7e30d827c9d3b083413c47058ec61c1274dc60b1c111cce38e87329d330f041964e6f9cde028235dc6bb01413a5e01a804d0192053c03186a701f13a560df8e5c9d2703a40834e5180b239420ffc07303fd3a460fa86f90f413a3e15c826105bd1c0e3c187029d1b1c143b186b69d17186c1404e898f3a1c82743c24903c93a163318e838d061e6c3d787ac8df31e4437c46658c7e102c24184b90cc91a86350874a9ca3092472847578f5e1d5a740c37f080939fe13582d68f3b1e7c3ce46c18d8202823a2c7af0e8939f60d982ec9cf715cc6fb46c78052005c0ea46a78d8e1ea435340658082019273cc3df017d019602a80649cab015c0cb8e548dfb1e9c37e4e7789e211aa036c05501b60e0403646f18f2e1bc2032c0db00c939d637686a98f2e1aa2739c0cf00c939c602780a11cc20432358c7a90d611bfe3d486fe9cdf1ae43d386ae9cdb1af40504e6b8f2e1cba734c2f308920d12707c0411c1d399e03e83d9017d399673080a09cbf397c0504e638f2e1b42730c6d10f2e1af272fc6bf1c46041a366c7a70d99397612a80590526079272dc17d020d1b6e3d486da8e571e9c39546f3814e09e234bc0a10d721a5c37481a28da71b4c3c186f29cb31b343d386a49caf1bac37ac7a90d8d1a7634e86f48ef71ebc3bd4e55852a0452729c05904aa39460df81e480d70154035478f8bfa1a7e34f878e80cf010c033431b86361c5e26984368d471a8c38b4e4f838e18f2726c59f0ce91996215874b0cca1a8635087a29c831a347204e4b84d62732724c1c1008a0752247c411091e10e2723c4111c8b135421c47558c7e1992264c4c90d151b9637287478f3e1d1a370c7550f721b823a1c7431c871ee43aa4e418b3619d271fc5a70ce91d3e3dc874e84ef09dc13980be8c07180c345408b89ae022c0d8816c9c7b0724129820a889b04142264e3b849e082a71cc4991c6f1a3c33a4e358c8611cc20484289c67005c015832c9c63070415a4e2f85660ad4716c07b038209441054e2b80aa03640324e2980fa0f8417e83a69c4f1a3c34885b08e331e9c38c4e258e62388e3c186d29c430d4c2a7c5470a9e18f270fc0b1016e00ba70ec6410a52386e341876d0f3e1ec270cc1c30c79385e02d83e106a1385631b863b08d1384e06b8e1180aa01923afc7a70ebd383e02a838f00d138362ed868a9c17015406c80689c130374173828088db09342fa446788da18e42334e078a0e13fc3454e0589ea380e277868a9bff01f417b8dfe9c030f6c02d837705ea0d4a1c4c05507b60e041a9406780aa036c1c480669bff0ecc1ec839e9bfb1a0c16b87ad0f5e1c7a6fdc1d3039a00ba6fcc4d70d1537de31f86630a4637d63cd876b8f5e1daa6f9c6790976173c6f8c2131bdf1a0c38787910f6537b62ed8deb899e1a2a6f4c67909760e542534de787de0ffc05f4de58c7e192423e86649bc703cc0a54de18c7618e42b4856304ae07926efc63f0c9619926eec415082e00ba6edc5c91bb3099c3004dd784ce17241094dd583b607d2330c63f0cc1) (q (ReplayFast.packedGroup 6 0xbd41bd4fad81ba0b9c13c4fab87a20bcc2a183449f1b150c1a14f5f81d21cba77ec075079e1ca2765cdff09f612c2714c61b05ce09ea687c2470415342630d83db0809340e2c08529199737d433142d985720b62230c41b08c20c0431e429180ae0a42662c4191ebd32fe2688cb589163d82644c50f0a4d31660248ef4982b3e9c05f8079056903e607c82ac97b70ae41338dfc979717f45e1c69f0f4103e67c6818d036e124c15a8163028a050c76c82d1017a08c412a824b04b203e45d9c4f708cd1ede765833e8d53048c5c0462b981a04a45fc40f99db21a3c0db84d10d16194c2498675029a110427b861706fe11a42028e2908220ea42ed83bf0d7e03e431586a9167a2d745b78b6716b62d8c063821100761eda354cbc30d522cfc5bb8b7517122ecc5c04bc396a22ebc5f98bb917d62ece063803904221ede2d987b68d53039409186a9084e2d2c5ef8bdb018e0f5c0c2806f0e5d1aa64538261112918ae5bc8bb317962d7c5e28bc3177e16cc091842711b503e631586a901f2340c6878d0b1a1234142d98efc81f300d4072812101f21b1436486cd0d66042404d8185010a3162354cc79198a33046658cc7197e0dac2d98129117d18ae3158c150d52310e0f68bfe8d53032c01980850d661aa46218c7783da32e2621c0cb0252018c0f6836b196930565fc8c771906322463e8c8104220dac2d9899a8c5718ac01a80cb01ca048407c86c50d921b343598109010a07b40c28c428c5700d4065862b010a1acc3548c1519f707b467f4c15806a032c097806303da0dac67d462b83da3052148c05b08cd0a2e145862b05213a3610880831d1a07fa09dc17d01d204ea7d4c24b05a13e9e03d8251017d3e966ff8c0a9f47132c0b746a786d6109c35380629f4303940748bfa8d4f1a9c07d4f9f878a3e02397c04f0e5d3e76024802e9f3714647ccc6590c793e1e22a83e706ad39961f08f86850705dc732810a81a7034c049427b850602a413d4f9789ae02340b84f958a1a148a7c9c4cd0d153e4626684369f1f1064258431b88260c6a7c6c18d1f1709441684f8989323dda7c3c2fd06a53e163b6877c866b1a34345432b8656006c19a4f838d3e18027c0c0d501253dfe17b832c9efb1d2c3d84f7b8d1e1a2a7bcc6370ce93dde263841308713d3e2df8f4e9eeb051415a4f738e8a1dac290863108513dc62d1853a9edf05140b74f6d8cb611ba7b5c31f1ed3104421d4f67863e10fa7b2c7950efe16e27b1c63b0a76012417c832c9ec3104421c47098ef21c227afc14509611d1e3a3842a9ebb1a4c3454f5b860e148228bc5170a2a00ba7acc413095d3ade1388eb69e8712e47a14e899d120b627abc1b1035602fa7aac267042d3a0e74186609ea7126c71f4f518382082a7a7c07500e63d1a7a6c19d05d93d2e3ce87549e930f7420180be9e8f143c2dc4f458d2a1a2a7a1c40b094d0de617a837906a13d0602380909e7f06240d884a89e7b063c06f86d09c4b013c224879f1c4a043279dc039009e031479d87910d9a1aba79dc15501053ce611b82d505813cde11b82d50d821c6c1604f3589a205c2799c03706c20d04765cecb00c5363e7998d9906d6363a799c36106ca3642798c24d0c1e0f7c2f84f2f8bb60f22254c4a91bc53cb60c881149e57060c14481069e53106426284e1095d1ede11d81bb0f6d3c9e13e8f25817a10122adc5010d1515562aa855b0c793c8e28e863c9e4313543454f1f86020bfc31e4f1d85f60cb277ec36b1df93c6e1ed83529e330ba43454f1785c2092c74540d981b2383a745c0e11d150dee1bd83529e2b18643454e559caa3c4e00b8e109e230934305827c9da3015c7684f0f817206da35ac0830d6a1bbc0d14f0d8c3a18543454f0b8c1e0a02784c0dd080a18547034f078ba61a2a782c4d30d153c0e16580be9e03092c0cd8e6e9dff174c6fc4efd884e295a77dc04906593be60d180851def1ac43754ef585f60cc2779c4bf0d051ed635486c91cc61ed40314eef819a055401c8eee9de3134c21c4eef84221eda776c3db06a1185e30b86110d153bae116868a9dd300b41974ed59c320752757c1090d9a1b12755c44902193aa616982d09d4b01047084e9787b60d62734c7270d0538862e287669baf14dc19847b981aa0f0404947b781063a3410047b581f611cc08447b389a205ba17dc2fb05f218f21e3c045045a0f1c049420382a6080a3d7c45907060d5a3d6c1251cb5080e07382028d7b016435e408780de021a3d4c05b1c41080e11e8202873301d41cc47a784823aba3cfc3cf1cd11e5e0738e968f2305dc76a478780b63aa23c2c06f1d55018e02680628b7319dc2dc45b78cee16da2dac6770b69149632085248a4f1904293413b80e204ea100c073040104f6038813c827f01c409f434180a60d02041c06f01050e5e03a8396867f014c19f434580a60d121a1c0530685077602881dc821b013c0864109809e0422085c04f0215041e0278106810b01bc042442d8c8610b2218c643086110be321842e8857190c21546638c7e198a253c679094d199e31f86668853190c21447838572375a294c6410a51148632085208a47190429147778f3e1dda38ac79f0e291db63cf876c8ecf1ebc3d6470b8f5e1c2a371c7af0dc500463cb80108d931e5c36447298f4e3a92393c7290e4d1c4639487108df7) (ReplayFast.packedGroup 6 0x412c13f835b016e029402c8d77080a13ec0f68f0d1b29339678c8f1519c936666cc86c2a09709fc824c35b09f641223d1c7a306e1412681c855a9baf32d43e74d998eca137a13fc27f06b6008400984cf099a0cb46eb8d989dbb19243aa4dd780b601546eb8b6506d633426ebc36506ba2d8a6ccc05b00aa2da466d836119a5163624287ce84ff015c2c6827f06ca320c357827f089213646eb427f8d5e1364148805b00b2015c13f8d79209233f213fc05b00ae31fc357827f09b20a4402d8edd1b32412622288429b0b08446c24edd83da163635784d900b6015c02a858d17c62e0c2248dd78522210a2c6c6af09b209fc148835b1dba375c82490390b1a110c3458f450d2240922c6c05b00ae01545bf8be70d16111434786910b19412602d8055208a0da61b1836917a93b7630b84d905220d6c05b80a500b6015c02a8013003e10148258bc116fe1114824868b0a12176c76e880ca097136414884431085412634a90249b9311143e7427f8d5e09fc17480b5014a3c34140458d907e16344204db59b9236c41b78db49b930dac1b68dc89e130d841b383651b7509fe26c835b0a121a2c05b80b5014a0b9c7848f0d0bb609fa81cc0b7014a0efc81c84049017202c1338832a08f133c196504580b60154816cbe706ba2f7280bc35d17813e260098f811dbf17543454dd780b601545e48bc106c62f126d4c12702ee069a406c83f101a099c3f84ce5816a02941404ce18042004c19885d7065933566d48f171b2532b620287c78bae16c2357c05500b61abc5b28cdd00ae31fc1ad80b7014a335427884ef09ee336c094836b19a233943e7847908e61f643e68f89195a1f1c02d8c9519c232a2672c05500b62d9402b8c7f09e2336c09484f7195213bc0108013196a13841968cad07823254670c169208e302266ac05500b62d9466e8cdf06de13c466d46afa08a0d9c1b286af19ce13c467446af86b641141b08365205a1abc05b80b309e2334c6eb8cbb9eee13b2656c0b70166029400e814b1e6a1f1e30b8ede8d5f40b402c80570096339465d8c8519aa140c27d8501195a405c3e383bf07661abc64d8b8b095e10cc6eb47c7816e02940108013080a0cbc2ca87c68d5f03a40bb80c907520ecc1e08ce1181e0f340a886aea05b32d48168dd719a940b665a84e100ae008400984f509e213dc6698c83195640b4196812507822e2c60681691932411e0a887bca08b411402a8b6b00aa411c1b1835d16da2d8c1ad8cb51bad411e02a9046a08b01545b5805500ae2d5427b8b59208a411e2788b68a08b049c22387ce8e631cc47358e231cda001408450438a1e16fc29150418c7618dc23547a38e6e1e8a80ec0b5014a184c2d885d904f9183632b901c8ad7183434545678ad618dc2b3503f89a63d826ebc0210026375a81ec1210fb51abe0378033010a1acc3578e630e5207640834d27895e052a614cc291a4e054c6194c2982aa053c614503b80b6015c6798121195140e601080130ba61744197503789aa10f2819c0b7004240ca7afc17d1ebd2e2e059801d1bf2052a5a1cb4116b22cf40a88b5696832d045a1815317152d060aa814f168140d6299832ea067174c1d050318ba214ea817c5cd0a5140b601080130a660cc2815c5d90d1540a62048428a04f09ac16f47ff8ffe076c42b4f3385de3cca812c80d04d620fa811c05b00aa2fcc2a18be2a0432de40918b5ea03f016402b8055203e2dd40978c74a03f016402a812902462d6a80ec05b00ae1044235501b8be615aa80cc1dd0da6043280bc121024a32b25cdcb9b03de2e72785c0b5014a3c2a6a0c1f103e6350280ac21b04f1404e6648b5f03e232ca3e3c7d70f8e0cf43e750118a2615a279cc1791e71098e01f8262a01f0fa41a9500d8aa63eba805cd5103da351a804c1c5043e38ea1dcc3b905ee0e7a803ce4f03c94016252813ea007061c12282c49d1b08cc7464fd382fa03a4086471d85c60ac2383c3050c79178e11d81dc84db060c0864263819e01a2100c0750b6606ec13182010e0e1bfc38e86bb04da178a131c26504c63f4c2f14e899d12199a800c77f0eb53ffe08b82a29ffb01640f38025017d3fee3cd876b0a411b8637081609ff310447fbc65b0c793a5e74b83909feb10541974ff3861e3fc628785209fdf1a1473e43b1857a0ec27f6c68902d53f7e2898fde9eff14ec0248f7e8763173c04087950e7e0ec27f5c65b08c93fa62f085110b690c8e2ed808d045d0c5618a8323005d3f9e2e682b904c208620fac7730df607d27f2c76d0f193f8e0ae8e1c9fc3130407b8fc69fbf166429d4fdd8e9610a27edc5d10d153f6624b84369faf01dc03c84d502dd32d62668cb49fab17947e9c7630d813f467a5869a9f073f347c187a09f9f143c2914fcd8b1e198a7e5c07700f213440d9816c9f9331c45fc815118e53f1e204847708553eee1ca85b89a4701dc03c816e8f1f1e3c3ca4ca58f2a1dbc2904c2f845e02bc05182808bff1e5434f85fe984b30947dd8ca502a630ba612cc251a453f16114827c8d471a8c3d24fc38d4210aa7e0c69f0f291d1e3a3869a9f7f3df42144fbd8ed61d9c3168522984b32440aa8c249f77053c0a88c04986f054c61b4fb9849e07140f34fb79d4239640834fb584923eba0e4c1c90c793ece31e81c905693ec603982330d813ebe0df81e686f7))) (q (q (ReplayFast.packedGroup 6 0x154008803b06b602cc052811f17460b045ec835f17e209fc0db850709fe13dc21f829117de1124418830b061e20a441e86c58bae37e213fc27f1c0d0b0602a803b023e0b045d146b78c720a8a34ccea9034d0ee681c80b7014a0f0420286910ab61a2a1b6c4490f9d059e0c28449021100460b382c100210c260108013076637fc7bb832c85830d6c100d0391c0d059e008816700b608042818db48403059c008820100b60d6c05b80b5014a007c2818d8f09fe13dc21f82911c0e413c30884050bae176c105827f101a0b043f987ef061e11cc6d842c180b6202c2398d8518c909fe1558cac8403381c05a82010a060d6c02d90391b6900460b3803b00b609fc1dc8d4f00220b0411583090d320db46af469980b60d6c1b786151ab90db60528013012213446724309858208ac02d836d1abe0f0c67242c180b602d40528013011e024c26b836d1abe3394309827c8023016c81d80351866030c00882c10d66020c106805b00ae33cc02c8d45016a029413c82a505c21f041448d528583016c02b8cf301ca01646a2903b1cc63cac0f88d531e2e357a008c05b1866015c67980e500b2351481d8035016a029461483091aa6060c12082891e561b5438d82c105a609e4106821b00223522184c0b5014a016c17082af1a923a74008c05900b635140dd823b018601bc1ad804b0042004c0ff87010e0a004435b878503e20ea41848d5f0dba355a1dcc16704fe016c02c81ed1a890db61b683c11aad09fe13f817700ae016c0bd8d1b02ce00ec095835b1c0a13bc1dc904f02e21ef213fc16700761a6437686c504fe04ac064803500b60d6c02c80570fa633f407287b50c2a35e23e9c27f02560d6c05b80a503da18543de87d309a210143488f888fa702d4052805b1f2e0fe41e0827d1b1d185627d86148d8b059c01d812b1e6a0ee43de469982ce00ec09580c903460ee6059814d003a016c01d816704fe30a40a584c502aa04ac1ad83b9207231741b5836d18ca334463443b980ae016c60d8e050d16319c2808c650522372213fc14f029a04ac02d835b0166029402b801d0026024426783c1076e0f1413f814b1e520ee46898e050c2a36cc6e48db08773029400980910782133c047835b0c2a10fc3e6830f03a21f4a13fc05b06b634d430a836b1a75059e02d805500760d6c02b8b7f01ca09fc0b38be307722e8408f81770212398c37684fb0d8a031434c46c589f6015402d805716fe05dc08f81a302aa1a6630a8b4c810b055404244f980e606ec34c4085818a02121dcc05500b6059c2818be282cf015402d835b0042004c2388167084a109c23f8bd5065a0ee436284cf09f11b1602a805b00ae2dfc09184710166007465b87cf1722119c270814a89f3338434584f90d1e0a4442043b986b6059c21280210026016c02a842717aa0cb4670805716fe048c26b83b902e211c434586c509b20a443e746c580b601545f243b986b600840098e9882cf015402d805716fe048c23880b3003a38243628b4d07722e440a581670f9a3d843e743b980aa016c02b8b7f024638243628b4d08e2039405b80a5002605f408486cf0db62eb4048808f0bb632dc1e18eaf106210fc1dc8be1200a1a2c5f2c4f917c93abe2ed805b00ae119c27c868a996f015402d805716fe048c5d0814f0f792eb602a805b00ae2dfc09184710f9a391c3e746c580aa016c02b8b7f01ca1b145c8817d1d5e32da362c03900aa016c02b8b7f01ca01645d680b5016600740a5814d01f61b1436486cd0d663cac0848bcf013605dc157808317422edc10682111f5a2f02704c47100b6015c7bb883109c2119a65bc03902a603ea2adc02100261334823440d82aa3be213fc05500b6015c5bf803b04fe2e8408f87da84ff015402d805716fe13dc2818be5088a2f8a01dc40d209609fc02d80550076156c2818ba08ab701542ad8503173d1abe29a85b08ab70154281835f174a19cc28084fb06b63f12100c6131c11021e0378235018e1b0a01dccb7081a412c13f86af06b6016c02a84fb0ab62f541008be700b601545ea8615169a00ec062817b0a02185c043868a8c2b140430a420180b601541ad850104022d3430ad04f0d150806280817b06b6031401d868b016a016c02a804b003e021c30a85d50c0a40cc5e0820b17d22f8411a8bb707ae15041004087816e02d4052805b00aa012c00f84050752176c1da820b17c22edc1e7823b010e084413e8bc0a09f1a1405b80a5078a3e24202455b84fe412c20684fb0ab60d6c02a8b6306be2db48278cac8ab7156c13f504f80aa19cc5b6504d8c1217d23e3c35b00ae01545be835f0f8e2e1a65bc40d209609fc1ad805b00b201545d68bab06be2ec43e3c4fb0a0219cc7e2440d80b6016420687c7196d3f16656868a8f8f09fc3e38f158a0213ec34547c78f8e0db42068f15016a029402d81ed1b3618547e24f1584fe0d6c668c673195b02dc052861119591f1e02d904b081a3342216c7a10ccd103613f85011e2a0fe4267836706c2412c216868b04fe0d8482583670a0610340928d5b0ce63c541fc835b0f8d10b61ad80571a3219cc3e3868a881b1abc13f904b06c20d9c826844907a61f3c0c284710926122c3ec87cd0cce1e6c3a2842d081a102c08484db0eca1b5a826c05718f93c5678a827f06b602dc052840509f6185a78ac36706c2) (ReplayFast.packedGroup 6 0x1db43e042c7858e0aca54fca9f0b9a172c4d44a9f9396173c54f49a78b8617044d343af81021ec43a083ae812301140484f098b8216fc5514ef98e9610c2777c649145d3afe182851c99630afc16b4c9f993e32c40a88c129d5f0f641d04ea99efa10c274fc6570ac50f8617e83e107413a7616782b09d370ac40c9814a9d3319dc28785bf1d1b386c2914e43921211ec53e4e3b8cae15b2712cddd0871382605d82d09baf00444114d4f8b8a353a6e4c5bf1e8d36d632b84648f57124c32984648c6310bc311c74b0ee1188631886210c4616e480084a68c631eac6898e430c6136ce18282f70a75361631d863708c935d618e8fde9abf0644077814a9aaf11d47e84d538b0217f26a7c5811a9b1d9c6a4c79b0ccd35163a5842e9a8700bc6a0c41d0c791d0e2058f430e8610a269dc41d02223db269acf730f35199607b86649a53062405f4283809e0a0a689c6771ec922b6454833d115934267c2852299fb16f45874cf3861e340a678c30f17853396123828099c31e6c3304cd580221f82372c6e502bd32de3208cb699a3160c61b4cc584a6187a65bc6770b7e143c7b246b5963e171458543b189860ec22b9c0c50d69012e2b9804a89eb031427a4cad81ae1afa063c0c71d1932266a0900a98d3061471242c5847a0b12633c2331ddd1f062df87c0889f1924227416583120592043c051010d31767848db4830306048024c378b7e3fca619c3d51f1930ae0708d08983f038474f4c1b847a07fa1ccc3cd07311e7e029879e8f2f04ac3cb4be5899a3f625c8c4cb1721021601c808497ab093474d4bc38b7e32225d9c5bd1fd12eb62658cc4975703bc79644a9832a12a2112c3bb044a2e3c04980190036082c05e83a08c6318c42534b91828a12ca5c7c0a90156082c01683a097171a846f24b81837e0792406c48d086d202e24b87f388263e423f7c5770b9a3e523ebc24903d51ede3b586f68d731ae400080090f6d1f4e0df81e88c6718cc21447cd8c022f0c33340f985c603e23e5c2e70771025606a80948bc706ec2f147c78e8a10aa3e0c31119111ef63de87c10b8e171454f47c18f7a2c242e58aaa8f7b16f42e085bf1541113e23a8409089d1eee43f887b08fe222a10ec21d186e34a23dac4cd08711936326864916391e4632d865906a91e1653c85e114fd1d9632c85130ac51c062c7857b14ed1bd62c8858f14e51b762b885830b0229da34ccfe50bf918560e081d48bdf018448845ed898a104c258458d8a3600ba2adc2f51dd9152e2a5900e89f3071471d440d84463c520b2c165098a052a1dcc0dd036e09e4140836d89a20a863488ede823b159c2b182a10cae0472196c5ed017a17ba100c24903cd059e2e585208097191c2868ffb0cc500ee2e58df68023059c025801100760d6c02b832d06ca0d8468a83b9183e080467a815502560db2100c35b065a0d9402b836104023452196c05700aa0d6c5c1835d16fa40e42ad8e0505222e14221832d1ef62102196c05700aa16345c1430989ae05c20b3c04b002200ec1ad816706c20d9c01a84fb09e214042818057016e02943458615207233c468b8d1918320324095817b0c223afc2064167809600440b38f14858312945c0416786b640e43e3404b8096140c0b341a389a610f20b3c03b09f20484008836706c21a6402580e506b602d402c850109e213ec18481770192059c6ba81ed065a068a0b3c03b09f20484008836706c2012c23880e507a611240b387cf1bae1b5c24987cd0eca1f6426d82c10ccd0c2602c8d431ab60c240f68d4c89f31a64025803b00220d6c02a87db023e1b74281850109f62e7c1af8fc509f11b7602a86730a0613e41af8b9e81fb042436786f501f91a66824804a8a0f12e4205842889f301542818ba485831e6c25c840b058113d601c840c876f14cc2d8433b85c20b42184c0b50ce63a2c80e84fb1e31068e0bb80e50612398c37681a3034e05541698c631d163142196c1770192029400983b90612398c37681a3029a3bac047430982ce3cac66a8dbe85831d14214427f884618f2025c03b207a012a10ec155029e30aa025c03b0096048c0088447043a016c02b8bb30f9d0876091844706ba03941ad805b00ae01543e7846709ea32d427082c1173e05dc08486cf0dae398c35887330dda087413f42c18042004c1dc903905822e2c19642c180aa2d040b487bc84ff1f3c1b1835d06b602dc05a805900aa41147b48bab0f9a11fc3ec827f0fae150c8268bde84ff02dc05280550a7a166c1a2840500060bcc1d4808517ae0edc5a5421d80ae016c233835d06b602cc02c80550042004c04e833b0fae183432b87cd08d611fc31d81a30fb215a40a6814f0b2e12a41988b8e809700ec072801106b6015413f82c1174605dc025833b06720f343eb87cf02122fac30686cf06121f343588bd9061600f43e58085076e2d42025c27f00aa00ec16087bb174601645d7801106b60874143828917a2012c5f8835f17b20ee45a8815506db3cd43de404b82ee016402a8baf00963c5c5e28235019a028437780b501661a6210ec7bb02ee015402c8baf01ca0d6c05a80a500961e44367836d1cbe03140668b51178a0ee45ec82ef007a0d7c27c8bf11772186c10e827c86db016402a8baf046a09041218bc517a22fcc1708f0a858309fc008805509ee0a441b68bee84ff)) (q (ReplayFast.packedGroup 6 0x3dec1cd90b315fa27245628a3515fe099c1fa8a6b19a21db438643bb8ca243821cdc14507760acc16682cf0115083e155839b09a242cc4e5820f15a628fc4ee82b9209e0c3c1fa8a7e841f134485989cb0736083c83c905787ea290c4f08a83057242c2107d0790816438c82b8651041e42961fa899e841f083c1fa8a78a0af41e425090a502720fd420590e3133e102c87183f520ad438e18785831fb9415e20586790c82287482b87b0a1c31a3c24e8e4ca0f313448598ad720f219444de820f159d41e625090a5027219e432089bd14562afc3d8840f20af1d74533c5ff094d0e6e155839a944b02ac2764997828a0acc16482cb01150e6e26890b313960e6c82b82bf059a0b3c0459053146a272483c8afe873713448598f7b07760e6c3288afd13922bdc1078afe873713447bd83bb2166272c57e84d11ef60eec1cd8a35132e1024570499789a242cc4e4905305723d1c187868f0c82134474c856f0cea12744cb8a66873713447bd90b30c82438482b82bf059a0b3c0459053158226cc5ed8a24811741b40a2903d0116007c05f839b09c62e42870c3bb1589437e86f84b909762a3a86fcac3097e2a6a839c30f14a13f665688a3d155a0ae47ec4adf95be41cc54d42db85660b6c0b550dd8816103c55e420f8ae21784107500187f60fb405f44eba00237a20e4c145083213ac81e82b50cb6072286dc6570c7a163628c858ca1b3051415950d780920cbc86ac02d03a943062df90c0a1a3143c2df90d0885b10b429144eb828a2eb427587889ebb16ec7ae89ca9ec312347b050d394660ae44e350c18b124302868c5891bed433e168825904aa159a866c70b0e3d432e13281faa193106c28c900ea18f051471750c58b9a16fc4ed50c38d263bfa6ecc2b90b9a19043b3878b0b02376284dc58121361e0a216c76f0859083e2e686411d32083c85f878a9e17190433b8f0aa18319843cd90bf8ed63f3a85ec2b91cd20b6285dc74b0a0d42e63b986fb1ba942de3118bc289b702843b084da8d3316fc2c2826b0d323f3a832c02920c941e63208bda953f16ec6fc8a9ea05f162c030877f205d342626b90b2892b194c24a8e3e8d0709ac3414793857241e43c9420f8a1e17f41078d090b6d1a0e2c285fc8bff0ae432086830e221e0c2d985fe939b048468549cb939616f42e185bf139941e63939078a16b0f1434550b38ba60cd22dbc50f0b6d426e2598fce9f673ecc81e50558cee386c7f844b38e221dca1ddc4cb028a0acc3c4905d031a12cc1dd816c9d933b2430047b78f6e07ea532c2671bb6426c16b4997932e299482a85850eda3f3a7f2cfe50c0142c6187904e81af035c0b850af8eda4152856c5110c9e17840ed85449f130f9418183a6885f10bc3118ff08aeb15d47ca43ad872a0eb2785cf0b0d351dfe3b8873706e91d0e1ca83110a0e1d0c3a481390efe3e2415a50ab89aa10fc02482fb065d41ce1889072a1530c4482749a7934e2a7a852d03d056a00a485250a79e3e0d62852c02d08460722851c6411d31428618885070c4614a284fc3111fb94276082826103b633e23d8c6770b861ec284dc69f0e45424e13086831bfa1c4415f90930425426620d8dfaa12f163c13587cca12b0afc849c1fd056142461358982a11f0ae43b345ff84ce0ae42ff508d84ca17f2845c41b0c7942262c782650f99421e50e82b9133d42161858f969f170a4c1584789856a3e2c15947758eea1e22841c1bf0ad1420633b8b2287c70f8c1d04e35861638d283dc51320f53dc62e88f70a0ff095c0f24fd18c523f4283ec1c11a1d41ee1a68e9e9aaf19246ab507984ce0b7a068c16b02de034404950778a263e62829c67720a541d613082d6a0e30a4c838507388123d1a3a1c4b90e8541c627c82b0a0df0d442b3506d80f2009481e506b8c96191c50550698c7e3f420d7d03d02d605bc00c81af0125419e0c6816aa0cb050c81e50638cf219dc57d4e3d856238f431e506185ee0e82824d0490b82170c4d7504993ba173c55749aba09217042e185bd1355413682685c30b7a277a82fd05f0b82170c4d6505f93b6173c55643e98ad215941f48350a0bb066c1594d758bae35d282dc139094d416612b85f2a0af19547ffc2b1056613e40a081431ffd1c36386872105ae0b7c15f819d056205c40fe807f042d4156133870d0e421e0c10c81fd00fe0ac40b882db857e067416d50538cf22bf2828cb0d06222aba827c6791f2d413658f85c913b541268248aab0b9e2762824c5c70b9226a24e5d0490b9217144e5504b8c962832824cb090b9a2762823c2490c3d411632c851b0c7940f615a82b304a2082a81dc5d309a63d72741c63f1d0540e6183843ca06737d433045958ba2144c2ca853aa03b191c554500f8cae18f2805c2cd0561401626384131ff7012421e4ff3958a12ec548494589762512665c5bf19963fc27f5c5cd0ecd3f767f88fdd0ee13fa6188830f149d3f7e1ec83a29fb30c447a34fc5897212fc54e4fbf8eda1c827d6c04906613e5e2058f469ee70c447b947b185721ec27c6cc090892303a7c4c1fd1b913be677c87709efb12fc3ca4f6d8eea1e6273dc50d0c8e39ea7b2c4191fd53d1e3218fbe9e870b2460a41378e9a1b6409b470784a60ac2099c1050e9a1b6409944658cae0d34232430386061c1a4d3c5bf134d3cb607082789e17) (ReplayFast.packedGroup 6 0x27fa107c20f0bb90b6604587430d223bfc518808b0e861a4477f886113fe06741cd89a709a2125c50c8cbf0c723ffc15f85890cce10b43d2850f0e4e28fc16c89dc90c3022c3a186911dfe2184518c7b50c720ff4855486181161d0c1cd86911dfe269c268849710c2286686b843c90c332fc71781450d223bfc4ff82a70c723ffc15f905310c229124ffc4d113b305c402289c589a23e040b848618c82067458089e3156a12ec85e439b8d223bfc1cd87b50c7242ac7a982ac8e87022c717814120da32fc2688743138a09ec43087b5087e18e40248fff1d9e07544ec82cd003e379c713858900d6276e6bf8d9f03da2fc24ecc68b035e17724e2c5ff01151d0e3a1808b197e38bc0a085ff054e41b42688b23138a27643da843f0c7201247ff90ab03aa0b3400f8de693b317fc1538cbf1396134424b85051c4e05c402280931d9e075405480ab005a0d442f985670dbb278c52282b90db927160458cbf0bfe38bc0a0906d09a221843da843f0c7201247ff81d5059a007c80048618a021d0e268808b0d1617740d785030e851b764f18b25148a1b7483c45ff8bfe1a3c15645ff89a21a2c2ee81af0737126415641af877e10fa045c39b10c217fc34a808b09a20a947ae8eff035e2b4c4e28aaf0b1242824e2ca9713fe0c4425f85891a6a377a0d7c39b10c21a5477f81ae90c30e6c34a84d10d1607242ee47b1836613443a1c20f02e117fe1cd808b054a431c43087b10d2a3bfc4e287430bfe27ca4e2c5ff14012186863839b09a21a54345808b0bba1ec415285ff140212e42058a110b7e438c1fa89ee8f630a944fb85ff8c9643021cdc39b0bfe2b4c3488eff153e277451f82b9218e3f1457e9051209d17fe1cd808b0bfe1a4477f87b1218e29ec2df82b910c2271425c904f061e0ff452949c585722a74430c5bf097e3c2a3d8c6911dfe1ec450c8a348f6316fc1b88a2f1442102425f8589213d17fe1cd808b145617fc56289bd0d223bfc7f982b90d223bfc28785bf0cee19043d8875d15220e5468981fd056a04e47e884a68eb319dc569439b9396022c863839b13b63f145188861138a2aac4ec875915f127164e287431565271654c89c505723c2a430d05310c2376453dc9c90e8626ba518ca35147e28663a18a2093b7414c1cd8ff313b50e6e5188a7b09722bfc50c839a94f729ec57d905715fd2bee57d886193ba414c4304afba0a637644e4840b21c6429253dca43143228fa226c409089928c65698ad71433143c2c0842c93b726f45158ad710c30ae43e0c6411a9d17fe1b88abf0c924342184c31120e5083e26890b481171344107808b134e0c241b887c11432276c4308afb081629ec34a8a310bfd29ee1b8906321be3f62518c40307e61a540d984d10d163c347f68fef02823d0a50cc20f01160c243e0837117211f06107808b06122b622ffc5dd0d150dc62708bac861313447bd868f0926194c2ee86170ce9022e10783710116072626886950d1606cc184408ba18a072456c808b13b628f457d82b90972413c18783f514f9022e16d808a894742dc283408b95b20724580840b01150dc615582a7094607241b884d12166414c3478653092619d42b789cb20ca2f0c0ce81b101f23b6415881fd09ee0fd4234840713ba1f0450c84b90bfe2be250cc2b90c821e547a3870f061e1e0c53d47c1915e1f0450c45ff9462099415c8ec886e3128c0e4868f0ca6124c33a856f09a242cc4e5906517863b642ff8fcf0ee21cdc27b83f508ce0cdc4cf830f06e117fe3478653092619d42b784d12166272c83281b101f23b6415881fd1f9e1dcc38884f707ea11a420385ff15bf1a0425c821304ca2bfa2ffc6411d323f7415c830f1439128e56982a70945118623584610a8e3c6a251c1c90d1e194c24986750ade134485989cb04f62b142ff8adf05622f0c0fe84f91c263f3c3b4877909ee37242518d9d1afa07b45f745ff83922b7c15885ff13792f0e26883091ef517fe0fe84d12166414c3478653092619d42b789cb1f9e1da43bc8dc915ae17fc5154adf89a23dec3848309878a0c224cbc4d109261424384c1b101f1083e107870915be265c5918b9196021d0c55a4997841e269c3848997035f13440a281ae95bf083c3848ad8932f420456c899721be2b7c86e9081156a1d0c7ec89da95bf434c56f4997828a1344068d03d003203423acc2b921511c263848e2f028213447bd85dd20ca0ff408b832b054e2b4c7f48aed1216283453f81051a2a19cc2c58d188e1338bc0a287090eb22afc3a18a948eb338bc09c84d11ef6177420787590e86234c4d783fd14a61f06187902e8eb32a446f487590eda2f0c18683fd14b51c2654e8ae1158a0c442048fc508521d243b787c0841f083c38490c3132d299e0a0905c932f2c8c3848997218a2bcc56c8b01164a102425c90e307ea2a12384c709164505b6348816c8e132bcc56c840901160b6e3488efe82db1344345408b93c6291415c9081218a19042688b2504ce022c58084b90f621d9c3ae871f05b604e4533408b89a2051415982b503fa094404584e503562e440b6839300fe37243848216841f0aac107439b95fa12e4569420f841e134485989cb073612e456984b909a242cc51589bd15ae0fd46688a5aa0f342bc7e74cd18b063f3c386c76b0f16376a1cdc4d1041e1a0485989cb09a2)))) (q (q (ReplayFast.packedGroup 6 0x22fc33b87c08a5b14b41df815502a205348708b330baa2c9c8308d2693d7192c32489ea964f029c05d84048a5b0efc2dd815502b2056c0a8801700560cbc29685d90c7a19147e48b2720d13f2645a8081112136a61df8da9022e005c0158539065d36a605380bb032e101478682ec8ddf06740628067196a05540a8814d00fe1a5416984cd0866105c28484a916ae3264019813100c61aac3778da9034e3f240b98116855332d40aa8151029a019c0ce8695099a2a1424c82a90a1210e485482f909523bb464a90e118e2326422388b8a0c30f648304b33933e02045294b31802e434a593cb27166604947a18b30a1cb3aec15850a98332046a817d0a9205e2d7a870cc71024a2d5a611c07300e2308a07dc0e501f5434e015832e81f705dc08f8155007203ec0d341c5838a093c0f250c584920a027a1c0ef1e85430e08d8119014e005c03450c184ae07aa85ec1970235138e27183d9095d3b7624184c120d11a863508edca0eb1a3c83a50b7898203dc2184137826e10c23d1c7a30cc12c2e347849d0ce92ab658585cb155942d62e985db04f542c672781e8a15f154c1bd50a786b2429c016829b03d142ae06d805503361b42073c0e702ea04f2353c0350d4d3aae0c28eaaa15304ac0928c788e6b1d1439a50a58d56018a73ac0b7016a17542f841a18192068473a80629c37386c0b350a18b9a10b284dc121023e2e92845c05700aa422c643509980b2015c02a8b7519da04ac63a508b83e22d527e1cfc30cc12be6289805b00b22be2843c55f18290b160bf82c4a0eb194c83a4aeb811a2baa3a1c4cb0e8516de2df85b69fe316fc7f84c2b86fe30aa7ecc4c51fb1397e0278e5e9e6f05e479b4731809e1cc27afc0711ebd3fae3208fea9f7b19047de507989761a6a83ac4930ce937f61358dfc9c6b12fc71a507381be39e2558cab1163e171c5564ab18b7a1704558506f817202ec2f9506d80ee01f41e444b598ba2f6425a8bf0a0cb044482043e7822211ac1f38468a0c737446e3836717dd417614b863ca0af18e407a40cf819e024a828c515063214ea827c4b9209d40be095811f16f1206623e8485103115762ae863c9fff19642b44ff3805e050c1594fef8cb6422a7f4c2b3031a1e227eec29d0c793f662708f8e9caf17440b640fb9cae03ea7e8c319082a10f26a0c6571a813f3e03c807b0569389603e8e249f8b050c0b74f5d88323fda7a9c70920dd3c0e05e8f029e8f010c0354f438322045a785c26103f51bce05c86f29e0702ac13c4e9989a206cc0b84e4385c60aca712c2f7005d33d667a8cab16d204946414dd9800a1ca267acd8d170604ac67a4d8d823e04845d14d7d9ae62f640f68d909a2b187c1f98d149ae33fdc6a7cbc32131353615c9074944b029c5124d3587f23e0268ac2590bed0f9e1f38352999b18fc6a644b586be2f8a1f1c3e309692e465c88ccc9a27173c10c4d118afa29e23dcc0f10c79011e02387b899a3116c229863c997f36345e981ed1ae132c65c3844917cd305612b81e69787196c6a04bad89aa38925c8cd1102422f4235cc0530d712bee2688f7a95f3165c328856895d7135c7974adf89d2044c2374a7b8c92191c5744a23849a0a0250bc2c91e0526c62688f44915323dc2408a6a914f229c4d8848108e622a2453ca23142a11ec45348e39f8a3fca46bc8d708ea120c47149b1914a11dc50b46dd808a024a2ffc0130042015402d8333072106be04585ff0dba13442388695036614240d789b114cf11fc53d49b194ce3f2c0d983fb07f21a544d882ed0562091c13e49b187ea0b2441190008dbb022c23885ff07ea06bc155876d15b117fe16d83f50dba17fc56f808a8bff022c2ff86dd136232d41fa82a71c862baa36ec5ff13621b7432f808b08e20fd44e584d1197e1ed421f86390c76105418385b10b1241c40258ccb07d2192457446dd811611c44d883f5139617fc2688cbf054e1ed431c863b082a16c483883e90db926c60458afb13622be257dc9cb01162be45558afb0906431c829890f090622cc6ec84b911ed2bee56b8a2b04ce0ae42c08fcf21361dcc0fe872719620ac257cc5ff15f2022a55bc47d11b9235e46b847d156d2be61538ad907ea1db22ffc2db0bfd2b7e53f848512152ae655c847f0906224255cc995090a2252555c9bd0906228252bca5708fe120c45f4a5794ae121446d4a9f953e11fc24188c4953f296c53dc48511c126c65698483121523561fa88af915e26c423f848511a926c64578a5b090622e2457c47508f2296a3c9c79308ea120c44b4793936211f444a476d9222120454245ff8bfe2f0c15647098cae15922ffc08b0bfe0fd454c82ad0e120ac40fe819d06e2272c04586530eda267c4de848111411db6238868f0cea15bc3b68ad314fe120448388af0f26376a3b6c4710d1e19d42b790530c823f3c3b9876d0e4e1c4453d8adf0d360ae48438481116529ee7478a2a946329ec54f8a3094bf2aac485848108ee297a555cab911b611ec52b4a9995322a7c462847311dd2a7e240847714c52a6652d8abf08f6238253dcabd11be11ec52c4a31918611cc4764a199ea20ac20d7c4d10d2a06bc34549ff8c962842430c0110fd51d0e0a284b487370fcc27642d98152029c16841af89a206ba107c3f308063052045c08b09a20b640d986950d1605c410781b32076) (q (ReplayFast.packedGroup 6 0x11ec23b8938968304bc5a0491385720aec4894cb39efe0caa655c395010231aa64dc411201d32663878216992b01dc03c8fa28857102423a842a9927102c07b842a9923174410ec6911f25084610e8210991f133424b8f669917125c3da4c85847a397a640c1f103e632ca638c4c50d1530b62ed8df897b717245ed4c2989a2348a0a9c153185906a661481a8988b02c405785f28e5b1e7c39681809863175c29d45278b8a354a259c5cd043212cc2934c279bea1492610c5c51a052e5e30d85b096ef06cc2844b7187222d9e06a83c11e812d5e2868ca4966716fc82a4b198cb20a8a406c7091c760d342d847d7a1821f5c30f47c19b660e823d1c4551c2d1d7e10382b48ddf006477442d785720b5a21bc4d3064a10da376cbc3005d1bae7f28528819f1314268814a807f00fc06746e9808a3e02364c64b1f991ac6208880c8d4701ec129907289bf05540a78c2088970f6c1ab43b789a610fa19cc30d02cd0b0606f8508851b190c2608766846708cc0a9814f186108ce61381551a4906a60d48c08834306845ff4069803601a2108cc0d1932054465542039926054465341a99952054464a41a199160544650415b8342056a0d3c15502a634aa0d2c1bb040506862be85890b1e2c0a0adc15b161e15ec582415b8aee161458c413d8b162c3a042c0c502aa021477b81a8827707b462240ff84b217ca07dc1eb03ce0a6c72740eb9a162de41b28d0681cf009c197407f80ce067434a84cd00fe04ec09680e70a120edc67a40e789e210cc24b807f0276031403380eb0072109416980fb027a32d40378695099a156c07f8b8516fe05ec02983d3034a1bac37486db0d621ca404180e716e2056c5bb82af16f6091411b8b89205e0f7c296415b847a08445bd82e1205d039e5c2813901ce3b2c16040ff80fe031407582d301fe05d40d286eb0db63b8207fc0c500ce32d47a1807f027a00e407582d3084a2e5c0bd81a50dda1b2407f80e3054a046209dc0c501d601fc01c842505a604ea09ec42505a6031403f803901d604ac09dc1a90dda1b24080407f8d2a019c075807f1d32067409d813d099a00cc0ad8509092e250a0adc2d302b6067434a84f1076e2ccc6418c71026205d40d0415b82ee04940d0413d996a067409e84f1076e2da43778b55024e2d941bb887a827b32d4266850916d6125c219855b12762d942248b551e862d5c2f68ecb0f8224f209dc19d018a019c03f8e99196a03ac34a82d3099a04ec7a18b3308e2126421984f1027a337c0d2815b0dd22d545b5875f07a6112426f415b827a0d9c7a1835b034e22040928c8507a61a8c0ad41a786ce3d0c1ad855b06720a340ad81a7191d056e0d38c86827b3d0c1ad855b060e2d9463f8cdd024a2204445859308961e8a09dccb506b6156c062806701d60b4c266815b02ea069437586e90db61d7c09e813b0bda33746ff8cd9079e3a8a09dc3b7027631fa09ec13d05a6031407584cd00ce32d40ad8175034a1ba43af86eb0db608cc2f68dff0276349c0ba8c8519020f4c7514233996a13c41ee819b197504f616980c501d613340338cb502b605d40d286eb0db60d6c03f8e9916ce04f411984f10dde0d9409d8c828ddf2da45aa8127088e220209ecc9101d204f42508dff0dde13c464d8b6906c62db264dc36506ce339a648cb5506ce321a5b3c0eb099a019c65a815b06b601fc74c83b70bda08cc6ff89690ddf1bbc1b38b6b0f8312945b346ef99d2129467143b7996a133427881990872105c08b4233833a1a5426685090932069e0ce83b705d9056e1ad855b00fe3a64062806f05a62d5c64a804d06ca32642788c9b02f60f4c0d286e90e52056c69387c11921056e8708c7108922202075c19d0d2a05340a8815502b60d6c65a855b046603ac5998c9906ca3252075c23302b60d6c65a855b0dde0afc0a881550d2a0b4c2668471093210cc27881a7192a326c0bd83d31a4e31c422480ea9a4f0a5485e41a782aa3d0c0d38cdf82f605dc64241a79e860d6c2ad814d02aa0a340d38c8507a631fa0d3c35b079614b40c9855b02aa053409281a71a4e23b42c98ce907a6337a693c339191e07cc661428d9e860d6c2ad86a3051a349c647836703e60b846614d278326069a647cce90892337a146c19306b60a32351c1931e860d6c2ad82bf05a603ac146cc7f06ce321c0d3c1a7095e07661d99060834f052c345801700560efc81a40eb809a03140378125034e23b437686e91cc61ca4084810b0b260764075864b0cc21a8c146423382b60d6c65a855b033a031403386ef029a05440aa869516ca2d5c7a18b5502ee2ccc2788b6b089208ca5aec4a1029508ce1ad855b16ca13c45b583d300a601bc1708b5f1b3208cc1578b5c966713345994c8d8cbe16c2599c509095210e2377c067029a056c1ad819d0d2a1334377850908662ccc6468f190a5a0efc05e80bb07b212bc0a58029002e00ac19782b10bb2082a646c6951e9930962a4863c966705440aa80c500fe067464d8b571d96309464b806116650ede78683b71e312cce026817b05a6069c3748efd0f8308dc120823d191e322c64690091e311bbe34a819d099a056c1ad83dd05da14b634583bf1e1a0aa6070840482b71a54266868b0dde1ed4278849708e206740338cb502b2056c34a84cd077e0aa46d4852d1f9217542ec88c11176) (ReplayFast.packedGroup 6 0x90c22485431dc107fe352872b06b63c5c1bf8387180a3024603824105de0d0c60081bb03fe093460983d50a860d020ffc34318021a9437e8c1f041a07fa1a1c247068513760788fdc87470964161c003067505d617783d506ba14f41a087330d5a00dc17e8bfd02ea2ffc16183799a06300a0bac03705de0f541ae853d06821ccc3568e6b00a611c41bc8c030196018c3158e95053230140e281751bea30021bcc35d006e0bf45fe800304921f2a17ec0c90262018a161c3370bbe159c71482291c0d071e06d86be83731a742f14191824e3032006c1c10436082a001c191167a17ec0068c110006068e0f78bfe83330f4c0cc8c08801b06440068b3c8323000c5ff81b9182206446028f17071506661eb83cf18260bf46054191837230440018bff02e602e412081c717f206440cc818b17f6303c5fe80710192068c1618c0306f239840018bff00a205cc77e872918160f5c1e98c1318120dfc17ec2fd0a950de61698e8a8587000c62141a380062ffc0dc8c1103460de460982c3071707b460142c38c120e3459380a71e22176c78a41c785860de409281c68587000c5ff8289037230440b980b905861c0c0858bfb032a07b46078c03088a307c606838984523c52161c00317fe0a2412081b9182205cc05c86d50e3607b460182c31d150d0e10d8c1e8373000c0c7c1f117fd043e06680cb17fa384c59e40e985263012001c00317f202e414c8b80800702e40748287021e2cf400181a3024a01846098bfd0312063c0df8faf1f42303c843853d18123aac22483d30dae1ccc1a1410f814e3a92006c0a71c1d00261ea8c12800702e47d7800318222cf40268173014e02e429e854d0aa615446098c0907aa00245fc81970322062c6028bfb17fa091403880c91e661aec3608c070dfe1d8c2f285f9001a07940e281b91802306c106826504fa300a006c0b3015a07840878d988013000c608854d1826154c60483d5167a03a40048c0f0336063c00640e981722e02006c0e917f900266048449182614f40b9828702161b5c39986bd068a017c004800d1cbe091411f8d071809000e0b980b90712303c5c0829905260a1c14d8bf9180a000c5fe818917f63e8472d86cf0daa1b6c38d8181027e400c60584a11f12304a1c4c1990336063c5fc800317f9068e0d18379981a18ac098818b17f9068e0d181c78a062ff20d1c1c7182202e40928bf903462ffc14c81eb071207942a884531c9d068e05d87a3038e30440928bf90ce60de460480c902e601340cb8c05048a06445fd807101421d847368e6b03321ebc1d1844103460d6c1c58d2b06810e8e0308c328347303c5fd81730176127c2f684dd094a302c1d383a305ee10540d14379870611641bc8351093e0bfc74fc4cd08791ebe29e85430f5e30220e3ce9f17fa062c0e3862a9d3f04c40e38c0c8f470f5c3d18c0f033218aa0e3c56f0bbe02e40f88bff1ece2fe414c81e503d60e240e384591d3d1e8e1ea83d707a230246078c0b06fa1e8a7b3c12517fa040c3d6c5030c551af62248342858b0b1460040e9817203a41438b808be315342f84237801230041a2853d1f7103a60018c11167a032460280b9037e40347d78c090a9a304c12283d50d7a2fec0ca8c0f08921f741414003967a03246028173017202cc05680e918263bdc0df8b811f6a3d9c14d82870a7a155c604863d06ce08dc607819517f63e843d68fb70dae388c60387330d563664031842100060d041e68fa49def376459e40e9967a03a46ecc1f3180503a659e80c901d22fec0ca8c0f07ae3bdc6028173017202cc056804d037e2e0411b8fb5050e0a6c60485590c7a03cc6cc8c071d423edc6ec86a49ecf02e42af8fae846f03240b980a701720d9c22483d30d72091411b823d1826300c600860f1e9b086c13e40e99dee2cf40748c0907aa06fc35e40e9837e03a477b8b3d0d7a0f4460582fd02e602ec05c80b3167a2e041438fb7180e012470083771c4a15645e183508d7b03a4038817301721af277bc2450472301477b8c029e830a1c0f24ef7859e3942715c0e11805341e6838c0087130794014811880d30e0403483888bf738ac601417f8a7a093c60082491806095c609804f046202f40548fb11bea1d8c73585e50bce17e42fd85b31822302c2a98c0906860d141ad82ef02fe1012005c183009e0a240038e6d1ce21bc400581dc800f001400390189dd308c4124824b17fe30140dd82891dc307743698fd29d971b0438d82871e710a7e0bb817917f20a7c6024ebd86fe2cf4751c1f3182138ee1b28df989e230326fac073047a39b26d4c2350476300c75e8c009b330bec7ce4d5385322fe203ec3d300fa303a0c6c18d077134ae1778c069a4b094c1f285f69a0f0a4c0e24d0383de07b46088ee3167901f61e68c0b00fa42aa0bfc3b3180d05d60b9817517fa3b64077811b17f605fc6028ce985c6338e16c80f882eb05d45d58bfa99bf150c17783d506890226044817099bb226466cc5cf119532ee2e5889288af115c228863c98e704a4097813118e53226089865b08d132160728e5e987701cc642473180920cca19fc72f0e62003419f4b45856a064c158413b827630ec5a481ef168930ee0f881f3187504ee62d813b16a52e6e6448b9b174932068098c8116da07b465e4c81990207bc5ad493b99762544240893a9977))) (q (q (ReplayFast.packedGroup 6 0x1f475586d70e66398c0038bff030a112402780e9013e39c46fa8236813f003c5fd80f3021e300c12480fb0a7a060203ec00717fe1c14601810f050e03bc5fc818500023024224802903d205fc0f2400781de2fe4003828901423012003cd0318060004604807d1826150c04f80ef17f2061422480e901c606040038e708143340c6018001181201f46098543013e000c143833a813f000460480ef17f2038c123824b1802301414486d31d5501f604f800f17f600ac03a807d1815027e6818c03049a1bfc0778bf9030a0004604844901d2038c738828705120e8c602407d87ca05241d3400f800230240778bf9009e03a4038817d013e2ffc0078c030402043c29e807d181e11241e986c30e661af41a2835b05de301c0f68f47167901f60c88c05001e300c078809f17fe0004604807d0046003c60180f1003a000c087826d017e03bc5fc817d00e204e402780e901c61aec36d813f01ea12840504191801e300c04f8bff01de2fe41448190801f003c609801d0046000c1268eb304db003c1ef8c128403003c60983df0006003c6098c0301e2008c00e85f480fb01f4381419181e2043c04f8bff032200740118003079602fc06d870281e3043c0078c13013e2ffc077813920ae2fe40be80011812038c00180bd04b2094c6028c01051203c40c8813f07a6128460784ed083a39da007c09f17fe0de400780011812027c5ff854301de2fe4123824b180230140dd8ee905120d0c2238df9181d003e0008c09013e2ffc2a180ef17f2038c00e80230006003c06080bf07ba0f64607872d1815003e04f8bff06f203bc5fc809f17fe003c1448c0504020b0a007c00118120f540778bf902fa03a4038804f0d861ccc360869d013e2ffc2a180e31cbe0774681800f18060d041ad80611c162cf2100c00118120f5404f8bff0a8603bc5fc817d00e203a4071801d0046000c14381811ce2112468182c5181d06060008c0901de2fe4071801d0046000c06080bf07ba0f646078c691815027e014809f0302043c1008c02830304e404f8181005209b412a8249180a300c15b819084db027c2af418180023024077801d0046000c1e583d507a6304c6078257017e03d421080a1883a289204fc0291cba027c60880a1021e300c12480d91d162cf417380c917f9028629e8c05013e30442a680a10002302460983d501de2fe40be8071009e03a4071801d0046000c3608e710e361124607818104da0b167378c0284db14f4602809f1822153460980a1000230241ea8191800230240778bf900e205f407180e91ce2111c6068449181e013c79b84f317f9060612782c4814300046048c1307aa03bc5fc817d00e2013c07480e3005600a400182870e0a300c08781e50d761b0c05e86db0e6604fc25083a718160bcc0c083451d86303a04fc139000203bc00e8023000615bc04f825701420f2c2fb80be814303bc00081390ade027c12b86ff0aae2fe40be80711812013c07480e30052000c0508e230dbe3aac7e98c0f08820fac27684211f32079204fd0570ac618ec07a406b81e61582000c0ef17f206440008bff051230140358b3d050e000c04f826d0676300a136c06b0e05027e125838a800301ac59e800103220a1c01485531d0e3764608406b8702005c035409d81de2fe400e802300060e0a000c0ef17f2038c01583db06b20d4c220837d07022cf43158001013e02740848e5906ed000601583db06a60e0459e80ef06fe30445fc801d0046000c1368c0f030a000406080cb017e0e166018249031d09b61ed819101de2fe400e8023000609b460183839e0203846028eb505122ffa136c02b07b60d4c1c08ebc800300ac1ed835306b60d6422080ef17f203a4071826d02121cbc7118001214909b601583db06a6064414380ef0c560e0c608818f005207a20c8c3db002e0644136806b167909b61368c03005606441a981ed17fe154c751419181de064471186ab07022cf41368c03021e0dde1be837f06ee18ac6088ea1180d06460778bf9070a30140c8817704da2ff46018e13167a310c12a872a832303bc5fc80e303210e160778bf901c6060c0c8c10703222cf41be862a8323384c1c2819117f909b60778bf901c600ac3b0824d0492092c1238c1317fe3014600826d06fa0dfc60885410bc61a741c086d5167a18ac795426d86a20d4c220853d04da1b4e36985e28ec3008c00187868e57008c00e8003017e03bc5fc8029030a05dc0be8c0f17fa2fec79f856103cd1c1612486df80523d022aece71056f0a1c0f440f18dbe1c6c38281bb0512306c1308ee681df15740788c0301de092c12382b681e3340c5ff872b167a00a407881f318220a640f4855118491cae2ae80a91e251bf61bf8c108abb008c00e80030e5602fc37e8c050aba2ffc6818c03052a0b8416c472b81561bf4602855d17fe340c60187291caa2cf2394c1f11e2e30422fac0bf080617d2381c1ed16791bfe00e80230006030473c46fd81de0afc159455d853215722b0c5590ac218f22fbc0e101b63bda2afc02903cd157601481e481d31bf4118802903ca1bf42ae8c13048a03a22aec3df04621bf4014855f03ce155c2ae455f80561bf411880e3000603c421080f3083a2fe41d38bfb181617dc29e855f18121cb42768c0e8dfb00745ff86cf8486304c00183df1b51179608b8bf88687) (ReplayFast.packedGroup 6 0x2ff409281070daa1c6c79c401d850e001c0608063167a013406f80e117fa3cdc601400383da38aa000c00701c2300c04d800100060a6408a4007800e026c00e82571826001c0318b3d006207cc608837f071a0e1c6048c0d180e05d404f4031800e018c59e8ea3006230242a98ec11e360c047f787d2806301743e98063167a017400e82571826093c6008255180a001c0188bfd0a06027a02ec01d04ae304c1278c0100e609546028231015e016400385510a92077c0338c0b03b2301c177805c80cf304c600807305e6017629e83d5021e018c59e804d0002000c6cc8c0706c205d41a08c0d1cd601f4736818317f1007602c8007021e018c59e804d0006399c6058075003a30241e682f303e601746098faf1d2a2e0414c82390a7a30145fc81831cda39ac1a0879f1c76303a00ec05900060f6c7e780be800f300c0038c11003a0f6c033861b06fe003c61590b504f63dec034c1d10b61019e0038c110c3600741ed837f00ba304c001805b1d76300411f800f18560ea40338f19076a0efc6058c0707a216cc17883970e761d8c2f3401d80ce001c6088c0900d2017430d8c1301b20074202800f01b602741d483d500c62cf41238c011e320ed41df8c0b180e16cc1b083970e720d0206dc2f305de302c06d8c06803b0e1c60382ef00c62cf41c38c07006e0e34606835b07aa0d0439986ad0039038e202800f0bb63d1206cc0071822186c06c90c517fd036e1c383b3080903660038c110c36018c59e87290502091c15840a1848e3d32036c247202901a66048007182202f40348e8b00ce001c0368bff00c62cf41738bfd01920f2c05e80b701620134000800300ba39bc1ec86cf1826303c605817b00ea39b47358fab0f3e11042f2406d9ca2000400180cf058d01a600380bd182201a413e8f030c263c62034c229000e02f4608868b0c323c64140406780ce2ffc29e8007182201a40508c130a8630240368e650c3630ac70083db04f6003c79740a18c16288a034c0071822186c0338bff0a7a001c60880691e2209f460980bd0a8630241bd806d0b563994615800f0bae0f22036c0070df9007617e801c80d3019c5ff800704de14f4608800300ba304c2a18c0907b61e1c1bf802706a5019e29e8fb4800f001c29e8066800f018c59e800700b2063a003cfcf00c62cf4000800303e22ffc75a82491ca206fc14d82990796001c6cc8c0707b6302479980a10f962ff2033c063167a07c47da8bfe80c717ec06d806318263b8c6088fcf00aa000c1ef80668087010c7084067817e095c0d140639dc63044031853d0a7e302406d806880c7018c5ff8d030bf5018e031885d00da30241ea8ee31822019c603835f05de0d0439980531c262ff47dc8c01047e1f4c14f86c3021e3ed4601406380da30241ea8ee31822019c603835f05de0d0473580530bbe3f3c7098bfd00aa00040018567008206fc01785190ac6047432c8bf91ca20714729817718063004602810f1be900c60188c03049208f403980a1053e0324143805900060a645fc8063050630ec7d080791da61e1c7c6406381c2000c1e58fcf1d6900c611e807301420a7c064828700b2013400081f318223b2c0df83cb01c600c403180d9180e01240744031879601640008031006e301c074ce25215e302c1e68c0881c71a9438c8f3881b30d6c1b0836b033230246068c0f0aa63e1a050c1251aa5027e1ea8239021e027c6008073013630341b28e950fa6301414c8bf90c56111c0c1833e813f3ee404d407d99a2045a02ec07d01b62cf402e8c0318220f7c3048c43015217c203ec05d180630441ef80030136095c2a68ffc80bb304430483df01c2093402e807d080a003c04ec0e11d163c642ed827c80fb15345ff80d9167a0d6c1c68387181a301c01b8bd517fa07fc17e405d98221824027c3df08d9003e2678404800f003c5fc8fcf021e300c001805d000e1e1c604836701922ff427b8503181e119c22487cf1bce22e200ec2e717f9003e06487ad17f9001e59e810f070900060018023003a00ac0008c09001e2fec00383cb07aa0f4c1e68c13181e302c255839f20020fd412b824d17fe300c0e38702800f001c607804f00f9026e6818bfe809f02840278bff000230240778bf901d2026c0788c130a86002c04f8c04813702f4050804f17fe001c6078001181203bc5fc80e30136043c601809d049a091c0868c1318021b542a181b881e302840278bff01de2fe407480e304b2094c6028c0103060a2476640a1800e303c0008c0901de02845fc409f84960de2027c09f01f6001c607824f1802095c609807301d20924601810f01de2fe40278255180a060c361873d01e202f40018ec302fd03ee0038c0f013e093c6008257182601cc07482491806043c0778bf9009e095460281830d861cf407880bd01c600a40018ec30ab903c60078bfb0002302425084ab0732302a04fc007181e01f603e8001181203bc5fc801d0046000c79e83dd17fa02fc0bb80db167a049404f80a1888e37e204fc007181e003c5fd8001181203bc5fc80e901c61cbc35c807506c2302c60384ab1bfd01f600e80230006030436840078052001c5ff807d04aa3d040038bff00fa09540778bf9030a00046048449001e2fec07480e3013e39c403982af1801027e01481810a7a079a03ecc050002302407180ef17f2)) (q (ReplayFast.packedGroup 6 0x15408f812b170d1b5605a80a50502004440f80b300b6016402a8afb093a06dc5b887e50d732e6c0aa813a8c1b17fc0e8880f04d6016402a80b5014a0a043ed80b300ae320481786d50da62e6c2c781b715f621422ffc05900aa02d405282810fb6004440785bb0d1217642ed8c810bfe206c42786d704d621442c786d28bff1f6c008880f0daa09ac40f885f0a1e1ae4821876f0f421b5c4348e7b085a379442b8471107e18342ff46d7961618e433684390bfd1ae62bb858910ae1ae443446d580aa02d4052828100b232043ed80110da616142bb8589103e215c1dd88688da7015c02a8bc9024234322bcc5790d811b4602b805518e61b3e5b9812316b11b0e02c805520462eba360c6470b7a178416346bd8cf241e2355c4c309761f8a223c05b00ae331c63c844719851a8623a86a109821aaa199c5cb0a1a386a010c05b00aa0084009839107ea381c29c83328d77120c41b46b9816e02d402d80590ca2406a356c5bf217d1aae23a90288d4b016402b8b1905591a762098de28c5718ac582858b14ed18ae2bf857714e50c7618e8c308c431f5c0ed8bb08c3315dc6ea45fd84621dd42fe461389aa10fa215c4c101ee10aa0a7cd5b1a72053c66b460b80f234a22fdc4c5099a108a09ec13d0b121bd42c98a70827b17ec09e8a808bf7161437a45f798c6356c79d8d188ae705542b945f59d4e27822f8cd5118b6054469945e7a082157a2f2c26104d6277a2f1c6410c862b221d1c649074516d6039806f00ea312a2c3c4970b03133421f45619bba10f22afcfef0dd9157615d90a2884318f4210841f005d01ae1a4806b005d0f361e684688aaf172c70e455199622fd22a6c475156d150631f8e848a7f16643b245198292108407a44f39c2a1c22275cdc11b0616cc6db44e982f6061467b44e7898612fc49c44e38986231a26dc07300de3122254c4bf06223be408644a5894a2a8c2e789ce894b17342e589ac88db190459940e7802a039a21bc4e9191110be2418485127110a65b0812918f50fae639812d07cb049c5aa43d1822203d21e6c50903160b021d9c071094a0f3c26d42c1858206dc28443af995e426c67b43a7874e23f42df8906874f17142de88fa8747192c4fe439989a63c1a162c5cb05890e5e25c8c928717131427141af8a3e06ba045c51f01150bbe26682ee856f1a5415b43858bb613221c1c2211c910e062468f6a86fb131c7ac437b80de308a1bcc6431aad0dde33c862086e716fc8714367857229921acc5bf213d0d1634789968687172484443418246363219fc8af14610cee17a82ff08790ce60c38fd484ab09540f543058baa3c8217ec339061a1dfa179c7ef1f7e3a3a178c4a908d50bbe24c8438858f2f2c33142c5897e3dca04dc64301350b0e07b8fc2856f13445bb429f857a172434d4283857637f2137c4c101ee2e2c215426d8afe076c6bd424f8826401476a424d85821012124cb1d164a17845914219857a02042618def043108fe55f848311dd07660ec8f28846f144c80742318af642b2100c1c505620ad412a819305a107fe1ca84eb0b690796286810c83bf160c2c08a848373190c75441a3998e31dc5b441999e3e0d420c8c0a91e1d04062138100831f01140b74181862210ba0bfc4e702fb0f6c23341779e3e0d520bac58914e900260048587206505a62e28cf282cf0c141d2411d89a642ca087c5d30d2237aa086c31102cd03ee3168df681df18a431284c10e8d027e04f80ee81e316242e682610a4610b43b987270df63a3c09881fa81df19143248ae10c9628043238af701f62bd447b81070c4e197c2c4810d023a05a4406856d0b3a0cdc535848500c2043c18780f101dd043e087852482d3212442688f715ea1624083863b0a8e070c57e85bf02d20184535849120ca36642168be509062b120b4caf50b122bf482187730df616fc0e18547109a21240fd816914d616742488aff20ca099401781cf139105a657a8589027f1214216411d8b121c242b3863b066e0d3457e8a6b2086121403080ef021f1dc439b8372821b1914424864915c2192c500864715ee213447b8af50b12075c0f1810d0c762bf482187730df607dc0308a6b0ab22b7c6f3410d95ea16243258a010c8e2bdc0f0884d0c922b8442486271ff22f0c562802f0906073c85089c8820f14647f740fb8c8e2bdc3258a010c922b844268849018103c62088ac481df0c1c1878ac509163e42074c34d2021027e04f80e90b1e2bfa074c09f0b26036e1fe8a6a813f192c500884d0c8e2bdc3248ae11092027c57f8afd11ee32d456284830cce1e6c3b580c115ea3fc461b831114d603661fb8a9c8183144c6b8409f8c9628043248ae10bbe2bf42de88f7054a28d413585fd0f1a1e743338483196a2b1204dc4c1013502762488466813703dc3a3407d8baa176c2024067882210da031c2bd0b9e0eba02ec143056a08840b44031860e14a200ec409062212fc21440098b0e14a2003c2b91fd5000e0178ddd062e40da000c01d1806018c59e81ed17fe00040df80070152018c59e81e7003a300c0f98c11201a15340048c08800300040018e9517fd007607080068007001c0318003167900060038e2b0002018c59e81ed003a06fc5ff401d800e02a40318b3d03da07945ff4001980a001c715801d000a0a1c0008bf90306001c0318b3d01be) (ReplayFast.packedGroup 6 0x10f420b84150de3073c376c1cb005d1b7e0548f2485ab2f2416a8ba48daf2cc435841b78316046a046c0ab017606da001c4d5011a05bc0a18d23039e072c00146d588e21b4630987b500923fd2361ca73117611f452e46c183c216c41f446bb8326419a30cc6c7029515863f782610ee61bec30c401180221582305c0110c15179e00885e688430044210406b802201aa2afc0110abd030600880c08b1b00442c646b38022436a358c0111b31000e00880028a2f004428b46ab8022350a352c01121c91a8e00886a28c4700447f945ff8022353a2d1c0111ae116760088a168aa300445d644d980224002107c011041d0c5600883148993004475d444d80223e9a223c0111d6d110e0088f5687d700447a443b980223b4a13bc01104ed0e4e0088dfa817f004405f438d8022379a017c011005d0dce0088ddc868700446f0431786da022a16fc2bb033e0b7a184c64908ea3d2a172c913125a0af44c142dd9c1a06ba010c7710e960082148c5cb0b7e293a13cc4c1097e24da134c5d30991097e1628ce0837b120c0de421f811a2bac0b7839320b507762e685bf133506f61628d48833b0354202418d8cee29fa06ec4711eed02de531847d118902d652c830914e500760868623003902ce18b8716814b0b940c6409b81ba3392009c7b9022d004600882ab0025024e31787c68107175c76d40138026375a02dc76b0a51004e1fe8011054a004a02cceeb1d31004e009880280af120c07b84a880ab102c04d401f89861502009c7db0026136400f84710922125c437864b1bbe1e643a78843089a20da00fc055003e1aec437401f803e004c05b80b3099a015c3f986b109d9015e183831f1ec2210441f883d0c96308202ac01309ee17fa00fc01100ae0154082808300221a5405a80a508fa11dc4348835099a1a2c00f82e104fa087c158401f88fa11dc41a8105003e04bc80f81ed088d007e0088695099a1a2c2dd805900ae01545ba8b2916f2076c13281ef10b21fdc5c385991dd6176c42885871eee3a645aa8b3f10560c1c3558fe30fcd004e14380110d2a016c02b805500260adc14880931082041400f84cd0a120b9c0ce81bd170a110c5bf41bd825e161c80f83872115067602b805504f22e0a049c2910022015c02a884308fa0414041cb8304f20b9c67a401388e2124424b80831bbe1e6c009883f1062163c1fa8f15068620a43f882c50bb220f2009c4711bbe1e6c3a2810500260e34008805b00b2015c02a8d010aa207b468682e719ee1b5c8454013892e004434a858f0afa16244198857109e10ac6ba80130fc9020e24880b5014a016402b805510d2210408280830b0a21440e8827d0fee099467c81f116f1020e02c80570126020c1c68d008127015c02a838d170d020e02b81ed01060e346864083816a02941c4827c80d310241b940138022134405280131d323bac049402188ee40a200fc7e7100220d43ec847700ae041407b8c8280230084041867310de00840418673033a1a9415f84710ade004440786670f4a1c9c00f82dd1046203c1358021033a1674435401f901e00840418673033a1a9415f856f08e2199c3d287271a9a004c00f806910c216640ea40698042020c0de838d0042020c3398068837b0674010859d0379067601080830ce606741c685ac833b067401080830ce611c42b787db0022203c2d185d11042199c3d2872703a22184747819f02da33520dec7db101e067c1b68cd4833b216c435880f04d6008404186730ade21bc3608862810700843ed880f016a02cc052805700aa004c00f8dd707d633d40db83b90daa09ac36881d506da1b7c041859f15f6215c73a86c281070fac00f80211bae015436f8b6900ae1f6c67a80b3014a06dc376816316a200e40a6880f016a004c1dc86d504d2098404186b30de201645d7826b0da207541b6884f04be06742b782ad0b5221a4143853d0d4a077415f81bd1d1219fc21646ed9bae1f6c1f580b50166015c02a8cf507721b5436880a5036e13440b7838305691b7e3ed83eb016a02cc02b805519ea0ee436a805904f207b40908cb88dab015c02a8bc50da7273466343eb87d61f6c05a80b300ae0ee436986d50db704bc0948c788dab015c02a90208da71f6c00f80211bae407c00980b3014a0fac0db84d1101e09ac36881d506da1b4c434859f054e1ffa369c80f04d61f6c23e8483204a3d8441946d1901e098413580210b4607443fa43eb8fb6015c02a83eb0da117fe02b805519e909e602c805719f6342a010c7db002202d405980a500b20154009801f0bfe09e40ea8c810daa1b6c0db850309a21b7c36980211042163c40f86911fb5008664780208dbf17fc008880f04d609843f583fd0fe91b6e02a80a5016a17fc13c805919021f6c02b8b9b205e047c36b81ef21311b5600f80130bfe016405280b504f207543ed8011101e015c83a82a715f21b5424e87fd103a218484e88168dab183400886d50042208a36ac055014a02d42ff827900b232043ed8057173604b467a460d9c72126431c87b48bff17fc30685d50daa02d405983b90fb6015c02a86d11e2a33d236ac80f0fb6067c2ff85d502da0ff466a460d8bfe17543ed8011101e016402a83fd1c0e2e6c0cf816d0fc117fe3ed80b5014a016402a82810bfe18340e8884f19021b5443485890dae381c5cd46d780ae))))) (q (q (q (ReplayFast.packedGroup 6 0x3f5c12b40e98b3203a221bcfd7086d19ee2658f6e8bc718fc2f145ff8b3a1a920c0c5cb0301018e2618062848318ec2ff41ff8b8207fa080c03d020103ee33d80fa8017090400546a7825e1a9a1acc4bf06b12186593811a90bf0af44db485b90f20af44474835906a24d415e899290b321644c782bd1261216615c82bb123908762ea821c907b0d845fb48219b7e372c1b08bf488872334261888682d7110c0b5481f88562f92406c1211a3d1fd656584c112d51fae81c85288f3f378c3c447979a7e339c6b2879717e115362a68963097625222a6c4bd09862a5a215c32102eb0dcc64540938f3e074442887f502ea1e7c40f854d0b1e01ac0ba879f012621442b78821191e218440687eb1bbe1e6c3a2883d113a247c21589c0907b214404982bd12f500460e68010903f01ac223421f860e087a406c957057a26e2077c63f01de3b72232c49108c9024e2c780928fe303a483f907a8fc7231c23e8a868f8f2eac41e42578fc640da049c257012605d4035865f078d1d560a28788878f135415685870d2a06cc74c881f0d1602241e3425790a2095c45788511172120c0ba83f510d619dc428885b0c961ef43e3891a81a7089c069425780d6197c12b82ac86f32acc25f8ad684af024c0ba854d10a220341bc867710a22164434864b090601ac32f87f120d212fc12b85d71db60ab22a6c1b303a607446ba89c4868700b417f834284af15f455340939226095c049437990a215f458a4257991e05d2049c9130fe221440ba806b13fe024c444895712e6217c24186771aea137c834409380d621444ff89130fe20de412b880d0982120c07b8edd01261d5212bc9130fe221440ba806b0ade35d443782570a9921be42884df00d627fc437437992261fc4428817500d615bc48388dd10d219dc260837911d6095e074907b04ae2e023f8c85102ea249c0e887f0924f35d40e889aa8127024c3cd491b8b122a82489c8510b122c4245cc58911f922be2c48ac690df1f9c834486b90a21624584485f8b1e217a434c57d1205218e25f887c88cb106427084648a9b153455d848311d51aae3558955097e2522355c4c109862a2a26fc6ab09bd218683d80e904ae3b1242fc57d12d92166035885890b701ac2c48a0290b315f450448579106130c46544df951a130c4ab44478cbe0ab2168c2b1168a0b420d0c44704362d120a3c2b1056608140a380be82a7068426f81531a41208e323882290a30ff40ba484f862a3dc2424cacb09062402421cacf09062412420c84112360ae4497484185760af44c6483f829240f241ec3e108cd1d1e2b383e1095e18e43a34837906e256c25f894e906f13042618a90906b0aec15c892286730f5c19c48338b862c32418d083068520ae1888a208f9719dc4bb40e98cae03a20bac1750f95208e324864b13f11a862ce82ec886f13547e88437087105d62c988230d4232440ba41dd83ba26642e18a6e9053176c782436386c62f3a400c0d501211a8635088009047163c541482192fe0af4493481f808e3a62355c4c1097e252a350c6a10b26296a350c1750d5616541838e570b261a82355c1cd1f9e165402485130cae1aaa350ca630d42250a40ec0b905962862355c2fb0d55206e2ea822f06da024240bc3bf065517a62f4834f0acd203e2668010901b15f456647f18afa1fc2401c04502e11ffe01785171fdd1fc63ff87f087cf10741f345d98bb23d123b0cf2907c21d823ffc5bd0b92274a3f3c67716411f8e20a8437882e0e4a035c4370fea10dc3cf8fcf0ade07443f187ff0fce07840e9880300d638ba401c1e30eca0fbc2f947e38ade144c7e785a309161f8a400c58f0b262a0a3ffc6590ade0d343b2901107de41623fecf2907160e823f3c5130cb240442b2834b0fcd1fae23a84830fd51fde05c80a704f91fd62c7857d16351fc658a85c313a91fae2c788ea8fcf196483780ff00262c623f1c65903321f8a3d6c51306521eb23f1c76520221f860f185f289170f6c1ef8764886f0ff43cf87e10f960fcc20185d10ade41447e786590b2a144c02487e3017e10dc1f481e10f5910de208848b086d1f863cf87cb0b2a1f8417c8f9a8fc3144c2b783f90fc1079e0f38c15208d1f9667a821111191f8e32c85eb03c615921f3c65b07cd1f8677d90308fb710cc31e47d9812208ba3e7c3930a2a168a3e5c5931a211f1e25f90688f730e546b047af805a006c0ea47058b12164c38247ad86e63e623d1c2cd059e02fa3cfc17507fa1bf23bfcf4305650a463bf829114dd1e1e26a863b087105d62c9817481df0aec077446f8c76156423746e58576067c372477f85221704525461f8d121a1c30f4775890a298a11fc23f08ea11f4470476387b60662077c0f701dd1bf62c486fc8bcf04442f3476189c23d9210cc5cf04311396262850909ca0e323a3c63b0ac91cf6159873b9e860a8a39cc1e11ffd1c6e26a8f608dff19dc58646fd8b1e2c42359c41b0d65139e37f86fd127909e613c84e7148d1ab62ce82b08587120c16141df94ea077c38d879b0d5a29fa39bc3110a511cb62458f688e5713147a247298d2a39f2007c0bb001d087e26b821e83bf29d40ef8a828e37198c32589ee8e3319046524717a1721fba36ac6d5062d1c2602483728e0b15f453646e18dc2129a381c37308711bfe25e84c314911bf625d89368deb) (q (ReplayFast.packedGroup 6 0x34266843d0dea09721bad09b170d0cee34983f30806140c78686a086530e64197425d9c5e207434e407f899a0032008c2ab054a01fc0148119002209740e681cb037e07040b481df133a0ac438e8a8104ca0b848178b9a84bb01fc15581cd0b61004603f81cd002225e43774011801a160400682ab00fe07342d8813d03960a9423884cd1e8a0cec21e85bb10620044351882304ba19843e6879b16221dac8218575162901fe00685951f9e01241b987b5001a1654024843506ea0ca438081d5054a1a5477582230452071438e807e8653165400683291f9e14e41b987b50e03003421a8f4486eb0aac1ba45fb970e0a245d845959f9e003440780170036165421d85fb087d16560068fcf101e074c0e785950d4700342668f450bba1a547e783fb07da140c350459585c200347e7880f039e343c158401185a6004440c435781261c020b4c1df11850596693877e81c71a5417640699112220c445887710fe192c0b440359aca2fc40928d1e801b071c0068035121223b400688db01c60aac19f803512520d5c25a82a50d8e071440e8e2f0e3a381c30c81650d46174c27b87470c56339c5f88069120d0d5e77683db06ae16543d7492980920214484c5d11c0d241e19f88c3117622dc45a89eb04bd1b4e48381ed0da5241e65c812119fd23b601a800d11d3184470348db801a00d42ea8e06801b00d47e7800d04e71a4c17680c788060fcc2ce403399ce36246b28bf118da35fc6cf81bb02aa00cc063400d806a0b84139800d0561226e428894090d3088415a430988e2363c80b88ec853f24a45d74035838e00d452f80e305a621a4155873516722cec5f882a51032339c0348907110e22fc47488db098219241848169053e23ec0e8889a90d300d4169856f055616c40e8853501063d14262881913561aac52f90530cce33343cd8745125e0af44bb473581261cd2382c909120e22fc46d88fb209605a2071c2ab093d021686a8330806b071c01a4069824221a201ac0e303a200d429c80831c663d1459380cf1c5d00d607181d103a601a432f833f0126127c01a8bf10cee0b4c15283a30e0a020c68f89ab012e31b404282791d06339c090815d10f502166dd84b51c2e373c1ed83ab080a037c6738d6519ea02124bcc3bf1db5038e34a80e300920cac1988ded21a9038e034865f067e024c24f803517e20a940ef81c5096a35fc77683db0f5e038c07081ed1b3d00d60348c8d0a6a381c034865f067e127c152870519ea323429a8f45098a074404181d3012e1a5429b8035164e3f7c1768e951c5a21f4067802b1dda25e243ec2111afa21ec43f830b10f925e634a82ed0cbe0cfc24f88c505923b144b9c5b312bf363c0f689299ae60d846bc490d9f9e108226ccf1509b21772380c701150123fe78f8e1f033100d62d881d101061e12019c035006600022d9cbb917e616cc5f5486b907a23b41af886a91db2ed45ef85b317ad21ae5f08be90b662eda41ecbed177616cc5fb474d98ba40b2296c69505ce14b4299c3dd0a110dd626685b10a663d12008c06905561d344358fcf0d2a13340e380110d160a9419d843f087a140c20a841710621bd41c985dd07520fec1da83c506e920c631d863910610dd63e988ed01423cc42758375049220f2476cc81173604ec0428249065a01845fb486b8e9a2d9c266886b0a723d12435c049099a071c34a868b077e177437780e704520dcc21c850305da3a5403fcb9b00fe04ea3a6c74d0b611e160708f268e9b133436cc5351e890cee21e833b0c7218ec1aa835107d202f45c040119f9e004409e43759b9a37142d98d86826b1e14541406995320aac24f806914c2250452c88c301ee0a9438289ed020a320a034c2ab093e04d4152806912222b643828af306ea041436c47058d2a046c85e80b9014e02ec0d682ed01c609f236ccc8301ee25f21bac08306e901a624f85910b621b643a6870500d10dd62c883748e9b16440348d1f10d604143a6486b925225cc502437592520dd44f8474d92be25cc5714069911623b447f84c100d11b6624f88df157a21ac4fa4135855624344bc8aef15aa03dc7f0874d0db20a94507810502690dd6030837492e7130407b830f1df230da4b6c30b0761206651f82ab16450dd626083748e6b29f42c88b1e826b018409a457181ee10c62b8850d09510dd618580f706ea1cd4218476189221d823e8cac1097a255a3e4c8190fa211e43e44963922e130c4d0494b914211f44e1494995ca11f448048e5890a11e447248cb952611f4465493d927a130c25d8918927b245425e89a4926316347cc491d89c23ca420c891c80c70c1c031417982f213d2497c9a9136e26fc71a899a925b01ec03b8c2e8a0f11d412f421f843e141a0ecc1d90e591fc62cc87f0924f13147ec8f2909c205241f085091db2119a48ec3e11b6922be31188af005d17b62c381cb08550f8e20983e30bd90ede2e185c111250c9619283b6923711c421b491385760ae443a48eb890628aa46ec4c5054100460e98010918f09ac50848b984c22702131c2651311035e35f826301ad22be0a186bb0f11071672981c5056121be25e84bb129d21ae082886890c7130443148699a3e1c1608d90c303161a966738bf1025635920a3c023028d077e32f81de88df18dc23742dd89ae0b72315c7050c5503ee31280fa84af) (ReplayFast.packedGroup 6 0xc2c187894685d3173448a42e78cbe239436142e391d622ca170c627029d0b2e3e884c1097225920afc15f098212f44d9415f922e12e448c40a1833e057a03fc07f01410b262388467067d066e2e585cd1309054e0a9899102a6066a13bc0b904162d12086c3110c62043204ec3470139065e5d58789032e0aca139cf5105a1091e7038f34847b345c5c283611a3508d65798911020a284a043c08713be17144e740c7818e0dd45b6422b97a635540958cce8393100c35f40e384560724071422b9b4a2f341b28da680ff01fc2e2889883930dac1ae8bce836b17142e6891e835302f470441a58a1a14920cdc2bb124105f60cd85cb0b9a26820b9c17302fa2b220cdc9b50b9e2a220bec30b061e2a8a0b9c30d061e2a3a0b4c5cd19b1059e320864311b1054e15e82b91265053e3208e8c8277244c42d40e397a20d846d540cb89061f8a062c14105960aca050c07f1139021e2e485cd161d01fe2e485cd11f900360e3800c80d33c7c23540338a6e16b2006c03303920032019c033001a26c40348e9904561e12034c4d11e190146673880d17e100ce019800d09a21a5481582b680670144593800d00663c543948fcf05921364006822d1d310146006803309a23f3c19d4033801a3f3c0d984d10d2a1ca428483dd00fe066c16483ea8023185c2d8400d801a00441748ded00220b8483e82b0801b00340088389002200343c284fb1e190036050808700d2004417082e71f9e0aac152800d08822d9c29686891ca2074c0e681d10a621a8c3c28e010c1e32d427783f31966119c13b8d0f175605cc01988c5018a01444cf40c58f2e084444d4033806613ac5a18365035100ce108803320c6031442886a0818b013469f8d891aca36bc6e7823d01920eca050c00d1f9e01a404381cd03a61a8c0e8801105d21e147ed903107e613bc28a83531b09021e00882a51ca201a4170800d01c20ac4159821b048e02845d583b90f5e183c2798f1b08cd01a60088fcf0556003403481d3039a1a8c30d85ae81070af40408d1280d300441558b96806716cc06240118022020c15281c501c6140c1558033027a038c175806900220a94006903f010e04ec76d8ded0d8e3b6417181ad08820efc27b83b51e52052c065836b1aee07b46ca413b855604f417582e3054a2f4c5b68bf11bda1b1c76c8b870bf6048c45140cb97e2367c6d78d7f1b9e374468f8d3f01960f3c3d34125978a07bc5d740e3824a038a063c0c7075d04960088fcf07f60fb42ce40c782560494643406980d2020c00840c596d22e545d78bb916a206945e84069855616c4019c10f002301a40e681d30066003400881b51f9e0aac15286a30fa624242818e07080a14e41ed8357012f12d462e83690e99021e0e2816880d3003400881b5054a140c034817d1756390a034c011035a13fc281800d0d2a0a9476f89270d8e052c7214033802213fc36c82ab11d216c2008c69505da00cc0e8800d05560a9472981d3012e3f3c0e686a300d21104062903d1756031c78a84f10a7214bc22b832d06ae004404986b90d41004600886b91119004641084e90022021c1b084d71a39021e0438ba4818f00347e7869505da00cc0e981cd03a21a8c03482ab054a394c0628b271c5a32d44938fdf065a0d5c15a814b005638cc78d8c5d096a21ac39a874c818b1a542e88d1480d300347e7803303a6073435182ab04e616ba028c051168206a40a98001193e150c0408a4c80a324e4241894080671acc1558fcf0d2a0bb4063813d054a003465a8e5302d20cac2208801006613c4034859508a6116422d8bab104218f47ec816702762e6c03080c502f62f245d88b9917da08d402883b280d332d4380403390020a94155800d196a1a541768e530d663f3c0638169027a249c0198bab196a0cac034814f09d71eec240848515b101a66738d6517e204ac43e40339fbe2c9c65a8169027a0cac2ca817f00d2101406a85f1083a03d4157803301fe1c14275836b107917c60a58153168607b42f84595990216541ba47099c5e077e40e861882d305a40ef8c8114b203dc4a0470180d21ae635c8c808ad3115c2b4414f829e1bbe1b58b428d670aac2d8869505da3f3c06346a38a261a4a1abc32d026a0d5c6d18bf703da3602350c57f12dd1a7645181db12091a4e6a086b3005d15d60aa888c81fb039407e44d78242135c2ba45958b2a04840958ced03da33ba2cac595194607b46504595a05e04940f68c74810f40bc2ca811f170a2dfc5ba8b7d17122cfc1e980868b2b00045ad8b6f16c62d941ea808799be1ccc0434575994e0d8465444d78256049463e836118fd05f627b817d080910e655c89bb0902227a1cdc02b066100466ad8bdd024a3462006c2ab001a07240068011093e3a641cd825703a2011a1cdc00d0022127c26a8e990d2a3f3c1cd8eeb21ad0e6e26a86f50dd10e6612e832b01ce1bbc3848438856f1ba474c40118d2a00343d8800d00220adc1ee807f880a035474c4011802201fc155800d093e40ec72b836d21ad097626a84d70655004603f80110556003424f8fd703663a6437a88031a6901fe00886931dbe003440e8e2f028a0e6c15b401189a200360e3800d00221a4c12e807f086a3f6c006825d00fe10d4008869307f23b7c86b407f84ba01240088693001a01fc21c841507323f6c197425d9f9e))) (q (q (ReplayFast.packedGroup 6 0x182a334c4fb1dbd10a686b84cd1dbd0cce45d88bd0aee0cca1cfc617012d0e6657d83558c220eba12ec25d17210cce0c688bb116e22f419988b484bb10a4097812316f5046653a86bf14a5023e18b8a74810b003c00682ad0b56023c08c804902d61ebc04281d503860e7c71b86390ab505ae02481cb02d619c43368c2d0dad05ae12e8399064e30b43348ef48233023c00785ab001a0ab40e38119075e049657d8503024a08b479a412595f6140c79a83c50dd1046604781191756046c05c80bb02d50466047800f0232003409282ac826b135437a41258fa6049457d84d1045a140c0b84125838e16ac0068afb045204d402888bb0d0e230208cc00f038e003436388c506aa04642d587d3001a09ec2818051990201440928123025e2de40f78b74824b1b4c092433583de2f12028c051024604bc5c3408f801e0034156808f00920cd419580851dea176c33483bd0d150e7e33687da87371a3c6f64389802e0e6a1aac7d304f61b1c462811906a90cd6006800f0b561834156408f801e0034156808f0ce219b40bb8389066a046408d86c71bda2c9a19ac1c70b563c5427d8503066a1f4c063839f1dd608a4136439f838e1f4c2d5800d04f60e7c158838304d90e7e13d81a905b210141e2826c871305940e387d3001a1a64462850307120d52181c303073d092e158824b05a11a660e387d304f6231428183558b56047a19ac5910afe162c581408f801e0034156868f001a0ab42d581c7075e023c1aa8ded038e0034462833510c21b3a343c8a50d3222fa1aac1c70b56003436387af02320d5404b88c50d9e00340c88272866b00340468ed6811f10ec21f86390d0e19d2007c00d055a023c19a800e84db1ae41368876866b174419a81d1039a0ef46488e3304ee033c81e45d78d72047c43d408f83a20034156800d04e602a405e84050d1e175a007c00d055a0744007808f0ce21b1457d85d10dbe09ca047c00d055a023c007800d055a1a3c0e8800d0d8a1ba426881711dae02f4139400f801a0ab4007866d0f3d1e9e2e88f148f3f07440e681d31e2a14bc3d8400f801a0ab4007808f8b421a347bc9030801f074c0e681c7001a0ab4047844b012e19ac337852b0a6a18f4210868b0f3e029c007408f801a074413d81d3039a1e9c3e987d1038e065c13980a903221b3c43d808f0d711f4600681cd03a60ab4335852b0f6318f421084d68f4f0dcc21d45d78bae37aa1b3c36711211b3e67a88a718e624ec0cf86ce88e72254239889686d309ac45c40eb96be048c075426d910a09b4440411f86d2031c6408b9b03e607bc08f8b748f2f005c77a433d918a241419e88ee8f1f09847254785943629444a0899d04c208623bfc5c91f8242323bac15b0b5209c413d832d0492368a2a8c40b03010cce32084bf06650c9e2a88327087d156e778832f08750f2670b855b0791148628686410a422d5c3b8862f1a890f4655a831115b109f607080bf07e609f203dc41d07a101de03d8077045d1d362238735801a0ff439a474788261faa39ac03b0e6a016634a84d100b11cd6394803b0a3e1344399c5dd1e891cae5d58468829f17340a7403b8076111a394c3f5001900ee00683f50075069618381a48077147c01d405794760aec4b8403b8b12111c02b803b13e6192c6fb87098a1e2aba02bc5f10f7900ee223858900ae192c00685cb0076198c287879b0ed614a418383110e120b8439481cb039e2b4c43381748e53003440e8e2f0c32202c42f89548e131aac405854c80af17c400687090396073c403817500ad1c262ee872b0e111c764248ccc8e0b0b341c647018576250a283c6490a0d0d1e39683471ff11bb60408fe689c7218c271887e898f258c25f84c112290f8e26383e287cf00ac1f340b3882a02ca36ac10f0da905ae268816a8dc3029c40d46d988321ff2161c4c105850ce625e86e0848b091419c41a19f9e0682368c4370da1029612580a4830312fc0c046c384ca0862170c0fb05c2150235fc311061a296a35ac17d090605a666e816919751ace359847d08f22312359c77511dd1ab60f082a281971f8c065847511911a8e0ed8ace846308c456746a184121ab2318c69118e1183e7dc8f8a8c13412466640ef890603ba118c9f715ae08c4569425f84ca180202bc92b13ee228c02b84830c4e097a2fdca8f010226ea2f8c3fd001917960f88d6c8b870bec19045958c12025a2a3c547208114b666688870b8621d228ac4c3029d13ce17d873089d7378c6af846884e3179452085e504e1084e15c8213219a353210ac26504290b1e2e482c689af40f413b8de2896b0ad45a28618894f287c51e839514650c8670c8f2286273f5c37a832106261bb2069c04501a511ae1e3800c88b70e54568445395ce076c4fd43c39e122ab2138c265132109462ea80a904e209443ec83c3045d0fee1fd8967097625321fdc4c3097a2a6a1eec3dd12a2103c4a943ed8c7e1e3a118c6c91eda08c21f5c35b00190f76205840912b90cce18883328773073428b884e84db0cf413642c784ca0b1a1d9c3b3113a171c44943b38b9e17244674377872a129a0b9c6b50b7e33f205ac173016908ce1ca8376840708cc1018000875f112c04b4375899a140c21f4369a05e328c5ce812119dd0d5e62b8b5103da310213fc2fb04fd0d1e2858f5a86773d7475f8f2885d7) (ReplayFast.packedGroup 6 0x3dc0dc4055a0be054c02a88c311be0c2c8274055a0be054c02a8a2914b226ec130819f00c20b7c5958e6880ab417c0a980548763234454d8055151d07c682981f1012a0ec422d84a3087223445288481151d128e47a8ac3090229a222dc88b128212044ac4439894610e4040845b11be190c4b6445b80c2120422d8b4e8947230c4ce8a7d1436067c040839518690ec682f815307f6414c23983b1118629a453e8a511436067c3dc43b1a0be414c25183b111a2015454d43b18c86414c1858f970762271a251c8df0bf601845a8447387f625044b3894d210a25620e4c3fd039111b62e886911c05117683a83fd04c50dbe26185cf0d350d8e1b1836f06ca36b21b1c36317a509a6348826884130824805444d805220fa219cd9b1af607b45f344298382082c6878cc4881b120c1cb43e98126332a1f2cf030de6132210fc40b043d0f1637e8666876b284450585e1141901b6036824a875f133c7bd432986523eb21d5c2bb08d90ea62f0826b0bf90e667cc90068683191c1a04023804600a42f3437f8d4627da19acbaf066a2fc21b4c3ab09e90d9e1ed837f0f5107d6132871681eb07d43f7408d811a06443058ed101e90d5e2e48bdb212a37c21aac14310d23f12064c0c90d2d0d0e2de85c7149d0d063278a1286672b0c54d830b14d10c265f18d5d0256336a182c43306610bbe41989d085a3003422342c78b92423214fcee504c50a06531864d0c5629e453a8a7f150a14342df8df684db183c39e4263854e00e2129c58f058d08f63c7823c849b18e435641998976066211eca3704ca262a114c6b30e5a2a7a10dc06b1509084e00682ac83e336cc75741ef997e07bc0f981f11ad107be5de81ef175104a604981288377104c64541298e9a19641fc874d09aa147c7eb8129001e03440a0900b071a1b52094cfd7039604d40e78373060e3914238863d0a1604a20c7c6070c0504a66138666824f3e24763411980d60b82007c3fd001d011609381291749010622e87a8801f003c308816c801f003c0e084d10d223f6c30a801b009201040228803031e0abc27c8f51017a094c27b85030b020fe433d869109a23f6c2fc81bb0a3a14f408c82130126299c6e98c6d17e237446d7806f009a030c12242138d2213447ed8b1315b21db418b41bb9ea606a408cca85153e04620d4cf1b012d068e0c78614801f395c30a82a7008a134479a85031c82185c83a800e833316f46f4875b0e7e0eb20bcc2bd0efd05de3218f7c824b0c7c12b409181220494447408f8172023a0b5ccf518e605ac1a0812d16e505ae63983e516b1049613582611139047608e826b04ca261a08ec9b904c2289a048c26504c222c2047c0a7050100e600682ad001e00e4289859702ed00e600682ad0072003c048811d18521944092804902d6075476781c3011d049681b863b02ed047626a866f0ce61a2c7228613082a012408e40eba19e38f42b34091801a0ab4007865118b2024401c868f024a19d2048c00d055a19cc337800f0b3600e46148165038a071c328800d15f613440c381990ec603ac0d482d90d7602fc202844d00fa1d54758825905ba0ed4048817912e623ea075c763001a061c0e390d905620acc11181411d6217740d78901012301840758bc517062fbc5f18449012103ae03088a708f60da4075419995f6134400681a303520b6435d875509da093403e819883470ac411185dd033306bc53a4187845209ea0bbc6510c7a023c4188b81017a066201cc00d055a003c3288763001e00341568651007219cc3388177106207142b3906f219e0ac42068e3c82ef00340e285670bd619a4139411994ea29fc52d8119094629aa01cc00d055a003c3288e37001a0ab4337800f0b2e00e41778581082a1334024868b023b0efc197409186d2098c5164039801a0ab4337800f0b2e15bc0e38e410ca205940e2803904f61ebc7d68091057e06a416c8199080a133c3458273139638b407f83c5076a0644367811d02ee05e434c829f12be06ec5e28b6916a216cc6334179914e297c2398261061105de0bb895f177105de453847304c2084a048c7af1f5a003413d81c5038e0acc158838301220ea413980bd0322066436788c501c62a6434c835702f2068a048cb270c32177463840398b2e3904328800d073600e40d482d9080900e60068091039e3bd40e281c70562086c111868b02ee13fc3b184ef01c600e40c18187047905de4628e070d9d047645283671181023e31e834307d1021605e8eac801f3f3c00682ad001e0214346811d1a12023c18284d521ae126421f408f823a0214007800d055a023c3368176811f021400682ad023a3424007832b038e0e64042811d001e2a6404741779a1213441b680d10d8e1ebc0a284230641047600682ad023a19b40bb867302ca071c3e98085021e0b44400850309f63c3408f826c85a3003c042811d001a0ab433981650d0e00340878091038e1f4c27d8f0d0bad02461c1809101520b4208ec00d055a0214346800f06660474214858106670214007800d055a0ccc19583bd21650cce0b281c70fa60034042810f08960ccc1d783551002186c70386cf1532068c1ab85750d3100e6367820d1532068c1ab80390ae61a666ac8d5d06c22e8a199c085021e05940e3800f001a1a1c367887b114a0aec1994687801a02340c88fe901be)) (q (ReplayFast.packedGroup 6 0x2eac04c80fd189a13e469283e1188231bc2a18c6481fb01bc03980fd188e306427c8123187a076c3e140fd884e20e204cc07500de317c6358c1d024603f2002c099000a01bc0398b47189a1a9c623421f8132001403880751a7a2e4c64b86a71a6d06e610f81b900c21f1413087be837301d40378073169e2d1c0dc83d9171e2d4c3088404843f01d4037807307c2312c5a784f903da30fa0f5c07500de314462a8b4906c20f84629417780de01cc0c688090fda205440982b904c232640bb401f855621c2001c003054e2c72001c23f003e07ac3d287270f361c2c00189d71a9a0afc15881fd13ae003c3c18b1a83d701ac331866714f611c47238842803f01ac7e7801f03d6198c3338b0714f611c43e783e70702210a0f5c7a50e4e000c11f897113ae098416f8904803f0a94001884100d625c44eb85cd05c212f42608af7159e076453d90d1162d000e0f58aa900d6000c0f5821f054a03ec12185cb00ae007c4b842438c4e407402b89710b96145210fc1d1160d07ae0018971054a015c11f8905033e07ac3d28727204e043c58d41eb920a01ac6f2866715d232d4421400383a207ac121800315ee2b3c421810f09720f1410f879a848701ac0e88b07120a2aa42e581bd159e32d401b84d515d229ec183835508fa00241898a7883d7073c0e8806b1f9e132c0a28f75160e0d540f58207083e1d0c75f839d05ee3fbc554803715d2141c567423f854a28ea0f5c75f005d06167e781eb005d011632d811100f60abc1514035806a01140c242118a1a15dc0a7417382e607448264203840615dc2bd88fc840723e42c2890283d7070474d8e30817b07ac05e90a6832706dc8548508830b2e1c0988cf682532eac178846681bb10646f140cb84061bbc10840b7803a234a059c29106860154541404b88e208fc02580b30b01012e05b804b047e1acc065847d0fbe17b2065c8470bd9012e28786770096024c4a5814f12961d3415c82a5116611f451740b7921611f4576404b847e037402540b392920c7c359404b80960b9c0c984bb019611c40c280b308fa2a52059c093119a232432482431995012e0658471030a090c238818501960b9c1fa80b7090a11e43a687c9064e02cc28f867d0cbe012c47381290f0e196436042e7819611c40c2830b07ea10dc173430b819611c40c28437032612ec4654243860e184a0c9c1930126027c331879b0ed6410c56e847d11e5064e065818512362b6c23e88f08197235c25d88d5019506160c2819308fa223425e847d11ed064e0c28961097a2b820c2c6b308e2061423e8649047e1fcc18d8307063e110c1f48856830b11c47bb896109822afa09ac13520422f1209ac6db0da504066858121178903f6213810109121d4c36540e5854e2c2c185405f950609948484041857639a416f403d8ba2175430c40379fae04d2005c35b04c60a9c22090750926194c01e8d8f07b600dc6c8846b19823c7c6b5812f06ce3c6c020854b0832117c29e8d931b2e017c68283d70486002c7af8d8b1a620d140c984ea806f0f6c1ad82630ca61104153803706d611ac6638f1f1ada0d9c78d80410a96117c2cb8d9d1b42342c1eb8243030a048407280fd00be0c3c3ea872e807b11041ad8bc5177e0d745af8bc1007a109c1ed8f1f06ce010422f8bc716f240840c280fc88d7154c3e9445d8ca2393222dc6411c4110ae266842b087d10e60358662876f09ac1db43a98b7a15ec1d440f58aee098407a442f8932184c1c3860c806300c43094023802e008a182c64b04a50be617c830488530f6c740432789aa0c9a1e7c2a508d50c4e26a8312875b12ec1d643b185720ec21e5c51b0e710ee605786a080d3106c03443b78b8e18021d6c5c10759028615d80a0876317247aa436f8b060bf21afc1d30771043625f810c81df0aec0774333854e0eec185d07500710b3616e86c514e905fe249817e85531f5c5d8421f8e8a1d5c10f427d8b823eea08dc7f7023508ae0638295045508ee6868bc902423322109c5b1039a074c10985af20ee14ac0e88fcf0abe19648388e2f0e7603cc16688ff1d8a15b20f8cfcf0dad079e04282a883930af41b741b996960d7c5a641a7854a1cd209bc5a520e901562e8863107f2395c02a813707fa15bc64881a703720744829854d14ae18220dcc00d03a221620d3c1a71cae01541fc81370a5632442d0856f03920ff44848691001a111c2e881d1039a074c33b863f0d163f3c717855f096e357c333849f0d9e1e6c1db813b0ecd069e02a81370a6e0ff4114413780aa16841fc8ab5034e32441fc80550b42437c1fe8e5715b225f4185800d148a24443b685ef01ee067c09b41a780aa16841fe8a8482a3116c21787ba80ab117402a40c392ea259c1ca894c80ab0ff41fc8e5700aa024c0e880951922030c3d38a9f18d9030e1fc8055039a1a442e881c901260ff400684471cae07446488f6320ee079c21481d320a6242434584b701860544063829d1e3a1e9c11486a482a3024c09d87bb0a59030e0378287039211b41fc89090ba205445d28d471ace352c65780c30476069c6af80c719ee13a464283cb079e1f046b1415187fa00340e4815502a22db465e8c9d00f207b466486f3201609f202ac3fd1cae07241fc89090ba21a447c983fb20a600340e8815320be07c423884730762015447a8ac30666) (ReplayFast.packedGroup 6 0x272c138823d027e0242062cd951b3e0dac5e440a38d22187c1608edf001d027e22c84570ab22c6203ec54f0aa6117c58c4045808a0f6c03e8fcf017d01f67768f1b008a01ec04c807d022641c458c407d87b601f403b80bf02262c640f08559039e1a4a04ccfcf001a011404c8f2d07ca402a04cc07b1e363bb404f8ff71786117c1268098813f3c6c776851b0ab22c640888099839e00ba03dc04507b63f3c3d1405d8d26144c0ea404581c2037c06a80a7038e3c6c77682a7050e026404f8029002e1074088836720ee2c6415f81d5008a01ec28c820d196a08bc02e803d0bb604f41158c810d7217dc175887e813f02640518f1b1dda027c498845108be028c77682a70f9e031204fc099039e028c77687cf0032029c0548f1b054e027c58c80c5041e1362062c0e101be03540e38eed1ed205ac488806b018a1ae44ed8f3502a1031620185b0813f0a5410582b081333c6c776855917863d7414980df01aa029c1598f350295010e51c882b145500862bd82c68017027c58082a7001627245008099146a0314535884d00862bd401085ed1589010e00581d11391002e5008099146a027c580800b00862bdc0ed80f500aa2bd206cc1cf06e5027e04f80d915fe036c51a826b1f9a1e6c3d2870b0e4e03f40e889c905ae42543c140fd81b6036457f858f146a09ac04f8af50b8a3e0a06dc2a50132280206cc0db018b03f457a80d91602164c06286670f361dac8218afc81fb03645808593018a199c3d086f906b623dc030800d03a228d478589c881b30d6c00680d901fa07444e48043001503f61ad8af507d628d40108ac5196a098a06cceb915ee03641ad82a71402053457f40d98d1a03f406c8af515ee15fc062835b054e28040ed800d146a071c010803905522b143298673082242c45d740fd95ee036457a850d02c203f44e44161818a17542ed8aff06de2a7207ecaf701b22bd4286857f018a03f457f85d305fa2a7207ec7ef0ee61bec86540d986b6003406c81d101f9053657e83a9001a28d206cc8f700c22bdc2bf835b0d1a17442d081c701b20a1c31040d9854e2802062c35b11ee22a423d8ac5196a2b82010c0211602058454e831115fa027c1f44021818a109428f802114d60c3c2c5817502c625a4535868d11ee01843398eff0656071c5ee4021818a008418880d88043031424a8ae1029a12747208af70a1a15dc47b80210a4905d6062830f02c605d43a4876f19e22bf20bac471061e42dc47b41638b1639041538af7140214340ed85250ee61bec75c81f682c30fe4062414d818a10941fc88e2818b2bfc0628b010b8a23dc2419096818b414c57f826b0b8a03140a68968818b031434782dc829b0aec146871f05be23da07ec00b1391031657f858504d62a7418885c50dd5002e51a820d04f62bfc13082a71402002c57b83a915f9002e47b85c907760ccc535856f0b2e018457a81fb0dee1dac0e38529060e002a04cc09905562c0204cc2870e6a2bd40e889c90132031457b857d01fa015457f40fd84ca3a4436440c581320a1c39a8af5039a00342cc87f115c2071447b8165020a024c6804099801a192c143873515ea076c57b8d7503ae03a4570859903a227240e681d3109a05d402a8ac511c62bfc204847504a609942c786c90bbe3f0c3d087990ace1be43a7833703f6113c09088f680eb01d40f681f31afd01d62f28d9e80e73c6413d407183b6228a037c2230c29019e7e581b30d2a003406283ff07de16742ff82ec808f0f0c02a8ab0807f190c77940378572084201ac03513b610cc462836306ca0b544564005800a219200fc307006d001601f80050126007a01fc865000a00fc1698447012601c4023877d0f021e743ae84390cce214c314864708e2012c42e8067105a37a448e884a80cf11c40028d7500ce209423f8838808f001401f82d3088e01d40378073008e16f442985b90c4e10e43cd870b076207443fc404790da0154429403f902200140d38853013200fc2fc8047000a2014364886c807f204401f8099000a0a9439a885281330154436403f9022011c002873510a607443fc879b0e16172401f4047854a204201fc06f00e6085200fd0431f0a3d3a002c01f1022001401f87f8800b001415d807100de01cc13080470132085c33e81610dce1c947474047808e001204cc70f0e463a3a002c0050fd100fe01f8005003e01c403a806f10961fa440882bb01fa20e4205809881fb21c400287e9003e204415d803f109601c403a806f099a123c422840f01330ce4023c19f0fb9010e2cd8332807f00143f4801f10220aec438807500e61a3c262839b205620b44298865098632da002c8710d1e13440028eeb0d1e30b40378073007e0dec2da83e109b6010c25684ab0f56313c7a18c1708922112021cfdf0b6900fe1118afa800b1a3c00f8043000a1b1416e8852800b00142498262800b2bec2dd814d00e201cc3688177008e001401f8099043e08946978d2d06d62e3204cc03f09a20264720839f1a6a006c78d400595f616ec3688177008e13440a6806f02e200040d88cad000a0f940dc81ea8133134434781630a660672023c5390655010e00f83bb07ea0264830804709a201d4037807302e206c40218c4b169e3ee41f28c3f03da315204cc3bb07ea10bc42e849d06b60a9c268814d00de01cc374816f0002)))) (q (q (q (ReplayFast.packedGroup 6 0x87427380271436250452880b50576155a013c3f9000a294c00288c5001e00440e88a7500260fe410e800d004e237427381bd0b96285415d8118804f24e40de89368037001400680b3003604643808a1c8037286c4a0855d14f9004602a82a7000a23140068a75150a267c53f850f0021005e0028a750c82077400682e5031a005c08c8784802f001413c84e7049e32d432c8280802303c450e400f800a395c00881c706da003c1fc84d114ea231400b80d302e202941584017801e0ac418b829508e20142009c005054e086a008c36d001e3e2a004c6591ffe1f842b14005800a3c5400d82a7002e1a240138011002e002400d82a7000a004c278802f0c0a0f7c2f982590e0d009e02a85130a6a3ffc3b281e31d89006e00280170036009c2788d3b1f9e1f3a013c01b000a140c27d8035008a00640e081c3004e3d7479a84b4808b001400482a709f6140c01a81d510061ebc00d80130676135c1904035800a005c78a801b09e234ec28181cb0baa176c111822d164e0cec79a814b0569006e006800508e20a9c00d80350cce1e94393879b0ed6002424f84cd087a105c20a8013038e3f3c136800307261bd415f85ad06ea3c5411585bb11423e546a688aa806b002400282a7093e133421e8417082a006c00981c712223f3c1368393057e16b41ba822a802718e432d8012806733240958bc8805f159c2b182990c7611bc009ce9f093d00160e382a70012005c04b80050c221aba002c009054e004c0028bd916c6381c5cf812d04522442002c0090b0200cc0098017012e0a9c01a85b10b2a186c30b86110c62381427f8d8f09a2200400281510592357c0654005800a01340048017005e36c46698db918c236f4095817b07a6055411c80c8806b00cc0098009002e025c153800d03a2015429a827b006a381c6c78365012200bc0958cd28067004c0048017012e0a9c00683f9099e16c40e885350a560c9413d8e0720da168c19f802f17b2334c6c8812b0121004e0048017012e0a9c00680130b0201141fc84cf0b62074429a852b04f6381c83680330b46024419f8308808b00241538017012e004c2c0803500aa0fcc30b86110c6216b470284ff09a219644008303008a2f8c5d08b4d16ca05540a8404586d601846ae8cdb18ca371c6e1817b06d100d604b800d0b62079c0e885351c0e00cc0488271090a0c22019cd8f1781004e1ae83610012005c04b82a700260fe410940138012005c04b82a7002613441cf821280272da40048017012e0a9c006880116a200cc2d885af03ce2c9c0e881d3039a14d42958659178a381c0488cf50532004c2b68c450abd00ce00280530012005c04b82a70bf201542ca861b0c2e18442d68e0509fe2fcc5e2853d17de00bc11c83d5019a09140bd81550d2e038c14a8cf4805f002400b81c70d31009e2808f151dd63e7a012c5ad00aa16ba004c025004e005c32c8009053214dc8084027804e0096004829d05f60a540248c59004a0cbc269802f0092185415840278a62009c29b82a700363d1c00482a70532137400681d104f60a740e685390d6202b44398f15022e276c7fc8a66804f0154004829d05f61a44024832880130a9c7a38307004e18e4322865b006a0114019806f02d62444025800880df381c3da881680670a9c01386390cb6196401a80450c5600cc3228f47060e11c428180c7122200261d3800912010116022849f07f2087486b404587f21ed4195403583a214e415380270cb200cc14d82970cb63d1c006805504f600d415380270cb200cc14d865b1e8e005c24f84350d16141400d80c7067a10ca01ac017001a381c0b5803500d62442013c0450a6218f402281cd1f9e3d1c01382a7006601bc29c82411ec61ac424f833f01e60ef41e0816f1c0e1f92037c531009207347e783730c79011601382a718b2012417d832f09a618ac0198f47001a01147678ed505f210441df83f90eea01cc02589da808b316402482fb065e134c012802f8396176c78a8702804f01240138ef5004e005c0178049054e3b3c0ea90d70796146c26985b1031e15b2017c027004a3d1c0e581f101b200bc15f82a71de211c42ed905d1052043c27e850b1c4e04f41158044805f0a9c77884710bb62c640f18399021e13f4285854900dd0096024800d004a039c0ea84d30bb6383403b861d1259009e0e680271f9e1eb2013c531002e14dc7ff81e30ac6009c05880550be5009e29880170a6e158c0e686b11c6614c400b85371ffe078c29c848b077a15ac2f9401b80d615fc58e401780360bd43c88017005e009c13b903d089a03cc0a1863d0a621862017c3db00323f3c17a835306a2411420880c10661005e17a8791002e02ac1a98351039632d4013802f046e1e5a00bc2f50f22005c05d82cf1d3a051c1038026802f0bd41538fcf1e8e1e44006801705620ad40e881cb052a01243588389065e03cc0a1855b0c7a170c04684710a16153c087806f827a031c022c911074e10b448040179f9e081405f82f50f22081c013802f002e0bd40e8838300de170c1c4832f069e134c1e4402f9f9e03640e88796804f3f3c358401b805e00b4013802b00360bfc180855f1262112a017c2a7001a3bb478d81c700f6026403e809f008a02bc05c81e31632117c23181111fee41dc8228555005e142c12d80a3027a03140e7813d001a) (ReplayFast.packedGroup 6 0x197c02b82d1078e00ea02bc05b00ba172c03580170f361dac03f82a50a46142c7ca87eb096e18f4170865900ad01fe26a87ea80bb026402d8003008a20bc2f6405b8e9a026403580310a3e1ef400b879b0ed6016c291805d01321c2202ec0170f361dac035808a80b7005c3cd876b00d6410c569404988ca002a01ec4af0015000e0d38002806f192c4c0403187fa0112003c0350015000e018851f0c7e000c00383710016024c22381af002e269c3cd879d0ed60d1c04686bd20862a2a003c0490007000c65a8007001619e401d80170f361d14018851f0c7e00f402e87670b9600dc0be86b5072e05a201ec007001619e401d80170f361d14018851f0c7e00f425e810f006a116c7f5807f081a26e201ec007021e002c01d8031036a008c046815f012e0b2a003c0030076005c3cd876b00d6147c7ae8fd90a1604e40ec800704d2272c29140158c7e1d9c312862f0cee1f2c3ac82c31215001e01d80170f361b8c3b5806b0a3e148c33e85cb02fa066c0b4803701ee0282001c007002a104c266803b0a3e00f432c80170f361dac0358045000606945f24015800e147c00a81c10969001e01d80170f3601ac04c80fb013a016c5158007008a0ff404b84de813b00ec03580fb002e1e6c018851f0f26131c04e82c51126245413789a2813b05f4666409987ea011204bc0170f421a7c0358ddb1455023625084b90045016e0188425007601ac00b879b0ed6410c28f89a70d563ef2018c835088e005c3cd876b00d600c433f851f0d8e1ebc73d85230006142c32c863d00b6431c211405b888e19fc73d80030cb2005c3cd876b00d6148c2858fcf008a0d34717907107fa05042b6805b0e0e0e3202dc4470cb2005c3d287270f421a7c15f82930ada003c2ef8527148635344f04031811a011433f851f092e00542c480310cc61fcc3cd830700b502360228649106a1c6c77782b9138500560228497085600540ea40318cfe147c00c86630f361dac01886150969022e2e5873680fb0fd403b407b8572424c043810f094901de00680050559006e2098695001a207c24b838b00ee006c272407781520ee203acfd909c201ce36c8bab013901be07b8fe108ee04ca02fc78b0c01017625e84b91289014e0928044809b0af44e84041a0d601741d1403d9ff63b5201cc005007100de17489468067001402082630ca6124c01b90750d1e00cc01e841b083a013415f82b30d1604a406783af014e02ec214859b06a5013600680050082098c24981c7118a065c12e8ce302d500f60208263001a00140208653092641d431e819708c211a201bc03315f60102019c0410d12013454190b30066014c5294033807a29e402f804d15060104153805514ea00340c68033006e279202fc04d150617544cf4053809a2a0c2ea8689008212fc261805300be00cc4ca848f04c500ce0268a8300aa29d42b0803280bf00f40208a55053e24fa029c041054e27a414f8924807b01040268a8300aa29d40068e4108e20c5c15382010ca239042cd85d50d1242cc15382630bd243241d085690c76146c7d98277007a12bc22a80ea809b010402680530b2e29d42b78651001a287400282010d121a140c682630ce623140cb85470c7a326c203841914fe296c0058127097200444a182cd01ae294c0c08359072a04bc354405380820ccc026c00d143a00144f78a79075229fa024c04b011501160068005088d010600282d1150900d633c84bd0ecd00be03a8334804f14440ff40138026009664780048027015400985130cb200142cc8293202215941a580fe802701540e88005054a09ec2cc8d7503a607342898659002e1e6c035863f001e2cdc0128013106a26ac3b34013a0ee00146ba81d3039a144c32c84d101a2348c0798f430726108413f86b705fe004a012c8e3106e32542104023802e1e6c31f90530ecd005e0358667009632d401a8025020e01ac333802709061f7c0358667069a005c23880230de1009e035883b069a005c33384710046073c2c681cb0d25005e15284390c4e01ac3338017006a009c00588e3097228ac4de8a9f11c235d40788848804f01ac3338465153d005e0358667002e120c0224017806a009c0208017005e2b5a022c035004e010400b890f005f17240174041854a01ac333802705720b8a01ac4390c8e01ac4218666805f0a9400b84390c4a189c0358667004a003c1a683ed0bbe14fc0a78848804f01ac5558666803706b41c6401787fa0012009c1e30b32144c8188ec50ec9003e2fa826504d6264a002c0250026012c153800f000a084c00d810f00aa29d40458016803700140e88a75054e003c10985d50ade0a84087816d096e006a012c00514fe00140128a75054e003c2b790430ede1e845428667196a2a7a012c0250a26001441385a2804b0a9c012800f854e001410d8027001e00140098a83118a063401781d114ea171401a826b12860b7c00880ef0e3e12dc25e8a5b0ed61d1c0054035800a00ce0068a1c805f009c00981c7000a003c54188c5001a0b9413d805f17923324019812f0cce1e9439390271439009e002800d143a003c006802704f6061c1138246804f00140078a8304d6071c4628bc9047633240198299025e3544281807480270a9c0028a8480231714320826b0081003e002818d001a0a9c007801103a229d446e801307f2)) (q (ReplayFast.packedGroup 6 0x428c0114025968a2d7415a401f810209ec03a8b2f0431002602c8009017238ba004c0251f9e018406980090e0a0aca004c0610006074c7e7802501a6050c00487ff04120e32004c3ef0006323c0358fcf03a6050c28b8139004a1744030801f004e41dc32c859900123c7c060402780460264039802680c3019c156402593620ab40308025007612e4321867901260a9402682b9019e424a012c4d51f9e000c0e98257004a323c18c81cd001a22ba069c1ab02823fb2001c06701aa007c02280d3097619e404980a30c820164001804c81ab035403e804481ab018425d816d0096024c4d8804d04ce0ae433c80a30c820d5a069c4d100b202e40d182b4803f1a1402c801e8127016400b4061817238bc02cc02301aa016406b82af0172050409c8fcf03a2028c0698fa9064603640308cb5008a010420781990bda024a06cc36d0095034e0e880a301aa050c05c813906da01f406980610095035e06a814301ae034c02c82ac81af035405c813903a2028c158802303fa143c06c807d01ae1e043ae8de900890366205803a81af09f402240d5856a08843d940d386260012030c0450076025c03040d1811a0aca067c5bb02da027a066c1d10199009e0138044819b16a40ad80c700e60cb467540cb8816043201ec0b5017e02cc248803d0f8e002a064c0170b92012a063c0c7055600ec1558067014203dc01840c78be2133400683f50b0e323c6458639082e3f3c35881cb0e650186205819880b70d6c02d403380c200ca062c58b0065030e2c8803281831284211400b8962002a05fc4e1001502ee0a4800a8173051400540b5898a002a059c419001502c62e28682815f0aac1e740ad8af607d2055c4bb0465029e07b80a0813b01f401884c30089024e1868032806f3a5c01b408d814e02ac2ea863100160154051821d02da0a843488ded0be21b840fe802307fa021c046856f0c3e177c2db87810e820eb4022408d804602347f887690ef2372404e83ab012502ae05382cf04ea17c403640a78baa05b41508251041d029600880a080f70b7c0504003800601ea051c0031625011e00180468143000c488409f800605ca04ec003018502660018b1c812f000c1e840938006129a046c00307f5022e0018152810f000c05a407f8006021a03cc003046901d6001827080e7000c124406b80064372031c00321010176001887280b7000c243405780062902029c00313bd01360018a448097000c592404580062ad2020c00315e500ee0018ad88063000c4be402380062c8a00fc003035e1b14589401b8006284a00bc00313c50056015835f0f5d004e07084c8800f1fc40df80e88007026400181d1000e008c0018055008a1d8400982a5001e00544ee89e10af2275a00ac0070046011400181bb2092005c3cd80550c7e005452187e706f2423a00ac00300aa003c003801720921e8434f80930c01001e01184c5008a001c27080731f1d001e0018023098a111c2ec81d3000e000c02a8023098a111c2ec801b074607340e980450126012c330879b00621d147a285350a5e412432f8095106e00ec00a890d038a197400f83491246159c2ef8305125500ee4bd8af115ae3f8448740319f9e11341c9402380060744005800300aa00c400b80230f361fec4ee89af13c21dec1ca8bb313ae144c2d18012806300c415b8446806f06a401940238006015401182b9006e0a945214037802e1e8434f90490126097a011c00300624124011805311c500c6824800b006221bc011800b10de00c4001904920a6015404980370c7e150432589ff12561b0c4f94037806e24f42a040318016000c02a80930d0220d402281d3039a006c7e782a5008240f433181390f361d5c01d87f1009a0af401889bc809b002c1ee894f06ee25da01dc23100620af44bb897112f61784129403191421994491401f803e055c0ae8c390a0631b200fc00119ce05642818cae8037000c6478044800f3e0474c40038006007c4b5803b000e0764018800313a22c3401d800708221bfc31f800b00362a941ca8045091a018c21d401b80ae013401883f500360b4202bc03b000e12f40ec800a800f001c022401b802e1e7400186ff0c7e0bbc34d4007809600ec018801f07ea1ebc00d800707c5006e00183f5012a002c1d28b0d13a22a9424b8caa800f000c37f8093009600c401d83f5003e18fc00381950c32093c32286610f3a27440e48aa4800f00c401d83f5134e013400d80170f36001c12790050c2a0a5c15840078c7e001a00dc031003e00ec223801b06fa077a00dc44700f200c401d83f50f5e006c1d2404d8062007c001804c807700c400f800300760136026896a8077024c001803b00ae1bfc001871c80af007c00187f4807700c400182ee8063007c049800312d600c4565803b00962b9432486610f361d147f089008077007c01880450076005c3cd874500062b2c4b5890110920e5c005846503960cea01dc00300622b2c00f896b01260b442238a070d2a192c48088490cc21e6c3a2839700160e1403a4031800621542f68044803f007c01880590006274458882651396024c0018b110cbe0f3c42487cc803f02640188447002e1e8434f800301262a9451c83b71621000e00f805b0076104c20b84150006073c0c2401f80ba1d3400b805b00061e6c3b5806b0b96007c294403b80b6) (ReplayFast.packedGroup 6 0x7f41598fcf000a0144011800303a20244055863701660ecc0198315013e14ec05486891d4a1b740b886b9004a138c04c87cb00ba21d432190928067014c05d40018002008c0198203120a008c0018071000e35ba019c00300ea00cc0498039000a0fd40e8805100461b7435c8f350f9600640488025122621d444484e30c860d5a03ac06503dd014e00c88e100ae234c4508643057237ca028c0530046000c4878905000e15ec0388d6e8067015c011c03300ea008c07b805100cd0166001809a8073000c01c403380ea0164135802900fa000c70980330186026c04180b480672f2411d803300fe02240db409580a6000c3e9407d8052000c013809b00ca047a02cc05900a3000c0028027013600a404180511ce6031202cc075004603dc4bd40298006004a011c023003201841358ad6804700640148075012a02ac03e80b90046005c2688059014a3a9405a4029803201d402680a10052025404180b9016a39cc06080c59c263cd2060c019004502e600c807f0006064c2688022816b04040979020811f0064030847700c502160ed804481030ea457640758006009c0328c81002702140478013013900e60498ea48053025401c400b80ee1cac00540258052006665a8039191601fc00c8639004a020200cc049099a00641c3843e80a701d4029800480eb140c03a807f010102ce025831c814f023c05340238046256a00fc0031db1001e003801e801b001c006400186660002021c007008502be22e8000815703940004091800e0242036c00700d9029e0038fa8814b001c0c34085800e0212051c39b00010286003811c811f001c047409f800e09ca04ec0070495026e00381968133001c09d4097800e026a04ad0750001024e00382d8811b0eec000408b892a0002044ce930001021e71f80008107127400040818cea000203fc68f000101f6336800080f719ac00040798caa000203bc653000101d6328800080e7169c000406b800e2882033c0071269018e0038a2e80c3001c515405d800e21e202bc0071165014e2cf8000809b001c13d404b8b4a0002024c6730001011e0038992808b001c4f34041800e290a01fc007147100ee0038a3a801f001c00740318046255a014c02310fd009e0038003040100960008cb5093600e2011c0070002000c4fb8023088228ac15d803911c20eec0cf810506fe009414587150e4239fc1fe8ad6804b001c000803907760dfc41d82bf056608040b28ced032206241c64023804612f40108abe8047008c5658001157e04dc0024023800e28ac0118abf11c2004601086790021008e55f800115ae125400240218002001c24986530d1e02d405980bf0799007e459826b121d003646389e680131c343f7400785560002002c001007241d40008673001a00140cb800900021a2400380390cd600340028017099e2c9c702878901ba11a200bcafb000100260008007007219ac034866f038e003400282011f9e1a2c29a81870b56151c6a0863d0de205fc004801705ba08f409a8900802f3b5c4ec40098166350401440078c220004335803900d2001c7028466800f00042cd8f1a80070a9c000c0070002323c03b400180ee0ff40018001002d000e001820d00fa002200cccb50071000600080568013000405186410062007c0224001800e003402e85ed000e02bc018800d07ea01140638095002e0204000400780420094011800d008e005c01d8265003215ec2c28099014635d402280c701420a9400380411f8e1d2438780830011006601d8023002e00840068025004e028400c8041058e1e2c3a28fe100130024018401980460062013c021001a009c0248599007e001c0128023002e09942fc80790096031c010404b9992046c6434049804a17e403940278046028c00b8047004200340048031057a009a023c0210e5200ec25f80448047012c023803b008a00840e880a3004a161400680c70092060401140498816102402480408097008401285f90199011e3948020807f0a940104025809617c4010c03f009600ec0108031009a190c010809d007e01840538053004a09ec03a8047166a0a0a023c2bf056604e4010809d0082011c050403f80ae043c031808b002e00c402a804501020134130803b00c2028c04b86ed09661c44316803e80c713440b680030d0a3f6a030c061014616fc011406180aa027a012c053004901660d88088803f025400f405780a6015c05a82a080af018409c802300a602340e880a3056207f40318057008a16fc055405780b2015a031c10f00a50186068805383a2016404e80a3009a00c4029804a80af00c415d804c80a7018c05240478dca3f8200cc0190043002403b401b816602fc05c800a803332d4023801901320094152804b00e60d0404e803b0062005c00d8643004215ec0ed878d02f21ddc3168544804b011c029864300c603240124053996a00ea012c075013a022c3b3871f006201ec02640198032144c6a082370166009427c80e900ed0066023809d196a028c2f1807f0046018c00c808b0f2a014c3b7858520850066030801900ad018620e80290165015e32b8ed4803300341a68657054a006481e84910251014e029909300ad011e65a8055021e011c1fe80230146143c031809d001a021c04580c50e3100a6717802904ee2d72014c0291c6207045a28b5c804f))) (q (q (ReplayFast.packedGroup 5 0x15dc2868007001e04ac0178005006212a41fa8ab2801f00342bb850d05e600bc01889e100ba13445598b21003a0d64578840b00350036003800d005e2c6a006c02300762c1c2e2826b0b0a003c02f8023160e1614006804b058a0184554400f80462c1c2c2800d0076012c4828131025e11dc57484d1001e0ae44eb805d00362c5c2a88aa8801f161413585c51d9100360118005009600ec58389050006282c4b884c1033e01bc574808b00222c6a003c007001a01640278014801b00b40038029001a015400f80050046003c00a8471006e022c03b8b790396073c5aa806900fa2df421380131f9e188a00fc005004600b400a847100ee01fc00f802b083a0c82007c0050116003c0c5804280ab0fd4002400f801e2de2021c02300061b1c08a4029800a022c014400d802a11c4081800d02d600140458003012e0272006c0050086005409181030116000c2388055012a2d6c09a828900190156081804f88e205aa021c015020611c40b5825d006f000c6744007800a00b4045844100060054238807f00b61d443668027013600dc0218905000601c45d480a7000e2e9a021c0050046019404580550ade110400a847100fe24040c189050212042c286828501da076c3278b2d0c6a1be400381f8806f0014001801508e201fc34e8b74805b0014011801508e200bc000807b00fe010c1fa807d005a005401b802902ca009c001902104d6013c0368b5516fa109c018406d800a0054238807f024611142298b5a809f00545c2812316d5010e002801508e200bc0b2807f005a13dc0b54037811e015a016c023121e240400389050b8a00b2017c3fd000900b62bb87b71f2900560028083004e001400a807f00762ebc00a800301090056002807f008601cc045808700f23f3c01680bd005e380401b801507e20682016c0050086021c03c807300fe1004036802d03d2013a036c0050046010c03983f700ea0e42027c06d005d010e002807f00862f44027800304aa2ebc04481db14210226002807f00862f4402780030126282402c8903170605ac08280f915d1013e0218bd104d62f1400180a68087001403f8003004e026c5d78b830512010c1358bc5009e0ed45f9404380062842011c0230009006600c804280ff01fc057407d803213ca03ac0190e61019600c816680c301fc16e405d80fe30b202ac07f0111014e00c806080a30064470404b80322b3a01cc01913ed00ce00c8ad28063006456b4025833e01ba011c05500960002009c01900c209ac0184001804e000c0098001057e0ac4012838300a23cd400082bf056200941c180510046223403286b8804b006415f82b10382) (ReplayFast.packedGroup 4 0x5413585c5018215dc28686410006001c007857103ca0c4400e89610ee242ec010400f800a0fd40608017129e00944f9400784d617140608641000e04bc23b800f002f00141fa894f152a0aec16f8021006a1c7a007c0c10aee143425f8311021a148420582bb00422582005c005018215dc286805700ce03dc005808f07ea0084065806a8017015c0018045015a011c03380c10ae2028c0354009804600342bb8003000e003c00b800b0012014c022864f03b602b4023805d00d6006425f843103ca0b1409087710e261d2c319828e801317e400080490aee09ac00d804d0012000c4c081db004e35b200dc5f90aee000c02e801b007227cc162878b076a02c200dc02300ba17e4000807b0092076c1d48033155e009c188807d1ae5005e0018057002b228c1d4890a8017000c097801508ee002c4fe8081011d0056001805300720ea4019400b8bf2000402485770a1a000c26880170016043400a806b008a176c0568046802b018400189f307522aba005c003080e102c05f800a801f001400685770a1a000c003800f002200bc0188a11121e1584097847713c22bc402e803d0027032c5594011800a015c020808b011d003e002800d0aee1434008800f00a6010404582db00c600740354011800a243c028808b05b602dc477400f801a)) (q (ReplayFast.packedGroup 2 0xe002808d001a001c01780230006281c01f8b1107522c32003c005001a14342bb80090182001c00580570022019c07b84a907ea01aa005c007001600bc487400b800e00340048003001600bc508400b8aee1434005802f12f5002e00280c101ee067c037802f15e20fd40098020800f0034004800b0006) (ReplayFast.packedGroup 0 0xa000c017838f0001))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26011 : (runProg 6 (evenMask 217) (s26011,get4 s26011 0) p26011).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [60] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6693 := (m.poolC false [43, 51] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h63 h64 h74 h76 h84 h90 h93 h94 h104 h112 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u40 := (R u104 Z2030 104)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have u92 := (R (R (R u90 (R (R Z1337 u74 74) u89 89) 90) u94 94) u122 122)
  have u82 := (R (R (R u90 (R (R Z1339 u74 74) u89 89) 90) u94 94) u122 122)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s26011 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4362,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1046,(R (R Z5487 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u104 Z2075 104),(R Z6889 u74 74),(R u104 Z2075 104),(R u104 Z2075 104)⟩,(R (R Z2904 u40 40) u64 64)⟩,⟨⟨Z267,(R Z4742 u76 76),Z267,Z267⟩,⟨(R Z1233 u84 84),Z5705,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2257,(R Z7047 u74 74),Z2257,Z2257⟩,(R u62 Z3193 62)⟩,⟨⟨(R Z466 u26 26),(R (R (R Z4893 u63 63) u76 76) u127 127),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R u65 Z1701 65),(R (R Z5837 u63 63) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u112 (R u104 Z2497 104) 112),Z7225,(R u112 (R u104 Z2497 104) 112),(R u112 (R u104 Z2497 104) 112)⟩,Z3521⟩,⟨⟨(R u7 Z720 7),(R (R Z5221 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 Z1851 104),Z6758,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2677,Z7632,Z2677,Z2677⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4506,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u82 Z1108 82),(R (R Z5607 u63 63) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u121 Z2128 121),Z6919,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u57 Z2935 57)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4783 u63 63) u76 76) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1387,Z5740,Z1387,Z1387⟩,⟨Z2295,(R Z7069 u74 74),Z2295,Z2295⟩,Z3337⟩,⟨⟨Z548,Z4935,Z548,Z548⟩,⟨Z1753,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1753,Z1753⟩,⟨Z2581,Z7294,Z2581,Z2581⟩,Z3616⟩,⟨⟨Z779,Z5258,Z779,Z779⟩,⟨(R Z1920 u117 117),Z6786,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2703,Z7729,Z2703,Z2703⟩,Z3862⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4614,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u7 Z1146 7),Z5650,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,Z6967,Z2189,Z2189⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z334,(R Z4846 u76 76),Z334,Z334⟩,⟨(R Z1574 u29 29),Z5765,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u62 Z2367 62),(R Z7120 u74 74),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3388⟩,⟨⟨(R u93 Z628 93),Z5000,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1788,Z6715,Z1788,Z1788⟩,⟨Z2620,Z7412,Z2620,Z2620⟩,Z3677⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5282,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R u104 Z1963 104),Z6832,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u62 Z2780 62),Z7817,(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4714 u117 117),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u20 Z1193 20),Z5678,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2232,Z7012,Z2232,Z2232⟩,(R Z3092 u64 64)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z4867 u63 63) u76 76) u127 127),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u92 Z1637 92),(R (R Z5795 u63 63) u127 127),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨(R u112 Z2428 112),(R Z7160 u74 74),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3451⟩,⟨⟨Z676,(R (R Z5028 u63 63) u127 127),Z676,Z676⟩,⟨Z1822,(R Z6739 u74 74),Z1822,Z1822⟩,⟨Z2659,Z7475,Z2659,Z2659⟩,Z3754⟩,⟨⟨Z958,(R (R Z5311 u63 63) u127 127),Z958,Z958⟩,⟨(R u71 Z2016 71),Z6863,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2826,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4423,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u93 Z1060 93),Z5500,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u57 Z2086 57),(R Z6894 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u104 Z2910 104)⟩,⟨⟨Z287,(R Z4748 u76 76),Z287,Z287⟩,⟨Z1358,Z5711,Z1358,Z1358⟩,⟨(R Z2268 u48 48),(R Z7052 u74 74),(R Z2268 u48 48),(R Z2268 u48 48)⟩,(R u126 Z3207 126)⟩,⟨⟨Z515,(R (R Z4899 u76 76) u117 117),Z515,Z515⟩,⟨Z1713,(R Z5857 u117 117),Z1713,Z1713⟩,⟨(R u112 Z2503 112),Z7242,(R u112 Z2503 112),(R u112 Z2503 112)⟩,Z3527⟩,⟨⟨(R u71 Z733 71),Z5238,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u104 Z1857 104),Z6763,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u20 Z2681 20),Z7683,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4518,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z1115 82),Z5615,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z2157,Z6925,Z2157,Z2157⟩,(R u57 Z2940 57)⟩,⟨⟨(R u71 Z321 71),(R Z4829 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u92 Z1427 92),(R (R Z5746 u63 63) u127 127),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2334,(R Z7075 u74 74),Z2334,Z2334⟩,Z3353⟩,⟨⟨Z555,Z4964,Z555,Z555⟩,⟨Z1758,Z5963,Z1758,Z1758⟩,⟨(R Z2586 u18 18),Z7303,(R Z2586 u18 18),(R Z2586 u18 18)⟩,Z3620⟩,⟨⟨(R Z784 u48 48),(R Z5264 u117 117),(R Z784 u48 48),(R Z784 u48 48)⟩,⟨Z1924,Z6809,Z1924,Z1924⟩,⟨(R Z2714 u84 84),Z7773,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3868⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4646 u63 63) u127 127),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u71 Z1161 71),Z5655,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2207,Z6975,Z2207,Z2207⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z339 7),(R Z4850 u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u93 Z1581 93),Z5777,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 Z2382 126),(R Z7126 u74 74),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3415⟩,⟨⟨(R u93 Z644 93),(R Z5008 u117 117),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1794,Z6720,Z1794,Z1794⟩,⟨Z2643,Z7427,Z2643,Z2643⟩,Z3712⟩,⟨⟨(R u65 Z856 65),(R (R Z5291 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1975,Z6837,Z1975,Z1975⟩,⟨(R u62 Z2787 62),Z7828,(R u62 Z2787 62),(R u62 Z2787 62)⟩,(R Z4004 u76 76)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4722,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u20 Z1199 20),Z5685,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2238,Z7020,Z2238,Z2238⟩,(R u92 Z3104 92)⟩,⟨⟨(R u1 Z398 1),(R (R Z4872 u76 76) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u92 Z1650 92),(R (R Z5810 u63 63) u127 127),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u112 Z2434 112),(R Z7170 u74 74),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3469⟩,⟨⟨(R (R Z699 u74 74) u94 94),(R (R Z5035 u63 63) u127 127),(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨Z1832,(R Z6744 u74 74),Z1832,Z1832⟩,⟨Z2663,Z7579,Z2663,Z2663⟩,Z3775⟩,⟨⟨(R Z967 u84 84),Z5444,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2022 71),Z6868,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2857,(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4467 u63 63) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1079,(R (R Z5507 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u121 Z2112 121),(R Z6899 u74 74),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u104 Z2916 104)⟩,⟨⟨Z295,(R Z4772 u76 76),Z295,Z295⟩,⟨(R Z1366 u28 28),(R (R Z5716 u63 63) u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u112 Z2273 112),(R Z7059 u74 74),(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R u126 (R u112 Z3304 112) 126)⟩,⟨⟨Z535,(R (R (R Z4903 u63 63) u76 76) u127 127),Z535,Z535⟩,⟨Z1729,(R (R Z5861 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u57 Z2518 57),Z7261,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3534⟩,⟨⟨(R u71 Z742 71),Z5245,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1868,Z6772,Z1868,Z1868⟩,⟨(R u20 Z2685 20),Z7708,(R u20 Z2685 20),(R u20 Z2685 20)⟩,Z3830⟩⟩,⟨⟨⟨Z35,Z4554,Z35,Z35⟩,⟨Z1129,(R Z5628 u117 117),Z1129,Z1129⟩,⟨Z2162,Z6938,Z2162,Z2162⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z326 71),(R Z4835 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z5750,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2344 u125 125),(R Z7081 u74 74),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3373⟩,⟨⟨Z564,(R Z4987 u117 117),Z564,Z564⟩,⟨Z1762,(R Z6103 u74 74),Z1762,Z1762⟩,⟨(R u82 Z2596 82),Z7345,(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3647⟩,⟨⟨(R u112 Z799 112),Z5268,(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R Z1950 u40 40),Z6816,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R Z2718 u84 84),Z7799,(R Z2718 u84 84),(R Z2718 u84 84)⟩,Z3876⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4686,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1169 71),Z5661,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2217,Z6984,Z2217,Z2217⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z362 71),(R Z4857 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1604 u127 127),(R Z5784 u117 117),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 (R u112 Z2390 112) 126),(R Z7145 u74 74),(R u126 (R u112 Z2390 112) 126),(R u126 (R u112 Z2390 112) 126)⟩,Z3425⟩,⟨⟨Z654,Z5012,Z654,Z654⟩,⟨Z1813,Z6727,Z1813,Z1813⟩,⟨Z2648,Z7442,Z2648,Z2648⟩,Z3725⟩,⟨⟨(R u90 (R u82 Z908 82) 90),(R (R Z5302 u63 63) u127 127),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨(R u7 Z1993 7),Z6852,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z2809 126),Z7849,(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R Z4016 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4731 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1212,Z5695,Z1212,Z1212⟩,⟨Z2242,(R Z7037 u74 74),Z2242,Z2242⟩,(R u92 Z3116 92)⟩,⟨⟨(R u65 Z428 65),(R Z4877 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1666 1),(R (R Z5815 u63 63) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u112 (R u104 Z2485 104) 112),Z7194,(R u112 (R u104 Z2485 104) 112),(R u112 (R u104 Z2485 104) 112)⟩,Z3501⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R (R Z5050 u63 63) u127 127),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R Z1839 u40 40),Z6748,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2667,Z7603,Z2667,Z2667⟩,Z3782⟩,⟨⟨(R u20 Z980 20),Z5462,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 Z2062 104),Z6879,(R u104 Z2062 104),(R u104 Z2062 104)⟩,(R Z2874 u117 117),Z4218⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4480,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1102 u18 18),(R Z5594 u117 117),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u121 Z2121 121),Z6909,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z2922⟩,⟨⟨(R u7 Z302 7),(R Z4778 u76 76),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u92 Z1375 92),Z5729,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u112 Z2280 112),(R Z7064 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3319⟩,⟨⟨(R Z543 u76 76),Z4929,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1746,Z5866,Z1746,Z1746⟩,⟨(R u121 Z2547 121),Z7270,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3606⟩,⟨⟨(R u71 Z749 71),Z5252,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1897,Z6777,Z1897,Z1897⟩,⟨Z2695,Z7714,Z2695,Z2695⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4587 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1139 7),(R (R Z5642 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2185 u74 74) u122 122),Z6944,(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z330 71),(R Z4840 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 Z1515 62),(R Z5757 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u62 Z2354 62),(R Z7103 u74 74),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3382⟩,⟨⟨Z599,Z4992,Z599,Z599⟩,⟨Z1770,Z6693,Z1770,Z1770⟩,⟨(R u82 Z2605 82),Z7375,(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3663⟩,⟨⟨Z811,Z5274,Z811,Z811⟩,⟨Z1957,Z6825,Z1957,Z1957⟩,⟨Z2744,Z7812,Z2744,Z2744⟩,Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4702,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1175 71),Z5670,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2224,Z6989,Z2224,Z2224⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z366 71),(R Z4862 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1629 u28 28) u64 64),(R (R Z5788 u63 63) u127 127),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2401,(R Z7152 u74 74),Z2401,Z2401⟩,Z3439⟩,⟨⟨Z666,Z5019,Z666,Z666⟩,⟨Z1817,(R Z6733 u74 74),Z1817,Z1817⟩,⟨Z2655,Z7464,Z2655,Z2655⟩,Z3737⟩,⟨⟨(R u20 Z922 20),(R Z5307 u117 117),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6859,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R u126 Z2816 126),(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4738 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1229 u84 84),(R (R Z5701 u63 63) u127 127),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2250,(R Z7042 u74 74),Z2250,Z2250⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R Z461 u26 26),(R Z4889 u76 76),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u65 Z1694 65),(R Z5832 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 Z2490 112),Z7216,(R u112 Z2490 112),(R u112 Z2490 112)⟩,Z3512⟩,⟨⟨(R u7 Z713 7),Z5054,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1846,Z6753,Z1846,Z1846⟩,⟨Z2671,Z7614,Z2671,Z2671⟩,Z3801⟩,⟨⟨(R (R u20 Z995 20) u28 28),Z5476,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u112 (R u104 Z2070 104) 112),(R Z6884 u74 74),(R u112 (R u104 Z2070 104) 112),(R u112 (R u104 Z2070 104) 112)⟩,Z2878,(R (R Z4251 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4366 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1049 u29 29),Z5496,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u112 (R u104 Z2076 104) 112),(R Z6890 u74 74),(R u112 (R u104 Z2076 104) 112),(R u112 (R u104 Z2076 104) 112)⟩,Z2905⟩,⟨⟨Z268,(R Z4745 u76 76),Z268,Z268⟩,⟨(R Z1234 u84 84),(R (R Z5706 u63 63) u127 127),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2258,(R Z7049 u74 74),Z2258,Z2258⟩,(R (R u62 Z3194 62) u64 64)⟩,⟨⟨Z493,(R Z4895 u76 76),Z493,Z493⟩,⟨(R u65 Z1703 65),Z5854,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u112 (R u104 Z2498 104) 112),Z7227,(R u112 (R u104 Z2498 104) 112),(R u112 (R u104 Z2498 104) 112)⟩,Z3522⟩,⟨⟨(R u7 Z722 7),Z5235,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1852,Z6760,Z1852,Z1852⟩,⟨Z2678,Z7665,Z2678,Z2678⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4510 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u82 Z1109 82),Z5608,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2131,Z6920,Z2131,Z2131⟩,(R u57 Z2936 57)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4812 u63 63) u76 76) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1393 u89 89),Z5741,(R Z1393 u89 89),(R Z1393 u89 89)⟩,⟨Z2297,(R Z7071 u74 74),Z2297,Z2297⟩,Z3339⟩,⟨⟨Z550,(R (R Z4936 u63 63) u127 127),Z550,Z550⟩,⟨Z1754,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1754,Z1754⟩,⟨(R Z2582 u18 18),Z7298,(R Z2582 u18 18),(R Z2582 u18 18)⟩,Z3617⟩,⟨⟨(R Z780 u48 48),Z5259,(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R Z1921 u117 117),Z6789,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2704,Z7732,Z2704,Z2704⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4618 u63 63) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1148 7),(R (R Z5651 u63 63) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,Z6968,Z2194,Z2194⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z335 7),(R Z4847 u76 76),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1578 u63 63),Z5766,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u62 Z2368 62),(R Z7121 u74 74),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3390⟩,⟨⟨(R u93 Z631 93),(R (R Z5001 u63 63) u127 127),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1790,Z6716,Z1790,Z1790⟩,⟨Z2632,Z7415,Z2632,Z2632⟩,Z3707⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z5284 u63 63) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨(R u104 Z1965 104),Z6833,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u62 Z2781 62),Z7819,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z3991 u76 76)⟩⟩,⟨⟨⟨Z163,(R (R (R Z4718 u63 63) u117 117) u127 127),Z163,Z163⟩,⟨(R u20 Z1194 20),(R (R Z5679 u63 63) u127 127),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2233,Z7014,Z2233,Z2233⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨Z387,(R Z4868 u76 76),Z387,Z387⟩,⟨(R u92 Z1638 92),Z5805,(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u112 Z2429 112),(R Z7161 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3452⟩,⟨⟨Z680,(R Z5032 u117 117),Z680,Z680⟩,⟨Z1826,(R Z6740 u74 74),Z1826,Z1826⟩,⟨Z2660,Z7477,Z2660,Z2660⟩,Z3756⟩,⟨⟨Z961,(R (R Z5312 u63 63) u127 127),Z961,Z961⟩,⟨(R u71 Z2018 71),Z6865,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2848,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4430,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1072 u117 117),(R (R Z5502 u63 63) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2089 57),(R Z6895 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z2911⟩,⟨⟨Z288,(R Z4749 u76 76),Z288,Z288⟩,⟨(R Z1362 u28 28),(R Z5713 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u112 Z2269 112),(R Z7055 u74 74),(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩,⟨⟨Z518,(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127),Z518,Z518⟩,⟨Z1723,(R Z5858 u117 117),Z1723,Z1723⟩,⟨Z2507,Z7244,Z2507,Z2507⟩,Z3528⟩,⟨⟨(R u71 Z736 71),Z5241,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1858,Z6764,Z1858,Z1858⟩,⟨(R u20 Z2682 20),Z7697,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3827⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4546,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1118,(R (R Z5616 u63 63) u127 127),Z1118,Z1118⟩,⟨Z2159,Z6928,Z2159,Z2159⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z322 71),(R Z4832 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z5747 u117 117),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2336,(R Z7078 u74 74),Z2336,Z2336⟩,Z3355⟩,⟨⟨Z557,(R (R Z4965 u63 63) u127 127),Z557,Z557⟩,⟨Z1759,Z5969,Z1759,Z1759⟩,⟨(R u82 Z2590 82),Z7305,(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3642⟩,⟨⟨(R u112 Z788 112),Z5265,(R u112 Z788 112),(R u112 Z788 112)⟩,⟨Z1931,Z6810,Z1931,Z1931⟩,⟨(R Z2715 u84 84),Z7778,(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3873⟩⟩,⟨⟨⟨Z88,(R (R Z4647 u63 63) u127 127),Z88,Z88⟩,⟨(R u71 Z1163 71),Z5657,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2208,Z6976,Z2208,Z2208⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z340 7),(R Z4853 u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u93 Z1582 93),(R (R Z5778 u63 63) u127 127),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u126 Z2384 126),(R Z7127 u74 74),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3420⟩,⟨⟨Z647,Z5009,Z647,Z647⟩,⟨Z1797,Z6723,Z1797,Z1797⟩,⟨Z2645,Z7432,Z2645,Z2645⟩,Z3713⟩,⟨⟨(R u90 (R u82 Z895 82) 90),(R Z5299 u117 117),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1977,Z6838,Z1977,Z1977⟩,⟨(R u62 Z2789 62),Z7830,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4006 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4726 u63 63) u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u20 Z1200 20),(R (R Z5686 u63 63) u127 127),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2239,Z7023,Z2239,Z2239⟩,(R u92 Z3106 92)⟩,⟨⟨(R u1 Z401 1),(R Z4873 u76 76),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u92 Z1651 92),(R Z5812 u117 117),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨Z2440,(R Z7172 u74 74),Z2440,Z2440⟩,Z3470⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R (R Z5046 u63 63) u127 127),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨Z1833,(R Z6745 u74 74),Z1833,Z1833⟩,⟨Z2664,Z7580,Z2664,Z2664⟩,Z3776⟩,⟨⟨(R Z968 u84 84),Z5445,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2023 71),Z6870,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z2858,Z4206⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4471,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1098 u18 18),(R (R Z5508 u63 63) u127 127),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u121 Z2115 121),(R Z6900 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z2917⟩,⟨⟨Z296,(R Z4773 u76 76),Z296,Z296⟩,⟨(R u92 Z1372 92),Z5719,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R u112 Z2274 112),(R Z7060 u74 74),(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u126 Z3305 126)⟩,⟨⟨Z538,Z4925,Z538,Z538⟩,⟨Z1740,(R (R Z5862 u63 63) u127 127),Z1740,Z1740⟩,⟨(R u121 Z2535 121),Z7265,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3574⟩,⟨⟨(R u71 Z745 71),(R (R Z5246 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1871,Z6773,Z1871,Z1871⟩,⟨(R u20 Z2686 20),Z7709,(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4578,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1132 7),Z5630,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2164,Z6939,Z2164,Z2164⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4837 u63 63) u76 76) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R Z5751 u63 63) u127 127),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2345 u125 125),(R Z7096 u74 74),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3375⟩,⟨⟨(R Z569 u28 28),Z4989,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1763,(R Z6107 u74 74),Z1763,Z1763⟩,⟨Z2598,Z7351,Z2598,Z2598⟩,Z3651⟩,⟨⟨(R u112 Z800 112),Z5269,(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u104 Z1951 104),Z6818,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2735,Z7800,Z2735,Z2735⟩,Z3877⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4691 u63 63) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1171 71),(R (R Z5662 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2219,Z6985,Z2219,Z2219⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4858 u63 63) u76 76) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1606,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1606,Z1606⟩,⟨(R u126 Z2391 126),(R Z7148 u74 74),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3427⟩,⟨⟨Z657,Z5013,Z657,Z657⟩,⟨Z1814,Z6729,Z1814,Z1814⟩,⟨Z2649,Z7454,Z2649,Z2649⟩,Z3732⟩,⟨⟨(R u90 (R u82 Z910 82) 90),(R Z5303 u117 117),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨(R u7 Z1995 7),Z6854,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2812 126),Z7851,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4732 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1217,Z5696,Z1217,Z1217⟩,⟨Z2244,(R Z7038 u74 74),Z2244,Z2244⟩,(R u92 Z3117 92)⟩,⟨⟨(R u65 Z431 65),(R (R Z4879 u76 76) u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1672 1),(R (R Z5816 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u112 Z2487 112),Z7195,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3503⟩,⟨⟨Z705,(R Z5051 u117 117),Z705,Z705⟩,⟨Z1842,Z6749,Z1842,Z1842⟩,⟨Z2668,Z7608,Z2668,Z2668⟩,Z3783⟩,⟨⟨(R u20 Z989 20),(R (R Z5463 u63 63) u127 127),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u112 (R u104 Z2064 104) 112),Z6880,(R u112 (R u104 Z2064 104) 112),(R u112 (R u104 Z2064 104) 112)⟩,(R (R Z2875 u117 117) u127 127),Z4230⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4490,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z1103 82),Z5596,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u121 Z2123 121),Z6910,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u104 Z2923 104)⟩,⟨⟨(R u7 Z304 7),(R (R Z4780 u76 76) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u92 Z1376 92),Z5730,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2282,(R Z7065 u74 74),Z2282,Z2282⟩,Z3321⟩,⟨⟨(R Z544 u76 76),Z4932,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨Z1749,(R (R Z5867 u63 63) u127 127),Z1749,Z1749⟩,⟨(R u121 Z2548 121),Z7275,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3611⟩,⟨⟨(R u71 Z751 71),(R Z5254 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1899,Z6780,Z1899,Z1899⟩,⟨Z2697,Z7716,Z2697,Z2697⟩,Z3859⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4588 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1141 7),(R (R Z5646 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2186 u74 74) u122 122),Z6960,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z331 71),(R Z4843 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1516 62),Z5758,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u62 Z2356 62),(R Z7104 u74 74),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3384⟩,⟨⟨(R Z620 u29 29),Z4993,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1771,Z6695,Z1771,Z1771⟩,⟨(R Z2607 u122 122),Z7379,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3668⟩,⟨⟨(R u1 Z823 1),Z5275,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1960,Z6827,Z1960,Z1960⟩,⟨Z2772,Z7813,Z2772,Z2772⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4706 u63 63) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1177,(R (R Z5671 u63 63) u127 127),Z1177,Z1177⟩,⟨Z2225,Z6990,Z2225,Z2225⟩,(R u121 Z3060 121)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4864 u76 76) u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1630 u64 64),Z5790,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R Z2423 u48 48),(R Z7154 u74 74),(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3443⟩,⟨⟨Z667,(R (R Z5020 u63 63) u127 127),Z667,Z667⟩,⟨Z1818,(R Z6735 u74 74),Z1818,Z1818⟩,⟨Z2656,Z7466,Z2656,Z2656⟩,Z3738⟩,⟨⟨(R u20 Z926 20),(R Z5308 u117 117),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6860,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R u126 Z2818 126),(R (R (R Z4046 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4739 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1230 u84 84),(R Z5702 u117 117),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2251,(R Z7044 u74 74),Z2251,Z2251⟩,(R u62 Z3181 62)⟩,⟨⟨Z462,(R (R Z4890 u76 76) u117 117),Z462,Z462⟩,⟨(R u65 Z1695 65),(R Z5833 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u112 (R u104 Z2491 104) 112),Z7219,(R u112 (R u104 Z2491 104) 112),(R u112 (R u104 Z2491 104) 112)⟩,Z3515⟩,⟨⟨(R u7 Z714 7),(R (R Z5055 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1847,Z6755,Z1847,Z1847⟩,⟨(R u20 Z2673 20),Z7616,(R u20 Z2673 20),(R u20 Z2673 20)⟩,Z3803⟩,⟨⟨(R (R u20 (R Z996 u18 18) 20) u28 28),Z5478,(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨(R u112 (R u104 Z2071 104) 112),(R Z6885 u74 74),(R u112 (R u104 Z2071 104) 112),(R u112 (R u104 Z2071 104) 112)⟩,Z2885,(R (R Z4252 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4367 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u93 Z1051 93),Z5497,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u104 Z2079 104),(R Z6892 u74 74),(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R u104 Z2907 104)⟩,⟨⟨Z269,(R Z4746 u76 76),Z269,Z269⟩,⟨(R u57 Z1251 57),(R (R Z5707 u63 63) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2262,(R Z7050 u74 74),Z2262,Z2262⟩,(R u126 Z3201 126)⟩,⟨⟨Z503,(R (R (R Z4897 u63 63) u76 76) u127 127),Z503,Z503⟩,⟨(R u65 Z1704 65),Z5855,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u112 Z2499 112),Z7240,(R u112 Z2499 112),(R u112 Z2499 112)⟩,Z3524⟩,⟨⟨(R u7 Z723 7),Z5236,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1853,Z6761,Z1853,Z1853⟩,⟨(R u20 Z2679 20),Z7669,(R u20 Z2679 20),(R u20 Z2679 20)⟩,Z3824⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4511 u63 63) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1112,Z5609,Z1112,Z1112⟩,⟨Z2136,Z6923,Z2136,Z2136⟩,(R u57 Z2938 57)⟩,⟨⟨(R u71 Z319 71),(R Z4826 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u92 (R u90 Z1421 90) 92),(R (R Z5742 u63 63) u127 127),(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨Z2310,(R Z7073 u74 74),Z2310,Z2310⟩,Z3351⟩,⟨⟨Z551,Z4954,Z551,Z551⟩,⟨Z1755,(R (R Z5872 u63 63) u127 127),Z1755,Z1755⟩,⟨(R Z2584 u18 18),Z7299,(R Z2584 u18 18),(R Z2584 u18 18)⟩,Z3618⟩,⟨⟨(R Z782 u48 48),Z5260,(R Z782 u48 48),(R Z782 u48 48)⟩,⟨(R Z1922 u117 117),Z6791,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z2706,Z7769,Z2706,Z2706⟩,Z3864⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4619 u63 63) u127 127),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u7 Z1149 7),(R (R Z5652 u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2196,Z6969,Z2196,Z2196⟩,Z3018⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4848 u63 63) u76 76) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1579 u29 29) u63 63),(R (R Z5767 u63 63) u127 127),(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R u126 (R u112 Z2377 112) 126),(R Z7122 u74 74),(R u126 (R u112 Z2377 112) 126),(R u126 (R u112 Z2377 112) 126)⟩,Z3412⟩,⟨⟨(R u93 Z635 93),Z5002,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1791,Z6718,Z1791,Z1791⟩,⟨Z2635,Z7416,Z2635,Z2635⟩,Z3708⟩,⟨⟨(R u65 Z849 65),Z5289,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1966 104),Z6835,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u62 Z2783 62),Z7821,(R u62 Z2783 62),(R u62 Z2783 62)⟩,(R Z3999 u76 76)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z4719 u63 63) u117 117) u127 127),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u20 Z1195 20),(R Z5683 u117 117),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2236,Z7018,Z2236,Z2236⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u1 Z389 1),(R Z4870 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1640,(R (R Z5806 u63 63) u127 127),Z1640,Z1640⟩,⟨(R u112 Z2431 112),(R Z7167 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3454⟩,⟨⟨Z682,Z5033,Z682,Z682⟩,⟨Z1827,(R Z6741 u74 74),Z1827,Z1827⟩,⟨Z2661,Z7484,Z2661,Z2661⟩,Z3757⟩,⟨⟨(R Z964 u84 84),Z5431,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2019 71),Z6866,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z2850 u63 63),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4434,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,(R (R (R Z5505 u63 63) u117 117) u127 127),Z1076,Z1076⟩,⟨(R u57 Z2093 57),(R Z6897 u74 74),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u104 Z2912 104)⟩,⟨⟨Z293,(R (R (R Z4750 u63 63) u76 76) u127 127),Z293,Z293⟩,⟨(R Z1363 u28 28),Z5714,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2270,(R Z7056 u74 74),Z2270,Z2270⟩,(R u126 Z3301 126)⟩,⟨⟨Z519,(R Z4901 u76 76),Z519,Z519⟩,⟨Z1724,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1724,Z1724⟩,⟨(R u57 Z2509 57),Z7246,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3530⟩,⟨⟨(R u71 Z739 71),Z5242,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u104 Z1861 104),Z6767,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨Z2683,Z7703,Z2683,Z2683⟩,Z3828⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4551 u63 63) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 Z1121 82),Z5622,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2160,Z6933,Z2160,Z2160⟩,(R u57 Z2942 57)⟩,⟨⟨(R u71 Z324 71),(R Z4833 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u92 (R (R Z1445 u76 76) u84 84) 92),(R Z5748 u117 117),(R u92 (R (R Z1445 u76 76) u84 84) 92),(R u92 (R (R Z1445 u76 76) u84 84) 92)⟩,⟨Z2339,(R Z7079 u74 74),Z2339,Z2339⟩,Z3359⟩,⟨⟨Z559,Z4979,Z559,Z559⟩,⟨Z1760,Z5979,Z1760,Z1760⟩,⟨Z2592,Z7335,Z2592,Z2592⟩,Z3644⟩,⟨⟨(R u112 Z794 112),Z5266,(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R Z1945 u40 40),Z6811,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R Z2716 u84 84),Z7780,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4648 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1165 71),Z5658,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2212,Z6978,Z2212,Z2212⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z342 7),(R (R Z4855 u76 76) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1590 93),Z5780,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u126 (R u112 Z2386 112) 126),(R Z7141 u74 74),(R u126 (R u112 Z2386 112) 126),(R u126 (R u112 Z2386 112) 126)⟩,Z3422⟩,⟨⟨Z652,Z5010,Z652,Z652⟩,⟨Z1799,Z6724,Z1799,Z1799⟩,⟨Z2646,Z7436,Z2646,Z2646⟩,Z3715⟩,⟨⟨(R u90 (R u82 Z899 82) 90),Z5300,(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨(R u7 Z1990 7),Z6848,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z2790 62),Z7832,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4010 u76 76)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4727 u63 63) u127 127),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u20 Z1201 20),Z5693,(R u20 Z1201 20),(R u20 Z1201 20)⟩,⟨Z2240,Z7032,Z2240,Z2240⟩,(R u92 Z3107 92)⟩,⟨⟨(R u1 Z402 1),(R Z4874 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1656 u94 94),(R (R (R Z5813 u63 63) u117 117) u127 127),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R Z2453 u127 127),Z7189,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3471⟩,⟨⟨(R Z702 u94 94),Z5048,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1834,(R Z6746 u74 74),Z1834,Z1834⟩,⟨Z2665,Z7584,Z2665,Z2665⟩,Z3778⟩,⟨⟨(R u20 Z976 20),Z5452,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u112 (R u104 Z2058 104) 112),Z6872,(R u112 (R u104 Z2058 104) 112),(R u112 (R u104 Z2058 104) 112)⟩,(R (R Z2872 u117 117) u127 127),Z4207⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4475,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1099 u18 18),Z5588,(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u121 Z2117 121),Z6904,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u104 Z2920 104)⟩,⟨⟨Z297,(R Z4774 u76 76),Z297,Z297⟩,⟨(R u92 Z1373 92),(R (R Z5724 u63 63) u127 127),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2276,(R Z7061 u74 74),Z2276,Z2276⟩,(R u126 (R u112 Z3306 112) 126)⟩,⟨⟨(R Z540 u76 76),Z4926,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1741,(R Z5863 u117 117),Z1741,Z1741⟩,⟨(R u121 Z2541 121),Z7268,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3575⟩,⟨⟨(R u71 Z746 71),Z5248,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1879,Z6775,Z1879,Z1879⟩,⟨Z2693,Z7710,Z2693,Z2693⟩,Z3839⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4582,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1135 7),(R (R Z5631 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2173,Z6940,Z2173,Z2173⟩,(R u57 Z2948 57)⟩,⟨⟨(R u71 Z328 71),(R Z4838 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R Z5752 u63 63) u127 127),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,⟨(R Z2346 u125 125),(R Z7099 u74 74),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3376⟩,⟨⟨(R Z570 u28 28),(R (R Z4990 u63 63) u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨Z1764,(R Z6127 u74 74),Z1764,Z1764⟩,⟨(R u82 Z2599 82),Z7370,(R u82 Z2599 82),(R u82 Z2599 82)⟩,Z3653⟩,⟨⟨(R u112 Z804 112),Z5271,(R u112 Z804 112),(R u112 Z804 112)⟩,⟨(R u104 Z1953 104),Z6821,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z2740,Z7801,Z2740,Z2740⟩,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4692 u63 63) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1172 71),Z5667,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2220,Z6986,Z2220,Z2220⟩,(R u121 Z3048 121)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4859 u76 76),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1614,Z5786,Z1614,Z1614⟩,⟨(R u126 Z2393 126),(R Z7149 u74 74),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3428⟩,⟨⟨Z663,(R Z5017 u117 117),Z663,Z663⟩,⟨Z1815,(R Z6731 u74 74),Z1815,Z1815⟩,⟨Z2651,Z7459,Z2651,Z2651⟩,Z3733⟩,⟨⟨(R (R u82 Z913 82) u84 84),Z5304,(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨(R u7 Z1996 7),Z6856,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z2813 126),(R Z4027 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4734 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1224,(R (R Z5697 u63 63) u127 127),Z1224,Z1224⟩,⟨Z2245,(R Z7040 u74 74),Z2245,Z2245⟩,(R Z3118 u122 122)⟩,⟨⟨(R (R Z436 u74 74) u89 89),(R Z4881 u76 76),(R (R Z436 u74 74) u89 89),(R (R Z436 u74 74) u89 89)⟩,⟨(R u65 Z1689 65),(R (R Z5827 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 (R u104 Z2488 104) 112),Z7198,(R u112 (R u104 Z2488 104) 112),(R u112 (R u104 Z2488 104) 112)⟩,Z3505⟩,⟨⟨(R u7 Z707 7),(R Z5052 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1844 u40 40),Z6751,(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2669,Z7609,Z2669,Z2669⟩,Z3784⟩,⟨⟨(R (R u20 (R Z992 u18 18) 20) u28 28),Z5471,(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨(R u112 (R u104 Z2067 104) 112),Z6881,(R u112 (R u104 Z2067 104) 112),(R u112 (R u104 Z2067 104) 112)⟩,(R Z2876 u127 127),Z4242⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4494,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1105,(R (R Z5597 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u121 Z2125 121),Z6911,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u104 Z2924 104)⟩,⟨⟨(R u7 Z306 7),(R Z4781 u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u92 Z1377 92),(R (R Z5731 u63 63) u127 127),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u112 Z2285 112),(R Z7066 u74 74),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3326⟩,⟨⟨Z545,(R Z4933 u117 117),Z545,Z545⟩,⟨Z1750,(R (R Z5868 u63 63) u127 127),Z1750,Z1750⟩,⟨(R Z2556 u117 117),Z7276,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3613⟩,⟨⟨Z758,Z5256,Z758,Z758⟩,⟨Z1902,Z6782,Z1902,Z1902⟩,⟨Z2698,Z7727,Z2698,Z2698⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4598,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1143 7),(R Z5648 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2187 u74 74) u122 122),Z6963,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125)⟩,⟨⟨(R u71 Z332 71),(R Z4844 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u62 Z1520 62),Z5759,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u62 Z2358 62),(R Z7105 u74 74),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3385⟩,⟨⟨Z621,Z4994,Z621,Z621⟩,⟨Z1773,(R Z6713 u74 74),Z1773,Z1773⟩,⟨Z2613,Z7384,Z2613,Z2613⟩,Z3670⟩,⟨⟨(R u1 Z827 1),(R (R Z5276 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 Z1961 104),Z6830,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u62 Z2774 62),Z7814,(R u62 Z2774 62),(R u62 Z2774 62)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨Z141,(R (R Z4707 u63 63) u127 127),Z141,Z141⟩,⟨Z1182,Z5674,Z1182,Z1182⟩,⟨Z2226,Z7009,Z2226,Z2226⟩,(R Z3069 u127 127)⟩,⟨⟨(R u71 Z368 71),(R Z4865 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5792 u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2425 u48 48) u63 63),(R Z7155 u74 74),(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3446⟩,⟨⟨Z669,Z5021,Z669,Z669⟩,⟨Z1820,(R Z6736 u74 74),Z1820,Z1820⟩,⟨Z2657,Z7470,Z2657,Z2657⟩,Z3739⟩,⟨⟨Z943,(R (R (R Z5309 u63 63) u117 117) u127 127),Z943,Z943⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6861,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R Z2821 u117 117),(R (R (R Z4047 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4740 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1231 u84 84),(R Z5703 u117 117),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2252,(R Z7045 u74 74),Z2252,Z2252⟩,(R u62 Z3191 62)⟩,⟨⟨(R Z464 u26 26),(R Z4891 u76 76),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R u65 Z1698 65),(R (R (R Z5834 u63 63) u117 117) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u112 Z2493 112),Z7220,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3517⟩,⟨⟨(R u7 Z716 7),(R (R Z5056 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u104 Z1849 104),Z6756,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u20 Z2675 20),Z7627,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3805⟩,⟨⟨Z1023,(R (R Z5480 u63 63) u127 127),Z1023,Z1023⟩,⟨(R u112 (R u104 Z2073 104) 112),(R Z6886 u74 74),(R u112 (R u104 Z2073 104) 112),(R u112 (R u104 Z2073 104) 112)⟩,(R Z2900 u64 64),Z4322⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4368 u63 63) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u93 Z1054 93),(R (R Z5498 u63 63) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2083,(R Z6893 u74 74),Z2083,Z2083⟩,Z2909⟩,⟨⟨Z270,(R (R Z4747 u76 76) u117 117),Z270,Z270⟩,⟨Z1341,Z5708,Z1341,Z1341⟩,⟨(R Z2267 u48 48),(R Z7051 u74 74),(R Z2267 u48 48),(R Z2267 u48 48)⟩,(R u126 Z3202 126)⟩,⟨⟨Z514,(R (R Z4898 u76 76) u117 117),Z514,Z514⟩,⟨Z1712,(R (R Z5856 u63 63) u127 127),Z1712,Z1712⟩,⟨(R u112 (R u104 Z2500 104) 112),Z7241,(R u112 (R u104 Z2500 104) 112),(R u112 (R u104 Z2500 104) 112)⟩,Z3525⟩,⟨⟨(R u7 Z725 7),Z5237,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 Z1856 104),Z6762,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨Z2680,Z7671,Z2680,Z2680⟩,Z3825⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4512 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u82 Z1114 82),Z5614,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2151,Z6924,Z2151,Z2151⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z320 71),(R Z4828 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5744,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨Z2320,(R Z7074 u74 74),Z2320,Z2320⟩,Z3352⟩,⟨⟨Z553,Z4963,Z553,Z553⟩,⟨Z1756,(R Z5959 u74 74),Z1756,Z1756⟩,⟨(R Z2585 u18 18),Z7300,(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3619⟩,⟨⟨(R Z783 u48 48),Z5262,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨(R Z1923 u117 117),Z6807,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2709,Z7772,Z2709,Z2709⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4620 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1158 71),Z5653,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2198,Z6974,Z2198,Z2198⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z337 7),(R Z4849 u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1580 93),Z5776,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u126 Z2380 126),(R Z7124 u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3413⟩,⟨⟨(R u93 Z637 93),Z5006,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1793,Z6719,Z1793,Z1793⟩,⟨Z2642,Z7421,Z2642,Z2642⟩,Z3710⟩,⟨⟨(R u65 Z853 65),Z5290,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1969,Z6836,Z1969,Z1969⟩,⟨(R u62 Z2786 62),Z7827,(R u62 Z2786 62),(R u62 Z2786 62)⟩,(R Z4002 u76 76)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z4720 u63 63) u117 117) u127 127),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1197,Z5684,Z1197,Z1197⟩,⟨Z2237,Z7019,Z2237,Z2237⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u1 Z392 1),(R Z4871 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u92 Z1649 92),Z5808,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R u112 Z2432 112),(R Z7168 u74 74),(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3456⟩,⟨⟨Z687,Z5034,Z687,Z687⟩,⟨Z1828,(R Z6742 u74 74),Z1828,Z1828⟩,⟨Z2662,Z7486,Z2662,Z2662⟩,Z3763⟩,⟨⟨(R Z966 u84 84),(R (R Z5442 u63 63) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2021 71),Z6867,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z2851 u63 63),Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4466 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1078,Z5506,Z1078,Z1078⟩,⟨(R u57 Z2095 57),(R Z6898 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u104 Z2914 104)⟩,⟨⟨Z294,(R Z4771 u76 76),Z294,Z294⟩,⟨(R Z1365 u28 28),Z5715,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2271,(R Z7057 u74 74),Z2271,Z2271⟩,(R u126 (R u112 Z3302 112) 126)⟩,⟨⟨Z531,(R (R (R Z4902 u63 63) u76 76) u127 127),Z531,Z531⟩,⟨Z1726,Z5860,Z1726,Z1726⟩,⟨(R u57 Z2512 57),Z7247,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3531⟩,⟨⟨(R u71 Z740 71),(R Z5243 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u104 Z1863 104),Z6771,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u20 Z2684 20),Z7705,(R u20 Z2684 20),(R u20 Z2684 20)⟩,Z3829⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4552 u63 63) u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1126 u94 94),(R (R Z5624 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2161,Z6937,Z2161,Z2161⟩,(R u57 Z2943 57)⟩,⟨⟨(R u71 Z325 71),(R (R Z4834 u76 76) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u93 Z1487 93),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2342 u125 125),(R Z7080 u74 74),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3372⟩,⟨⟨Z561,Z4986,Z561,Z561⟩,⟨Z1761,Z6059,Z1761,Z1761⟩,⟨(R u82 Z2593 82),Z7339,(R u82 Z2593 82),(R u82 Z2593 82)⟩,Z3645⟩,⟨⟨Z798,(R (R Z5267 u63 63) u127 127),Z798,Z798⟩,⟨Z1949,Z6814,Z1949,Z1949⟩,⟨(R Z2717 u84 84),Z7792,(R Z2717 u84 84),(R Z2717 u84 84)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4682,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5659 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2213,Z6979,Z2213,Z2213⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z361 71),(R Z4856 u76 76),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1591 93),(R (R Z5782 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u126 (R u112 Z2388 112) 126),(R Z7143 u74 74),(R u126 (R u112 Z2388 112) 126),(R u126 (R u112 Z2388 112) 126)⟩,Z3424⟩,⟨⟨Z653,(R (R Z5011 u63 63) u127 127),Z653,Z653⟩,⟨Z1808,Z6725,Z1808,Z1808⟩,⟨Z2647,Z7437,Z2647,Z2647⟩,Z3716⟩,⟨⟨(R u90 (R u82 Z907 82) 90),Z5301,(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨(R u7 Z1992 7),Z6849,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z2792 62),Z7838,(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4014 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4730 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1210,(R Z5694 u117 117),Z1210,Z1210⟩,⟨Z2241,Z7033,Z2241,Z2241⟩,(R u92 Z3115 92)⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4875 u63 63) u76 76) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1663 1),Z5814,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u112 (R u104 Z2482 104) 112),Z7191,(R u112 (R u104 Z2482 104) 112),(R u112 (R u104 Z2482 104) 112)⟩,Z3472⟩,⟨⟨(R (R Z703 u74 74) u94 94),Z5049,(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨Z1838,(R Z6747 u74 74),Z1838,Z1838⟩,⟨Z2666,Z7586,Z2666,Z2666⟩,Z3780⟩,⟨⟨(R u20 Z977 20),(R (R Z5453 u63 63) u127 127),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u112 (R u104 Z2061 104) 112),Z6878,(R u112 (R u104 Z2061 104) 112),(R u112 (R u104 Z2061 104) 112)⟩,(R (R Z2873 u117 117) u127 127),Z4214⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4478,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1100,Z5589,Z1100,Z1100⟩,⟨(R u121 Z2119 121),Z6905,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u104 Z2921 104)⟩,⟨⟨Z298,(R Z4775 u76 76),Z298,Z298⟩,⟨(R u92 Z1374 92),(R Z5728 u117 117),(R u92 Z1374 92),(R u92 Z1374 92)⟩,⟨(R u112 Z2279 112),(R Z7062 u74 74),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3318⟩,⟨⟨(R Z541 u76 76),Z4927,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1743,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1743,Z1743⟩,⟨(R u121 Z2542 121),Z7269,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3579⟩,⟨⟨(R u71 Z748 71),Z5250,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1894,Z6776,Z1894,Z1894⟩,⟨Z2694,Z7711,Z2694,Z2694⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4586 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1137 7),Z5640,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2183 u122 122),Z6942,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z329 71),(R Z4839 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5753,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2348,(R Z7100 u74 74),Z2348,Z2348⟩,Z3378⟩,⟨⟨(R Z572 u28 28),Z4991,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1765,Z6527,Z1765,Z1765⟩,⟨(R u82 Z2602 82),Z7371,(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3658⟩,⟨⟨(R Z805 u76 76),(R Z5273 u117 117),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u104 Z1954 104),Z6822,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z2741,Z7806,Z2741,Z2741⟩,Z3879⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4698,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5668 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2223,Z6988,Z2223,Z2223⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z365 71),(R Z4860 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5787 u63 63) u127 127),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2394 126),(R Z7150 u74 74),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3430⟩,⟨⟨Z664,Z5018,Z664,Z664⟩,⟨Z1816,(R Z6732 u74 74),Z1816,Z1816⟩,⟨Z2652,Z7461,Z2652,Z2652⟩,Z3735⟩,⟨⟨Z917,(R (R Z5306 u63 63) u127 127),Z917,Z917⟩,⟨(R u7 Z1997 7),Z6857,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 Z2815 126),(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4736 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1228,Z5700,Z1228,Z1228⟩,⟨Z2246,(R Z7041 u74 74),Z2246,Z2246⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z453,(R (R (R Z4882 u63 63) u76 76) u127 127),Z453,Z453⟩,⟨(R u65 Z1692 65),(R (R Z5831 u63 63) u127 127),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 (R u104 Z2489 104) 112),Z7200,(R u112 (R u104 Z2489 104) 112),(R u112 (R u104 Z2489 104) 112)⟩,Z3509⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u104 Z1845 104),Z6752,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u20 Z2670 20),Z7610,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3787⟩,⟨⟨(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R Z5472 u63 63) u127 127),(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R u20 (R Z994 u18 18) 20) u28 28)⟩,⟨(R u104 Z2068 104),Z6883,(R u104 Z2068 104),(R u104 Z2068 104)⟩,(R (R Z2877 u117 117) u127 127),Z4246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4502,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1106,Z5606,Z1106,Z1106⟩,⟨(R u121 Z2126 121),Z6913,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z2926⟩,⟨⟨(R u7 Z315 7),(R Z4782 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1384,(R Z5739 u117 117),Z1384,Z1384⟩,⟨(R Z2292 u76 76),(R Z7067 u74 74),(R Z2292 u76 76),(R Z2292 u76 76)⟩,Z3335⟩,⟨⟨Z547,Z4934,Z547,Z547⟩,⟨Z1752,(R Z5869 u117 117),Z1752,Z1752⟩,⟨Z2560,Z7288,Z2560,Z2560⟩,Z3615⟩,⟨⟨Z770,(R (R Z5257 u63 63) u127 127),Z770,Z770⟩,⟨Z1919,Z6785,Z1919,Z1919⟩,⟨Z2700,Z7728,Z2700,Z2700⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4610,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1145 7),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2188 u74 74) u122 122),Z6965,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z333 71),(R (R Z4845 u76 76) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1553,(R (R Z5760 u63 63) u127 127),Z1553,Z1553⟩,⟨(R u62 Z2365 62),(R Z7107 u74 74),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3386⟩,⟨⟨(R Z625 u29 29),Z4997,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1787,Z6714,Z1787,Z1787⟩,⟨Z2619,Z7393,Z2619,Z2619⟩,Z3675⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5281 u117 117),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R u104 Z1962 104),Z6831,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u62 Z2777 62),Z7815,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z3983 u76 76)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z4710 u117 117),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u20 Z1187 20),(R Z5676 u117 117),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2230,Z7010,Z2230,Z2230⟩,Z3071⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4866 u76 76),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R (R Z1632 u28 28) u64 64),Z5794,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R (R Z2426 u48 48) u63 63),(R Z7156 u74 74),(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3447⟩,⟨⟨Z675,Z5027,Z675,Z675⟩,⟨Z1821,(R Z6737 u74 74),Z1821,Z1821⟩,⟨Z2658,Z7472,Z2658,Z2658⟩,Z3750⟩,⟨⟨Z956,Z5310,Z956,Z956⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6862,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z2825,(R (R (R Z4048 u63 63) u76 76) u127 127)⟩⟩,⟨⟨⟨Z247,(R Z4741 u76 76),Z247,Z247⟩,⟨Z1232,(R (R (R Z5704 u63 63) u117 117) u127 127),Z1232,Z1232⟩,⟨Z2256,(R Z7046 u74 74),Z2256,Z2256⟩,(R u62 Z3192 62)⟩,⟨⟨(R Z465 u26 26),(R Z4892 u76 76),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u65 Z1700 65),(R (R Z5836 u63 63) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u112 (R u104 Z2495 104) 112),Z7223,(R u112 (R u104 Z2495 104) 112),(R u112 (R u104 Z2495 104) 112)⟩,Z3519⟩,⟨⟨(R u7 Z719 7),Z5219,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u104 Z1850 104),Z6757,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u20 Z2676 20),Z7628,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3806⟩,⟨⟨(R Z1044 u29 29),(R Z5484 u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u112 (R u104 Z2074 104) 112),(R Z6888 u74 74),(R u112 (R u104 Z2074 104) 112),(R u112 (R u104 Z2074 104) 112)⟩,(R (R Z2902 u40 40) u64 64),Z4358⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26011 ok26011)
