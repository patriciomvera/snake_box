import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s17070 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954857687056285740) (lf 57349) (lf 57349)) (node (lf 95119232770189) (lf 107757508788272) (lf 95119232770189) (lf 95119232770189)) (lf 119311441764553) (lf 3506559)) (node (node (lf 1155085) (lf 1035953265466703936) (lf 1155085) (lf 1155085)) (lf 11584834534455804051498) (lf 61029808136231) (lf 117656804851798)) (node (node (lf 10256777031044682629126) (lf 7305658325498614562824) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 1630279) (lf 1693419988264583256) (lf 983104)) (node (node (lf 2886000675) (lf 747685504442744864) (lf 2886000675) (lf 2886000675)) (lf 53331750412361) (lf 3408193) (lf 8634031075386093895708))) (node (node (node (lf 1204363) (lf 837769594302578742) (lf 1204363) (lf 1204363)) (node (lf 104465350082726) (lf 972881979022901310) (lf 104465350082726) (lf 104465350082726)) (lf 6241820701) (lf 13422362631)) (node (node (lf 1433745) (lf 8634040113371674230868) (lf 1433745) (lf 1433745)) (lf 1564735) (lf 15436906696) (lf 125354795368476)) (node (node (lf 6862900449933387776138) (lf 972878683709308936) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 48933166964805) (lf 3178761) (lf 15301640288)) (node (node (lf 11611185285) (lf 7969885240535582031904) (lf 11611185285) (lf 11611185285)) (lf 1728707) (lf 3260753) (lf 954865381221548072))) (node (node (node (lf 13221568645) (lf 102261024358458) (lf 13221568645) (lf 13221568645)) (lf 1466531) (lf 53332287299617) (lf 954848892238331932)) (node (node (lf 5435957261) (lf 128650914381920) (lf 5435957261) (lf 5435957261)) (lf 1441187619047702576) (lf 7449927727) (lf 11543248940)) (node (node (lf 6375612447) (lf 74774173319176) (lf 6375612447) (lf 6375612447)) (lf 119310502109321) (lf 3162391) (lf 6715389547731715719196)) (node (node (lf 1035927981531652230) (lf 972867685371740196) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 52232775720983) (lf 3539301) (lf 125352379449384))) (node (node (node (lf 9740061023700435124228) (lf 102262635233338) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 11437512784544503480342) (lf 15772442819) (lf 100064618610742)) (node (node (lf 1237139) (lf 720650710391455752) (lf 1237139) (lf 1237139)) (lf 55531042021443) (lf 958565) (lf 12482773050)) (node (node (lf 14966841503) (lf 7969849206241004863510) (lf 14966841503) (lf 14966841503)) (lf 13557596300) (lf 3162407) (lf 7822257242551085383708)) (node (node (lf 102816082649251) (lf 7969849215037097885734) (lf 102816082649251) (lf 102816082649251)) (lf 8191327264458147414166) (lf 3473785) (lf 900814488306450476)))) (node (node (node (node (lf 548869) (lf 1035922479141093420) (lf 548869) (lf 548869)) (node (lf 11611177100) (lf 118753162035248) (lf 11611177100) (lf 11611177100)) (lf 14564376776) (lf 117656804573195)) (node (node (lf 10537279629) (lf 128650914381888) (lf 10537279629) (lf 10537279629)) (lf 105015911211163) (lf 13208400238163494748198) (lf 9060679776)) (node (node (lf 819742003734659206) (lf 8191102041038283653128) (lf 819742003734659206) (lf 819742003734659206)) (lf 98531217785703672605851654) (lf 761917) (lf 125357748158536)) (node (node (lf 15235063971) (lf 972865486348222496) (lf 15235063971) (lf 15235063971)) (lf 1513262256791076880) (lf 3195205) (lf 1053928081825988636))) (node (node (node (lf 1597587) (lf 1026920777310011446) (lf 1597587) (lf 1597587)) (node (lf 35737416605713) (lf 7969885260326791331908) (lf 35737416605713) (lf 35737416605713)) (lf 6510338079) (lf 14227767303)) (node (node (lf 1695883) (lf 1053958868151566420) (lf 1695883) (lf 1695883)) (lf 4362592311) (lf 13355938164705535475754) (lf 11543085096)) (node (node (lf 10478020867438799962124) (lf 7305793433487435923464) (lf 10478020867438799962124) (lf 10478020867438799962124)) (lf 48933166964745) (lf 3293449) (lf 128658162139236)) (node (node (lf 1368103) (lf 828753601907441700) (lf 1368103) (lf 1368103)) (lf 51133264076869) (lf 3490133) (lf 6442975272))) (node (node (node (lf 1351813) (lf 7822320309438543102010) (lf 1351813) (lf 1351813)) (lf 12282388627) (lf 12986944727638820388896) (lf 117656804573224)) (node (node (lf 3288604689) (lf 6124994647185017716744) (lf 3288604689) (lf 3288604689)) (lf 1597507) (lf 974899) (lf 11543511084)) (node (node (lf 4228112407) (lf 7969732107153134878732) (lf 4228112407) (lf 4228112407)) (lf 1486230763019452426) (lf 3326231) (lf 7822194192156302082076)) (node (node (lf 26940786647049) (lf 101166210220070) (lf 26940786647049) (lf 26940786647049)) (lf 119311441748167) (lf 3441003) (lf 819749696624312364))) (node (node (node (lf 900799099506311300) (lf 109959216431168) (lf 900799099506311300) (lf 900799099506311300)) (lf 101717107859607) (lf 59930162274341) (lf 109960223064128)) (node (node (lf 10403111059) (lf 7453205256490795139080) (lf 10403111059) (lf 10403111059)) (lf 14295802051) (lf 8121147495) (lf 12483035194)) (node (node (lf 53330676293649) (lf 891795194960723990) (lf 53330676293649) (lf 53330676293649)) (lf 6376005711) (lf 3457321) (lf 954848888547180572)) (node (node (lf 8633913991695816810634) (lf 891803991053746214) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 9076798001593970114710) (lf 3219847) (lf 1026915279751872556)))) (node (node (node (node (lf 548883) (lf 1035922480349102124) (lf 548883) (lf 548883)) (node (lf 4228259887) (lf 891817192172601406) (lf 4228259887) (lf 4228259887)) (lf 14966939803) (lf 1138728)) (node (node (lf 11610988677) (lf 963880277863219272) (lf 11610988677) (lf 11610988677)) (lf 104466155389082) (lf 16577781927) (lf 94568469331996)) (node (node (lf 10404224882845061103626) (lf 891787497708060680) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 127008023044291) (lf 210014640652350) (lf 14227865684)) (node (node (lf 12013887651) (lf 101165807829024) (lf 12013887651) (lf 12013887651)) (lf 5839167571) (lf 3260743) (lf 1053928082765594652))) (node (node (node (lf 2483101701) (lf 8412670160794827784246) (lf 2483101701) (lf 2483101701)) (node (lf 11215908654132681310224) (lf 972886378545872966) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 14967038111) (lf 1106016)) (node (node (lf 1433759) (lf 1053958869091172436) (lf 1433759) (lf 1433759)) (lf 105015911309487) (lf 15772237994) (lf 13422362664)) (node (node (lf 10805813403) (lf 882780301137838088) (lf 10805813403) (lf 10805813403)) (lf 48933703852041) (lf 3244301) (lf 774704900767809564)) (node (node (lf 88858040197222780681601030) (lf 101166076002340) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 12544308438262711230532) (lf 3318163) (lf 109959216431144))) (node (node (node (lf 73735) (lf 954865382027067450) (lf 73735) (lf 73735)) (lf 1466533) (lf 7181492323) (lf 9060679720)) (node (node (lf 10805715085) (lf 7969669054559328321544) (lf 10805715085) (lf 10805715085)) (lf 13356277955) (lf 2023651) (lf 11543707692)) (node (node (lf 10805829783) (lf 8191327223218675843084) (lf 10805829783) (lf 10805829783)) (lf 1663171) (lf 3391773) (lf 8633850931400998748188)) (node (node (lf 1400875) (lf 882806693175001126) (lf 1400875) (lf 1400875)) (lf 119311441649815) (lf 3342703) (lf 7379535393577343860780))) (node (node (node (lf 106507) (lf 1053958868151468096) (lf 106507) (lf 106507)) (lf 7010591510958326464662) (lf 13134604257418382180388) (lf 109957605818375)) (node (node (lf 1286291) (lf 828752500516749320) (lf 1286291) (lf 1286291)) (lf 15369576645) (lf 974935) (lf 12483231802)) (node (node (lf 88521290514576) (lf 828753601236353050) (lf 88521290514576) (lf 88521290514576)) (lf 7449731147) (lf 3244337) (lf 1035913683047809052)) (node (node (lf 26941055131685) (lf 972868786359828518) (lf 26941055131685) (lf 26941055131685)) (lf 66526426882133) (lf 3441021) (lf 7822320301741961707564)))) (node (node (node (node (lf 1204357) (lf 837769592691966006) (lf 1204357) (lf 1204357)) (node (lf 7449468967) (lf 107764488208452) (lf 7449468967) (lf 7449468967)) (lf 14899822746) (lf 12483387450)) (node (node (lf 81605370723245044590002182) (lf 1035937873511891016) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 4094124061) (lf 1892581) (lf 109961632350236)) (node (node (lf 12550643867) (lf 855785093397463048) (lf 12550643867) (lf 12550643867)) (lf 8486466154191170060422) (lf 3318163) (lf 14362083414)) (node (node (lf 55528357437477) (lf 7305793446681575456800) (lf 55528357437477) (lf 55528357437477)) (lf 14295916691) (lf 3342667) (lf 94564442800168))) (node (node (node (lf 4630814725) (lf 1026920778652483638) (lf 4630814725) (lf 4630814725)) (node (lf 3959840803) (lf 118754638495824) (lf 3959840803) (lf 3959840803)) (lf 53332690018385) (lf 15704580202)) (node (node (lf 1187857) (lf 1053959968602800214) (lf 1187857) (lf 1187857)) (lf 105015844126878) (lf 7315742765) (lf 15704342568)) (node (node (lf 1302559) (lf 891787500392595464) (lf 1302559) (lf 1302559)) (lf 14564270279) (lf 3244303) (lf 954848888546983964)) (node (node (lf 127005875298467) (lf 7969849213937586257956) (lf 127005875298467) (lf 127005875298467)) (lf 14564368581) (lf 3391845) (lf 1053959967663112232))) (node (node (node (lf 1122439) (lf 954865383637680186) (lf 1122439) (lf 1122439)) (lf 34638307581975) (lf 15369789603) (lf 94564442800135)) (node (node (lf 1812127763) (lf 693629114774667272) (lf 1812127763) (lf 1812127763)) (lf 13624729795) (lf 1859763) (lf 117659958689846)) (node (node (lf 12819095707) (lf 7010510428015306260502) (lf 12819095707) (lf 12819095707)) (lf 15772246211) (lf 3244321) (lf 7822239228152575868956)) (node (node (lf 129204361732267) (lf 972878685722574886) (lf 129204361732267) (lf 129204361732267)) (lf 135804653068487) (lf 3375481) (lf 8412553061706957799468))) (node (node (node (lf 1155211) (lf 125351037239360) (lf 1155211) (lf 1155211)) (lf 9076653869361651826838) (lf 15369543845) (lf 109960223457352)) (node (node (lf 1745029) (lf 747672308155727880) (lf 1745029) (lf 1745029)) (lf 14295801989) (lf 16577650871) (lf 786496)) (node (node (lf 10805821584) (lf 738678303040503840) (lf 10805821584) (lf 10805821584)) (lf 13893198023) (lf 3359035) (lf 900805693824106524)) (node (node (lf 59926672416805) (lf 104465953177648) (lf 59926672416805) (lf 59926672416805)) (lf 53332287332425) (lf 3359103) (lf 954857685445673004))))) (node (node (node (node (node (lf 90117) (lf 8412679162496524402732) (lf 90117) (lf 90117)) (node (lf 11611226276) (lf 972885277557686320) (lf 11611226276) (lf 11611226276)) (lf 119311374647496) (lf 3539327)) (node (node (lf 9887580933094851559428) (lf 1053967664244621376) (lf 9887580933094851559428) (lf 9887580933094851559428)) (lf 11584834534455804051482) (lf 65427854647335) (lf 125353386082400)) (node (node (lf 10256777044239291965446) (lf 7453232278088559411208) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 56630151028807) (lf 206716307144792) (lf 116561655005256)) (node (node (lf 11208532131) (lf 828755800662294560) (lf 11208532131) (lf 11208532131)) (lf 53331750363153) (lf 3440961) (lf 954848890963263516))) (node (node (node (lf 1335435) (lf 954863182198341686) (lf 1335435) (lf 1335435)) (node (lf 35737416622125) (lf 8191327250706466537534) (lf 35737416622125) (lf 35737416622125)) (lf 1826911) (lf 13422878792)) (node (node (lf 1695889) (lf 963886876543598676) (lf 1695889) (lf 1695889)) (lf 35738356244535) (lf 1925227) (lf 126454307012636)) (node (node (lf 1286173) (lf 999900281473581064) (lf 1286173) (lf 1286173)) (lf 40136939708425) (lf 3211529) (lf 15435874400)) (node (node (lf 15369347237) (lf 972865486348484640) (lf 15369347237) (lf 15369347237)) (lf 1728659) (lf 3342673) (lf 102261024309288))) (node (node (node (lf 1155205) (lf 1026922976333267002) (lf 1155205) (lf 1155205)) (lf 1466515) (lf 12986944728738600517712) (lf 963856091224653852)) (node (node (lf 2214731785) (lf 1035953266674679908) (lf 2214731785) (lf 2214731785)) (lf 1441187619047702560) (lf 13503516619794991923246) (lf 109962706092076)) (node (node (lf 2080595991) (lf 8191327221019652587528) (lf 2080595991) (lf 2080595991)) (lf 13490495625) (lf 3227927) (lf 6862963500321660567580)) (node (node (lf 26940786663461) (lf 8191327236412815376420) (lf 26940786663461) (lf 26940786663461)) (lf 48934106488855) (lf 3457383) (lf 128650914381864))) (node (node (node (lf 9740205138888510980100) (lf 954873077803057216) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 105015777091751) (lf 15772442787) (lf 1035927978913873974)) (node (node (lf 1269907) (lf 828750301493461000) (lf 1269907) (lf 1269907)) (lf 55531042054213) (lf 958549) (lf 109963645616186)) (node (node (lf 1318945) (lf 7305793441184017317910) (lf 1318945) (lf 1318945)) (lf 1605772) (lf 3211559) (lf 837755299040804892)) (node (node (lf 129204361715875) (lf 7305793449980110340134) (lf 129204361715875) (lf 129204361715875)) (lf 9076798002144061571222) (lf 3506553) (lf 954857684640202796)))) (node (node (node (node (lf 548871) (lf 1053936877919010860) (lf 548871) (lf 548871)) (node (lf 1433647) (lf 999917870841004080) (lf 1433647) (lf 1433647)) (lf 14564360392) (lf 9060483083)) (node (node (lf 11611021453) (lf 7896161336625625464904) (lf 11611021453) (lf 11611021453)) (lf 102816351084699) (lf 15504007367) (lf 1053968765702455398)) (node (node (lf 963857191810515078) (lf 747672312316477448) (lf 963857191810515078) (lf 963857191810515078)) (lf 98531217821735768159698950) (lf 1711431637323710524) (lf 128656283091016)) (node (node (lf 11476983971) (lf 855785095008075808) (lf 11476983971) (lf 11476983971)) (lf 12396644407632502259728) (lf 3162439) (lf 85769960816668))) (node (node (node (lf 1597603) (lf 1035927976698970166) (lf 1597603) (lf 1597603)) (node (lf 35737416572945) (lf 972885277557784644) (lf 35737416572945) (lf 35737416572945)) (lf 6376054815) (lf 14228185172)) (node (node (lf 1302663) (lf 116556286394452) (lf 1302663) (lf 1302663)) (lf 4362592287) (lf 13355929156955920744490) (lf 12214255656)) (node (node (lf 10478164998020239958042) (lf 882780299124572168) (lf 10478164998020239958042) (lf 10478164998020239958042)) (lf 48933703852101) (lf 3326217) (lf 15301804132)) (node (node (lf 30239321546787) (lf 7305658340891777351716) (lf 30239321546787) (lf 30239321546787)) (lf 102762974726248130400632900) (lf 3359063) (lf 125351036977192))) (node (node (node (lf 1613957) (lf 900822186498523194) (lf 1613957) (lf 1613957)) (lf 12550824099) (lf 1859683) (lf 6442778631)) (node (node (lf 5436088337) (lf 7231799291609604079624) (lf 5436088337) (lf 5436088337)) (lf 4765294659) (lf 811091) (lf 125355869110316)) (node (node (lf 6375596055) (lf 828753600296828940) (lf 6375596055) (lf 6375596055)) (lf 12175328513094792527882) (lf 3162395) (lf 774704904257503260)) (node (node (lf 1333091880732508196) (lf 891803990382477350) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 122610110881991) (lf 3457387) (lf 8412535047308448284716))) (node (node (node (lf 900799099506311300) (lf 116554675683392) (lf 900799099506311300) (lf 900799099506311300)) (lf 135802102669479) (lf 13134604257418382426180) (lf 9060483136)) (node (node (lf 12013723795) (lf 720650712538939400) (lf 12013723795) (lf 12013723795)) (lf 15369543875) (lf 8121147479) (lf 125356808634426)) (node (node (lf 10625612834976808796176) (lf 7969885235038023893014) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 7449747535) (lf 3260715) (lf 963856087936139292)) (node (node (lf 8633913990596238000266) (lf 7969885243834116915238) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 1777753) (lf 3375485) (lf 1035922479140831276)))) (node (node (node (node (lf 548899) (lf 1053936878858616876) (lf 548899) (lf 548899)) (node (lf 7449485359) (lf 104465953325118) (lf 7449485359) (lf 7449485359)) (lf 14161633435) (lf 11543830572)) (node (node (lf 11611119757) (lf 1053952271081799752) (lf 11611119757) (lf 11611119757)) (lf 102816283967642) (lf 15503777959) (lf 100066027552796)) (node (node (lf 10671595675) (lf 74772159791112) (lf 10671595675) (lf 10671595675)) (lf 127008023109831) (lf 210014640521278) (lf 125358553464916)) (node (node (lf 15235113123) (lf 972878685319921696) (lf 15235113123) (lf 15235113123)) (lf 14430150867) (lf 3293511) (lf 837764092583575592))) (node (node (node (lf 4630585349) (lf 1026920777310273590) (lf 4630585349) (lf 4630585349)) (node (lf 3959873587) (lf 8191327257303536304202) (lf 3959873587) (lf 3959873587)) (lf 122609909481630) (lf 1138784)) (node (node (lf 1695903) (lf 1026938369496318038) (lf 1695903) (lf 1695903)) (lf 105015911309471) (lf 129207784521898) (lf 14227767336)) (node (node (lf 10537361549) (lf 891787498379329544) (lf 10537361549) (lf 10537361549)) (lf 119310502125765) (lf 3326221) (lf 819740897712603164)) (node (node (lf 88859811084653856798556166) (lf 891802890870849572) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 119311307530437) (lf 3440993) (lf 116554675683368))) (node (node (node (lf 188423) (lf 8412670162993851039802) (lf 188423) (lf 188423)) (lf 1515685) (lf 15504023779) (lf 819749699509993516)) (node (node (lf 10805715081) (lf 8191029983444245594120) (lf 10805715081) (lf 10805715081)) (lf 13624713411) (lf 2023635) (lf 12214337590)) (node (node (lf 12819112095) (lf 972854492708667404) (lf 12819112095) (lf 12819112095)) (lf 15772246211) (lf 3490077) (lf 774704905868115996)) (node (node (lf 58827831877675) (lf 891813892429758502) (lf 58827831877675) (lf 58827831877675)) (lf 122609976631495) (lf 3482023) (lf 7822257251347178405932))) (node (node (node (lf 221195) (lf 116556286296128) (lf 221195) (lf 221195)) (lf 9076653869361651925158) (lf 15369789637) (lf 109960223260744)) (node (node (lf 1745043) (lf 7305649318299359805448) (lf 1745043) (lf 1745043)) (lf 13490495621) (lf 974903) (lf 13422362688)) (node (node (lf 88521290514576) (lf 7969849208440028119066) (lf 88521290514576) (lf 88521290514576)) (lf 6375989319) (lf 3309873) (lf 1053928081825726492)) (node (node (lf 26941055131661) (lf 972870983906361386) (lf 26941055131661) (lf 26941055131661)) (lf 53332287348809) (lf 3473789) (lf 900814489917128748)))) (node (node (node (node (lf 1335429) (lf 8412553067204515938358) (lf 1335429) (lf 1335429)) (node (lf 11745452199) (lf 108863999836230) (lf 11745452199) (lf 11745452199)) (lf 14094516378) (lf 524295)) (node (node (lf 1187979) (lf 1053952272021405768) (lf 1187979) (lf 1187979)) (lf 4362575917) (lf 15504023753) (lf 116558702215196)) (node (node (lf 102815008776339) (lf 882806691161735176) (lf 102815008776339) (lf 102815008776339)) (lf 8486466157489772093574) (lf 3514795) (lf 125358687682646)) (node (node (lf 10773348921001831055364) (lf 882793493264105504) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 1761491) (lf 3178833) (lf 100059853537320))) (node (node (node (lf 9463472261) (lf 900822184887844922) (lf 9463472261) (lf 9463472261)) (node (lf 3959840787) (lf 999917871914795096) (lf 3959840787) (lf 3959840787)) (lf 53332690018337) (lf 15704612970)) (node (node (lf 1140957193) (lf 1035953265466703968) (lf 1140957193) (lf 1140957193)) (lf 105015575691422) (lf 7315693613) (lf 983080)) (node (node (lf 2214846491) (lf 909801896888844296) (lf 2214846491) (lf 2214846491)) (lf 119310502125705) (lf 3260687) (lf 85768349745180)) (node (node (lf 819750800901554310) (lf 882795692287361060) (lf 819750800901554310) (lf 819750800901554310)) (lf 118761551708356) (lf 3424613) (lf 117655797940264))) (node (node (node (lf 1237127) (lf 8412679170193105797178) (lf 1237127) (lf 1237127)) (lf 11437260579116744491030) (lf 15772475619) (lf 94567060471852)) (node (node (lf 3422740499) (lf 7969687068957837836296) (lf 3422740499) (lf 3422740499)) (lf 14161600707) (lf 1728691) (lf 12214599734)) (node (node (lf 14966579355) (lf 747680006884605974) (lf 14966579355) (lf 14966579355)) (lf 13624713357) (lf 3277089) (lf 819740900531290140)) (node (node (lf 102815948431523) (lf 999900283486847014) (lf 102815948431523) (lf 102815948431523)) (lf 122609976533143) (lf 3408249) (lf 8486340038001930223660))) (node (node (node (lf 1269899) (lf 126450683084864) (lf 1269899) (lf 1269899)) (lf 9076653868811560468630) (lf 125909249589412) (lf 116557561462868)) (node (node (lf 116558702723204) (lf 828753600028393480) (lf 116558702723204) (lf 116558702723204)) (lf 15369543813) (lf 135805122822326) (lf 15301640256)) (node (node (lf 10805805200) (lf 7969732118148251156512) (lf 10805805200) (lf 10805805200)) (lf 14966972619) (lf 3391803) (lf 8633977032190565351452)) (node (node (lf 90671650296583557193433100) (lf 118759604551728) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (lf 66526963769429) (lf 3383707) (lf 8412670155297269645356))))) (node (node (node (node (node (lf 155653) (lf 963864886311043116) (lf 155653) (lf 155653)) (node (lf 11611226252) (lf 108857020432432) (lf 11611226252) (lf 11611226252)) (lf 14564376788) (lf 1105931)) (node (node (lf 9887652990688889487364) (lf 125352379449408) (lf 9887652990688889487364) (lf 9887652990688889487364)) (lf 11584834534455803985946) (lf 13208400242012121219142) (lf 126452897726560)) (node (node (lf 84023517546408279781031942) (lf 747672310303211528) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 56630687899719) (lf 893021) (lf 117661166649416)) (node (node (lf 11476967587) (lf 7969759139746015428640) (lf 11476967587) (lf 11476967587)) (lf 12396644407632502259728) (lf 3522881) (lf 1026906483659112476))) (node (node (node (lf 1597579) (lf 963870381587300406) (lf 1597579) (lf 1597579)) (node (lf 35737416622121) (lf 972881980499361854) (lf 35737416622121) (lf 35737416622121)) (lf 6510338135) (lf 13422362635)) (node (node (lf 1302667) (lf 1026937269984690260) (lf 1302667) (lf 1302667)) (lf 4362592315) (lf 61030076604459) (lf 128653330300956)) (node (node (lf 18143888236557) (lf 7969849198544423469064) (lf 18143888236557) (lf 18143888236557)) (lf 48933703852103) (lf 3227913) (lf 15704342624)) (node (node (lf 15369281669) (lf 8191327234213792120864) (lf 15369281669) (lf 15369281669)) (lf 1744981) (lf 3391829) (lf 1026922976333217832))) (node (node (node (lf 11074117765) (lf 1053944574500143162) (lf 11074117765) (lf 11074117765)) (lf 12550856883) (lf 12986944728738600517664) (lf 85771235885084)) (node (node (lf 3288473609) (lf 1053967665184194660) (lf 3288473609) (lf 3288473609)) (lf 1441187619047604256) (lf 974947) (lf 116559775957036)) (node (node (lf 4228112411) (lf 972852293685411848) (lf 4228112411) (lf 4228112411)) (lf 14564270217) (lf 3277079) (lf 774704902110019612)) (node (node (lf 22542605918217) (lf 972867686848200740) (lf 22542605918217) (lf 22542605918217)) (lf 52232641372183) (lf 3359083) (lf 6863008545114027376684))) (node (node (node (lf 79791760605864921497911300) (lf 109957605818432) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 105015777091735) (lf 8634112179769926238370) (lf 102263641866298)) (node (node (lf 1466515) (lf 7231844327605877866504) (lf 1466515) (lf 1466515)) (lf 11953868501719538221060) (lf 2023543) (lf 116560715481146)) (node (node (lf 53330676293663) (lf 882787995705966614) (lf 53330676293663) (lf 53330676293663)) (lf 5436465227) (lf 3227943) (lf 8412553052910864777244)) (node (node (lf 129205167022243) (lf 882796791798988838) (lf 129205167022243) (lf 129205167022243)) (lf 9076770979996205891734) (lf 3539321) (lf 963864884029161516)))) (node (node (node (node (lf 548875) (lf 94566053838892) (lf 548875) (lf 548875)) (node (lf 3288719403) (lf 118754638495792) (lf 3288719403) (lf 3288719403)) (lf 14967005387) (lf 10470088732)) (node (node (lf 95118293049477) (lf 954873078608461896) (lf 95118293049477) (lf 95118293049477)) (lf 104466155454634) (lf 15504007335) (lf 126452897874022)) (node (node (lf 1269787) (lf 101164196954120) (lf 1269787) (lf 1269787)) (lf 118210990497987) (lf 7449862207) (lf 13422755912)) (node (node (lf 12013854883) (lf 882806692772347936) (lf 12013854883) (lf 12013854883)) (lf 1513262256791027728) (lf 3211591) (lf 8634103132980131954716))) (node (node (node (lf 7158066364012550996100) (lf 100063611715638) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11215841098488869093392) (lf 972886377069412422) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 12913153249393488019486) (lf 14362001415)) (node (node (lf 1433735) (lf 1026937271326900308) (lf 1433735) (lf 1433735)) (lf 34638576148527) (lf 15772434634) (lf 12482723880)) (node (node (lf 85837127663781805736280076) (lf 7969876220142187741192) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 44535120437257) (lf 3178765) (lf 15436021862)) (node (node (lf 30239724216359) (lf 7969741127546529169444) (lf 30239724216359) (lf 30239724216359)) (lf 12544308438262711230546) (lf 3162463) (lf 128649974513704))) (node (node (node (lf 13221798021) (lf 8633977048683239768122) (lf 13221798021) (lf 13221798021)) (lf 12550824083) (lf 6913040483) (lf 9060483112)) (node (node (lf 5436219409) (lf 7305586267904576503816) (lf 5436219409) (lf 5436219409)) (lf 5033730115) (lf 679987) (lf 126455380754476)) (node (node (lf 6375858207) (lf 7969759128750899150860) (lf 6375858207) (lf 6375858207)) (lf 1695947) (lf 3195163) (lf 8412490002516081475612)) (node (node (lf 1333088032240467976) (lf 972868784883105830) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 122610110881943) (lf 3285391) (lf 8633895976193365557292))) (node (node (node (lf 109960357789828) (lf 1026937269984591936) (lf 109960357789828) (lf 109960357789828)) (lf 105015642841239) (lf 13134604257418382426148) (lf 126452897726528)) (node (node (lf 14161207443) (lf 7969714090555602108424) (lf 14161207443) (lf 14161207443)) (lf 125908377182403) (lf 8121147447) (lf 126456320278586)) (node (node (lf 10625756950164884652048) (lf 972859988790345750) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 5302214727) (lf 3391789) (lf 85768349941788)) (node (node (lf 8633913991695749628042) (lf 972868784883367974) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 53332287348821) (lf 3391869) (lf 1053936877918748716)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822257256844736544822) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 4228243499) (lf 972881985465417790) (lf 4228243499) (lf 4228243499)) (lf 14899888330) (lf 12214919222)) (node (node (lf 6346382602072256233604) (lf 109959216627784) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 4362575931) (lf 127008828350631) (lf 102265050841116)) (node (node (lf 102814874558611) (lf 972852292208689160) (lf 102814874558611) (lf 102814874558611)) (lf 7896134315035445444742) (lf 3187075) (lf 128657088397396)) (node (node (lf 8338730055520019054755) (lf 999900283084193824) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1745107) (lf 3162443) (lf 94562295316520))) (node (node (node (lf 2483134469) (lf 1035927976699232310) (lf 2483134469) (lf 2483134469)) (node (lf 3691405347) (lf 972888577569128522) (lf 3691405347) (lf 3691405347)) (lf 53332690051161) (lf 15301927012)) (node (node (lf 1695919) (lf 117655798022230) (lf 1695919) (lf 1695919)) (lf 105015844192430) (lf 129207784521898) (lf 786472)) (node (node (lf 10805813389) (lf 7969885227341442498568) (lf 10805813389) (lf 10805813389)) (lf 13490512069) (lf 3162383) (lf 837755296490520604)) (node (node (lf 88859811120685952419553286) (lf 972867685371478052) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 14564368595) (lf 3490145) (lf 1053958868151468072))) (node (node (node (lf 319495) (lf 8486457139288823463994) (lf 319495) (lf 319495)) (lf 12349489316) (lf 15772459235) (lf 837764092583575559)) (node (node (lf 87970662154376) (lf 7231817306008113594376) (lf 87970662154376) (lf 87970662154376)) (lf 14161584323) (lf 2023603) (lf 109963377180726)) (node (node (lf 14966595743) (lf 828750302432985110) (lf 14966595743) (lf 14966595743)) (lf 1925323) (lf 3178785) (lf 6863008536317934354460)) (node (node (lf 90068884478223274941366282) (lf 909828290939273254) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 122609976631447) (lf 3359091) (lf 7896044227642150830124))) (node (node (node (lf 352267) (lf 1026938369496236096) (lf 352267) (lf 352267)) (lf 9076653869361651925142) (lf 15369789605) (lf 1035937874518523976)) (node (node (lf 1286277) (lf 738665111048454152) (lf 1286277) (lf 1286277)) (lf 125908377215173) (lf 16577781975) (lf 14227767360)) (node (node (lf 10805821596) (lf 972862189290061850) (lf 10805821596) (lf 10805821596)) (lf 7449731143) (lf 3359031) (lf 85769960554524)) (node (node (lf 24741897609229) (lf 972878685991010346) (lf 24741897609229) (lf 24741897609229)) (lf 66526963769431) (lf 3506557) (lf 8486403088396713525292)))) (node (node (node (node (lf 1597573) (lf 8486340043499488362550) (lf 1597573) (lf 1597573)) (node (lf 12819226795) (lf 972886383511928902) (lf 12819226795) (lf 12819226795)) (lf 6510321749) (lf 1105984)) (node (node (lf 1187975) (lf 963886874932985940) (lf 1187975) (lf 1187975)) (lf 4362575901) (lf 1892553) (lf 117658213859356)) (node (node (lf 12550660251) (lf 891813890416492552) (lf 12550660251) (lf 12550660251)) (lf 1646665) (lf 3547567) (lf 128657222615126)) (node (node (lf 11611185315) (lf 7969876233336327274528) (lf 11611185315) (lf 11611185315)) (lf 14430134467) (lf 3211601) (lf 100062001020968))) (node (node (node (lf 1122437) (lf 954865381221597242) (lf 1122437) (lf 1122437)) (lf 1499315) (lf 53332689952801) (lf 1106040)) (node (node (lf 2214731789) (lf 125352379449440) (lf 2214731789) (lf 2214731789)) (lf 860289795624386718) (lf 7449960551) (lf 100067101294636)) (node (node (lf 2214846487) (lf 972852292208951304) (lf 2214846487) (lf 2214846487)) (lf 13490512009) (lf 3293455) (lf 1026906483658653724)) (node (node (lf 1035923583015338118) (lf 891802891542118436) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1761367) (lf 3457381) (lf 128649974775848))) (node (node (node (lf 1368199) (lf 1026922976333529146) (lf 1368199) (lf 1368199)) (lf 11437512784544503578662) (lf 15504007363) (lf 94564442800139)) (node (node (lf 5570224147) (lf 6051252706886319079432) (lf 5570224147) (lf 5570224147)) (lf 15235342531) (lf 135255098540210) (lf 125356540198966)) (node (node (lf 12819095703) (lf 101165136478230) (lf 12819095703) (lf 12819095703)) (lf 1654980) (lf 3326241) (lf 8486322014807327686684)) (node (node (lf 129204227498147) (lf 101166210727974) (lf 129204227498147) (lf 129204227498147)) (lf 135804653068439) (lf 3424633) (lf 8633913990591875072044))) (node (node (node (lf 1400971) (lf 128649974775872) (lf 1400971) (lf 1400971)) (lf 1515702) (lf 1892455) (lf 116557293224020)) (node (node (lf 1237015) (lf 7010510420318724866056) (lf 1237015) (lf 1237015)) (lf 125908377182341) (lf 1693419988264583256) (lf 15435874368)) (node (node (lf 1335331) (lf 747685502295261216) (lf 1335331) (lf 1335331)) (lf 14966972615) (lf 3350935) (lf 8412670146501176623132)) (node (node (lf 90673421238059478307651620) (lf 122058139484208) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 66526426865737) (lf 3408255) (lf 8486457131592242069548))))) (node (node (node (node (node (lf 286725) (lf 1026915279752134700) (lf 286725) (lf 286725)) (node (lf 95119165653132) (lf 972886377069330480) (lf 95119165653132) (lf 95119165653132)) (lf 119311374647496) (lf 100064618266635)) (node (node (lf 95118293082253) (lf 126451891093568) (lf 95118293082253) (lf 95118293082253)) (lf 105015911276699) (lf 13208400242012121219110) (lf 128651921014880)) (node (node (lf 118209782145171) (lf 7969741112153366380552) (lf 118209782145171) (lf 118209782145171)) (lf 98530627489893313900199942) (lf 892989) (lf 13422559304)) (node (node (lf 12013838499) (lf 101165807566880) (lf 12013838499) (lf 12013838499)) (lf 1513254010252492816) (lf 3547567) (lf 1035913683048071196))) (node (node (node (lf 1335443) (lf 100062001102902) (lf 1335443) (lf 1335443)) (node (lf 35737416605737) (lf 891820483728162884) (lf 35737416605737) (lf 35737416605737)) (lf 6510338127) (lf 13422911560)) (node (node (lf 1433739) (lf 1035944469373648980) (lf 1433739) (lf 1433739)) (lf 35738356211759) (lf 13355938164705535475786) (lf 10469965852)) (node (node (lf 51129505521677) (lf 8191210127429340741640) (lf 51129505521677) (lf 51129505521677)) (lf 44535120453641) (lf 3260681) (lf 983136)) (node (node (lf 1026915284114751620) (lf 972865487824945184) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 51132995625029) (lf 3424597) (lf 116553870213160))) (node (node (node (lf 13221601413) (lf 102262634971194) (lf 13221601413) (lf 13221601413)) (lf 12282388643) (lf 12986944728738332016672) (lf 109960223064104)) (node (node (lf 5435957257) (lf 74774643081224) (lf 5435957257) (lf 5435957257)) (lf 1441187618913386528) (lf 974931) (lf 117659287601196)) (node (node (lf 6375596059) (lf 999873891449683976) (lf 6375596059) (lf 6375596059)) (lf 1663051) (lf 3293463) (lf 7379472334386467536924)) (node (node (lf 26940786663433) (lf 828755801064947750) (lf 26940786663433) (lf 26940786663433)) (lf 103367511405016791359471638) (lf 3391851) (lf 819749694476828716))) (node (node (node (lf 79174032212100) (lf 1053952271081603136) (lf 79174032212100) (lf 79174032212100)) (lf 135802505339063) (lf 1876069) (lf 1035930177937129530)) (node (node (lf 1728659) (lf 7305631303900850290696) (lf 1728659) (lf 1728659)) (lf 13490495683) (lf 991351) (lf 117660227125306)) (node (node (lf 53330676293661) (lf 7969876227838769135638) (lf 53330676293661) (lf 53330676293661)) (lf 5436465223) (lf 3309863) (lf 8633913981795782049820)) (node (node (lf 8633859947400709554314) (lf 7969876236634862157862) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 9076798002144061472918) (lf 3187075) (lf 94564442964012)))) (node (node (node (node (lf 286739) (lf 1026915281094344748) (lf 286739) (lf 286739)) (node (lf 3288719399) (lf 882809992917844030) (lf 3288719399) (lf 3288719399)) (lf 14967005339) (lf 1105960)) (node (node (lf 10537246853) (lf 954873080219074632) (lf 10537246853) (lf 10537246853)) (lf 104466155454618) (lf 16577781959) (lf 10469310492)) (node (node (lf 10404098780955983101962) (lf 882780298319101960) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 127008023060679) (lf 210014640652382) (lf 117661971955796)) (node (node (lf 15235080355) (lf 891813892027105312) (lf 15235080355) (lf 15235080355)) (lf 1728595) (lf 3227975) (lf 1026906485001322524))) (node (node (node (lf 872488965) (lf 954863183003811894) (lf 872488965) (lf 872488965)) (node (lf 11215908654132681342992) (lf 8191327255104513048646) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14967038159) (lf 14362402902)) (node (node (lf 1695879) (lf 1035944470581657684) (lf 1695879) (lf 1695879)) (lf 4228341815) (lf 15772434602) (lf 524328)) (node (node (lf 10478164998020239958028) (lf 8191237149027105013768) (lf 10478164998020239958028) (lf 10478164998020239958028)) (lf 48933166948361) (lf 3195149) (lf 15704457322)) (node (node (lf 56628540153895) (lf 7969759141945038684196) (lf 56628540153895) (lf 56628540153895)) (lf 12544308436063486623812) (lf 3277151) (lf 8053588008))) (node (node (node (lf 1105927) (lf 900822188109135930) (lf 1105927) (lf 1105927)) (lf 1515699) (lf 7181475939) (lf 6442778635)) (node (node (lf 9731940489) (lf 675614716265152520) (lf 9731940489) (lf 9731940489)) (lf 5033746499) (lf 13651122103079349665842) (lf 128654404042796)) (node (node (lf 10805829787) (lf 972854491231944716) (lf 10805829787) (lf 10805829787)) (lf 15772278987) (lf 3277083) (lf 8486276978811053899804)) (node (node (lf 1333091880732491784) (lf 855785095410728998) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 135804250415303) (lf 3309935) (lf 837764092986343468))) (node (node (node (lf 109960827576454) (lf 1035944469373550656) (lf 109960827576454) (lf 109960827576454)) (lf 135802505322663) (lf 13134604253569890156580) (lf 954873081225707592)) (node (node (lf 14161240211) (lf 720650714552205320) (lf 14161240211) (lf 14161240211)) (lf 14295834821) (lf 974951) (lf 128655343566906)) (node (node (lf 10625756967207516225552) (lf 972859990266806294) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 6375989323) (lf 3178801) (lf 1026906483658850332)) (node (node (lf 1417261) (lf 8191327237512327004198) (lf 1417261) (lf 1417261)) (lf 48934106603593) (lf 3416479) (lf 94566053576748)))) (node (node (node (node (lf 1138821) (lf 7896044233139708969014) (lf 1138821) (lf 1138821)) (node (lf 4228243495) (lf 891820490707484740) (lf 4228243495) (lf 4228243495)) (lf 14899888282) (lf 12483354682)) (node (node (lf 647179) (lf 8634112164368642523208) (lf 647179) (lf 647179)) (lf 4094124077) (lf 1108012517094375590) (lf 10469507100)) (node (node (lf 10537361555) (lf 74774173057032) (lf 10537361555) (lf 10537361555)) (lf 8486430125394151096454) (lf 3195139) (lf 14228062292)) (node (node (lf 1351717) (lf 7969849211738563002400) (lf 1351717) (lf 1351717)) (lf 14295916739) (lf 3195211) (lf 954857684640038952))) (node (node (node (lf 4630618117) (lf 8634103147273783115830) (lf 4630618117) (lf 4630618117)) (node (lf 3691405331) (lf 999917870841004112) (lf 3691405331) (lf 3691405331)) (lf 53332690051105) (lf 15436144742)) (node (node (lf 7600842271574581133446) (lf 1026938370838528086) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 105015844192414) (lf 7315742821) (lf 15301640232)) (node (node (lf 87971467575436) (lf 8191246156226359771144) (lf 87971467575436) (lf 87971467575436)) (lf 110514274869385) (lf 3211535) (lf 85766202261532)) (node (node (lf 100617059360931) (lf 972878685588357156) (lf 100617059360931) (lf 100617059360931)) (lf 14295916741) (lf 3514795) (lf 116556286296104))) (node (node (node (lf 581639) (lf 8634031091878768312378) (lf 581639) (lf 581639)) (lf 1499191) (lf 15369789635) (lf 900814492534374444)) (node (node (lf 1204243) (lf 7305604282303086018568) (lf 1204243) (lf 1204243)) (lf 15235326147) (lf 1859795) (lf 116560447045686)) (node (node (lf 10671579287) (lf 828753600967917590) (lf 10671579287) (lf 10671579287)) (lf 15772278987) (lf 3211553) (lf 819740898383806492)) (node (node (lf 102816082665643) (lf 101166210482214) (lf 102816082665643) (lf 102816082665643)) (lf 118211661586583) (lf 3252619) (lf 837764095133827116))) (node (node (node (lf 614411) (lf 117655797940288) (lf 614411) (lf 614411)) (lf 9076626847213796245654) (lf 125909316706469) (lf 1053952273028038728)) (node (node (lf 1745053) (lf 7969732104954111623176) (lf 1745053) (lf 1745053)) (lf 15369674949) (lf 16577781943) (lf 14362001472)) (node (node (lf 88521290514576) (lf 6125057710773940551712) (lf 88521290514576) (lf 88521290514576)) (lf 7449862223) (lf 3522871) (lf 7822320292945868685340)) (node (node (lf 26941055082509) (lf 7969849217236121141290) (lf 26941055082509) (lf 26941055082509)) (lf 66526426882121) (lf 3539325) (lf 7896161321232462676012)))) (node (node (node (node (lf 1335431) (lf 8633913996089433210934) (lf 1335431) (lf 1335431)) (node (lf 12819226791) (lf 118759604551760) (lf 12819226791) (lf 12819226791)) (lf 6510321693) (lf 524299)) (node (node (lf 1302673) (lf 8412679184486756958292) (lf 1302673) (lf 1302673)) (lf 4094009373) (lf 1876169) (lf 10469769244)) (node (node (lf 12550627475) (lf 101164197216264) (lf 12550627475) (lf 12550627475)) (lf 44535120453701) (lf 3383707) (lf 14362280022)) (node (node (lf 15369281699) (lf 891800692518862880) (lf 15369281699) (lf 15369281699)) (lf 14430134419) (lf 3244369) (lf 102258876825640))) (node (node (node (lf 11074084997) (lf 963872580610555962) (lf 11074084997) (lf 11074084997)) (lf 1532083) (lf 53332555735073) (lf 983051)) (node (node (lf 3288473613) (lf 126451891093600) (lf 3288473613) (lf 3288473613)) (lf 35738356162593) (lf 7449960495) (lf 102266124582956)) (node (node (lf 4228128799) (lf 999873890375827464) (lf 4228128799) (lf 4228128799)) (lf 14564270277) (lf 3326223) (lf 85769960357916)) (node (node (lf 1035927981061849222) (lf 7969885242734605287460) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 52232775721031) (lf 3506533) (lf 8053850152))) (node (node (node (lf 1630343) (lf 1053944574500405306) (lf 1630343) (lf 1630343)) (lf 11437512784544503578646) (lf 15504007331) (lf 1035922481355735084)) (node (node (lf 3422773267) (lf 6125039683181291503624) (lf 3422773267) (lf 3422773267)) (lf 1613893) (lf 991349) (lf 128655075131446)) (node (node (lf 14966579351) (lf 999900282413105174) (lf 14966579351) (lf 14966579351)) (lf 1654924) (lf 3195173) (lf 837755296893321244)) (node (node (lf 129205167038635) (lf 855775194034716710) (lf 129205167038635) (lf 129205167038635)) (lf 9076798002144061571270) (lf 3449251) (lf 837764096744439852))) (node (node (node (lf 1663115) (lf 8053850176) (lf 1663115) (lf 1663115)) (lf 1531963) (lf 56631493189671) (lf 117656804655190)) (node (node (lf 10256632915856606773254) (lf 7231871349203642138632) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 8412670170696942895236) (lf 206716307161204) (lf 15704342592)) (node (node (lf 2617548835) (lf 828753601639006240) (lf 2617548835) (lf 2617548835)) (lf 122059683872966) (lf 3375425) (lf 8486457122796149047324)) (node (node (lf 90673421238059478307602444) (lf 972881979022753840) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 66526963769417) (lf 3441023) (lf 8634031084182186917932))))))
set_option maxRecDepth 524288 in
private def p17070 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xbc1968063159714c40414ac98662018c29585a307152b1e0af81088ad715ac2a780d9021d2b160218094958709141494abf81f6039412a4a9588020e4c28e4a8b88820e12532c2cb060d205e2f382fe8bf7115425945f786fa0c522fac44102d917ce19a83148bdf028404f82b88bdb08fc14945d3818a0cc42e945e98ae22afa285c50b0b0a0b0a2f3c2d705aa13720a3c1470ae1177e0308a95153d174e1b583868ba300f452a4279821613e4139427184e2135413c456f80aa15ba0dac0550369173e02f8a648303083c0c0451580ae14522e6c13d151508c6063823081ff0da407f4105842e04122ddc13d102d151e09e854680cb0144032406180a20182031c05100c511be270846e836301540d8408580e202120eac07503a9043e039810e822301cc088430980ae0c221a5c07706950c1e02b83068617015c18541b380aa06ca080c0530201040e0298102869301dc1a4408380e2020a1d7c4e3075d0ec627183b0875b138c1d644ff89be13fa281c4df0a050eae27183aa88e31384238446b89c211aa236c4e108d9019e02d80668b6f177c2dd45958bde17b22b6c5ef0ad915462f785508ae3179c2b845878bce16522c2c5870b0916d62db85b48b5316dc2d445538b6e154a2e5c5d30b95170e2e985c28b7b174c2de44cf8bf6133a2e2c5fb0b8915f62be85d08b4715f42d145b18b62173a2d7c5cd0b5d156e2e6855a802b17a400a45898bd216222afc5e90abd142e2fb850a8be317d428545ed8bda142a2f5c5eb0a1517562f9850a8a2f17c428544cf8baa133a00ac517002905ae061805102d52a7e06c8053153d29de03e8a76837701740dd41bf80ba06fa0dec05d0379070602e81c083db01f40f641e780fa079a0f4c07d03d107ae03e81ea862f017c18b410980b60422037c05900dd025603c80948217016c085406b80b201aa090c07b02410c6602f83188637017c18d431580be0c5252bc2d914ad05ae0b58060958311840164a9982a2016c54c4abf8b360e2255ec15502e52aee2198a978736106a2ccc57d0b31152e2f3854a8a770c3c1f240998a7602623aac75505521d7a2ebc58b0a4114d604c8a970a69060602881808b2f137c15b41b5836a02622c9c58d0b1f17a42cb45438132150c0804539813214d429c85e70bae14842c7806300120c1a118c32d070905be2c9816e820b05140398104801f0964007410581b209640824181838e08c40c04a978bce166c1c34a939526026229fc53f01312a3e1dc840a902f014408045718a6a02622b7ca8f036508c62b782308acf0aa440b45618a4a15c22a3c0c3038e083c00740ff887a0e2a007c05101fe16c42b381b1001e001c54b40ff80a214a42a380fe836b15840da4555813215540b74a9b802a026454d8516956f10f455b4ab98b360e2a296c52d013114de29b8098956f0da41f3c09907160f9c29a4ab595560b1a0b5c59302d514c6292853094db137c5364ab38536089c1634ab1852a2abe15282c08af717bc2bd4a4780b200f45234aad8b4615f42994aab8bba160a551c4ff1543142c2ed85ef0bd915a62e985688a37146c2d44a6d89ce13fa2eec5df0bb914f629e80988b4b17bc2d24a4d89e21094289428384660abc1414519819e14622fcc03f14d9164e2ac85258bae1492082c0530132150c082452f8bd214ba2b2c5130a1629342fc456195461592296c5350bce14b228cc0790076025228ac5610ace145428c85210b262a82554c53901312a865508064954f175c2c740ff80c2001407f4067807a019a552c0990a87150c551c5d70a7115ce28c85729543002418445418bce1502545c0530062030c0308099151614822a7c5cd0a9d2a7e0a180fe953b179c2b0454d8bd215322c5c5e70b152a6e2f4853695272a4c29e45559516155254cc0e102112a5e07f8061152b15042f38520951b01f45464a93836214642b34a918bfa171e2f785c6951f159c04c85190a792a3610e81e886830d040364181830206c2545c5e70a692a2604f80a105792a1e02e821f030606ea036c05900d929162738511148a13f2523c0d300cd0ade2738a46856b0adc05882b48aef02cc15c451d85de0eea0c7c51d0aed06360c6818f09b9146e28d85e28a3f176428f85f914f7139c289457994f615e253fc16114fe0ae2542ca5900592a0e0c28045034d2a0627985128aff0b0c12f857f0aeb17ec2ba4a7f816a10ca53ec3f3060a28c22d3c5df0b4d29ee2fd85d88b5717ec2d54a79851e0a4412581e694ef086c0f34a7586aa0d72539c4f305520972538c4e307de0e441d54187830e06141494a6f851e0a4c03e8185043a079a536c059068a01b22b7c5610bce15ba535c05f062e13d418a406980b2034c0344a69801200140008367064a0f0c183810114cf16442a2c5cd0a89299618b8a638916123c26e4a61847e095252fc0a9015e00b252ec4e108e2296e28585bb0bbe17c252cc1870312137252bc05f06f20c5252ac05900cd16b62f385ac94a7038407d417b813a02ac0bb417582f6027c0ba43e78bce166a1f0c3e709a60f82528c50b058217b42f78580949f06940cf802c949b17ec2f54a4b89be13fc2368a498bb616e62f785b8948f13fc2888a458bb2290e2fd85f89483137c1ff85028a03137c276850087330e5c1cc802c947f08cc1518a3d852a0a0227ec4df09f9) (q (ReplayFast.packedGroup 6 0x2414107805b119e013c04b830306da06cc49d8563002a036420888d8801f02bc18e805d001e2a3c0b5859906460e044f2459980be01741c089e882d70e0c057816b0646094c02f89bc82d7003c18e8a8f015e26ec1298382801f0e0c05785990652194428185e30bca16d42c284470886142420f825300ba181c061805d00b625b44f689c1027a00c40bf806102d6148454e867d0582085c007467d80ba27b41078b8d036519462cc8329070602bc02e82530ca2181e4e081c513d9166646480af00be28b221fc3ff07f20fcc340867d09ea2e221c1c0af070618f41ff8a1e870702bc18e83eb081618f428185e30b6a110c20f8606820b0c8c50c40af820a1664198831d015e02ac204843317210e060e2860e820b16641968331020a0e041c1863d0a06176c2ec85e30b4a290c2da843f088a107420f862b0c0f03dc306443f8c0a0ef402f805d00b6013c21f83b10c56181c1dc896313c629ec12c82171549181e1de805f00ba016c4b589eb1712139427c86070a2516662cc88c987fe18f22ccc059020a017c49a831d08120ef420583810706017c02c89350772016402f805b119a0174480893706ba24e42088219125e235a185c09306c504161938325063a02bc0558059020a10cc2048942820b0e0c1c08325064e041418580ab013a017402d8059009e2424464890b11f21044109890300ee0b3c1a485990a7e04f40bc88de86170e6c46584110615232e05680ab00be016c02c894707d2120427c84f50576234c331430b877a02ac04e805902f2232c47788e9059e0c2c2c983489197187431e81670a0618342ec81191486185c1d9c2a514f5041618e838307020c94193831f015e02ac02e805b00b20ecc21983bd020a2a3c47f88cb1262235410c892e820b02ac0578433077a02b402e805b00b22344483892711b613e408282bb124924be0398b408767250c497841716320ecc2014b5f859e0d225a0c1431681181e0278259042e181c5524b2b942e2472184cb2b00c5004e20e8444800f004c0038308953712ec5af42e185c22a6a50bc327065a285a5c9c5210b160c1a5c8c05f00b2250c1938a2e93970e441d549ab935607244e54b8f80be017402c8325066224022b0c1c3038a2452116c56104592e3602f8a2d090228e25c5c6311716188c5c483f90c55249e05780ab00be016c4938432971718c431183f30c5d2e2602f805b07260f925c3c6610d0a06bc3264b8580b6017c1f0862e924f0e6c1f248d380b601644698259124d2e0e1548a810582180e2c286029363071c0e289b0961f068c5878254922f245c24089108b23149c2c88327060e0024031456f841e15ba28ac515036515fe0a181450afd2e0626b84db03292dfe122828e80d70f44085403b807601aa1a0c041068114f6029814b0a792df60998b1696f70d34217406b819e01aa5bccaef0a052dde02e81bd004602da5bac5db0b7211aa5b9c39316e313e426e4b6f807a01b25b6c2e316d7113c23545a7883a169a5b4c35506c12d9e049820496cb12ec14d8199044e07fa5b1c2a916712d8625e8486894b271c4ea84a513b925764ae89c904b227e25afc19908e12cc6598844496bb176c27f4b5b80fe01f403d84b309ae106a5acc5a907552d265a484fc96af01fc03d8418969b01e403e8b4c8a7713d429d42b789be0abc15b4b558152029403f807b169610cc20c4b53889e11b2263c41d098d2d4628b8b4f8bba140a263c4df07f617c428b85a9098d175603f807b0ba9005e010801701f517561ca841a8b7b17542de846a969b068c1034af388a212e40e98af30951063e0c785e4969701fc03d8a969693146c1d64aa189be2a825a3c21b031606f25a2c37d0b9d2d0e25c84bd0b2a17f459e419389ba064c1494ad185a22b42185c371059e12041854b4181b2150a59fc1590512048259ec4ef0a212cee52484fe96730a6c16143d9873a0f6416e84dc84c3016c1304b3787362bda59ac04d102d2b7608c829289932b74183426180be0f8212dc25b09920982599c02f0105259e198832d12cd2cc62da85f0965f01f410e80b6965b0a1c15a4b2b802a148a2a1c0530a852ca6026802c964f1174592c4f709b92c8e1be831a96270de45894aa5827a2a940814b2189520a8458fc1d105192c76226846c96370e441f683ac8b4f0e442d346018b6a18022d3c3ed149a0eb42d385fe96330e6c20b4b1781c6048228ec3950a392c5610e82ba96170a545854b1385b20c5a588c39507752c3e26c847a961b176c5364b0b854a0a12584c455160f0d542564b0589f20fa2581c4f904e92c0621283f50889172e2ea85cb09552bfe17b847a95fb077c1494afb88aa12b257cc3550829154e2a985f095ef046420b4ae395c616ca263c5dd075a131c27e4af588b2115c0164af38b8a17aa578c39508292bbe55582c295db077c2574aa1954213f2575c1df05192ba611f828c95cf06140f34ae58bba1722096c29d02ce04b2571c5dd09f92b8622784aa8baf01e406880b686670b44199831486130c242eb806495bf116c2564add8bae018a217c42f0736105256dc15701d2048256cc157021117de16883db0bed03be09080ef08292a4e0398055042e05145494ad782c210ca560c4631581119623284dc95ab0b7416d84dc95a708f412a433b867601aa568c335062d2b3e1b48570959b) (ReplayFast.packedGroup 6 0x3d45c1841d09c628c407b847b05be0bc445a83b10b522e1446a85f1100b169c40245f1897217c25c2c2f10542046446a88778b4e21da5c1c119146208fc537890387f6107423d82df1206140a5accb5908f52dfe1508ae896eb0e745274b15873a1372114c293162a0a3a111c229044602625b6c22717052d6616f83ae964b114c59248db87f60ff4383443f811e236a1d7c43f075d28c626c845915c1249e2cb88a7097a22a2431c86310d5235659b839b169610c420588d509aa13e458a829291ab1374493824a917f089c160486387fe218a45ac7270e1a0fe438b4305912a230445a88bf060a12f451848af880622ac45788b09147029453c489d869a0d721bdc37b0865188e007862286ff02241ad837f016d222e44e88d51116228a5a0c24b0519227644e889191222d0244ec89d11560fdc446489187e20ff44484b5180f6008c5704b41912a0fbc45a48a391460fcc4474291851e0a4403e824a967b01ec03e82908e0b0fd41ff870496771c1c1fb87189643265c510843d1445092e125824d00592c7e0bc8136963b092c22c84dc9637114425e8b2116792c5e1228b1e94f302c40b08a788ac700b412585628257107c095478d8f1a12ec3a84ae585522932571c4f708be137256cc4d709a62b62570c293051e08740f34ad98372125a566c4d905192ad61dd82df14812a9652484fc8cbf197c2534a9d90fe107c3ba4a9189be2d4253ec4f509b929de25b84b90e99281625b8a0491a70914158828c8fef12f42538a9116791fc63fc87f10ffa234c3fb4a41896e2cec5b548cd897616522dfc2e3119a2d642df49038bb616944814a1f8376125a2c1c5b70b05287625e84ef0a1d28660cc8a4a8be30a6c2f84a0589721fa23adc41d0eb5247614784fd054224742ec4565884a15924f1c245137713dc13b46518ca224ba4d9c4e909fd22ce1f883fb1165129e22884bd094d142e0b3850a93570aa416149999492140a4b5c3a3023e105a4b4c24505660a324b2c44f096e258e52d846c928f059c390494187fe1c2249fc1670d4924ee57184448cf3003c33c4669801e19a233bc00f0ced24e60ac82b8926f0bc41854931956a13f2497c4b715c113ce27982a90a21197e273865f0b91222e1fa83ff111524861cf84dc923b290c52648af911e22bc46988a292171dd43b884bd14892426066853492070fec1d8451f8a3e13f247cc425088923be026836291d32bbc28048db85f60d8a46cc5951619235e2738a4a8cdf003c33745cb89c2172a095c167025523561fc83ed0e091c3e1fa870e82ef053c0bb48d3897a29f22e5c4b7089e172a304c0c70c1116460638590919f030c0b64181818a06021e3c4eb078d16ce1f58b8a806b00d42d948cd896e2db2465c0c1010523260aa8432918f0304566468d819603fa1a4c36506911a2e0a8810a8d030aa4540467d883a2c6a336c0e915b1199e08c841709b60a4a331c37d07960cca32fc5dd09fd14e60cc84bb1639003629c8003001a13220dfc183037d194657284fc8c93136c13b4515847e0a3a003c0070a290f1e1f88391078d18c627c84f7063118261988a8a8c0f06140d345cd872a105a2d6c15b162d158e26e85e70abf117c0164349859a0d222a1c18b14ed00564d581c7002906c623083530959066e0ef820282ff05fc0d8819b0abe158a1f4c04701290ed6274844d16ea13fa1c0c49905fd0c0e09e80c90a8503761528382802b07144d9400f86060374007805f00b20e042e680150b5a24ca00ac30301ba005418e800f0846017c02d840908160ed41f484f50702173402e80590c0e0c7c21e88ff12621204342460780ba01644828941090218da2e6c05f00b2166647288eb063e239a1c0c015015602740b9831d01ee102a06ec05f00ba166406e832d13d20374196859900be0e022d9c1f7010903762cc8303001e017c51380dd02d616b621e86308b33003c1818323064e16641e2814b06e6181402e804f13ca0184500459980b625922b7c38f09b914de2d6842c88ff197c33686670d16198c223c1d3147d10fe28d8502877f017c02d84d709a20fa2181c01507720c742058014815f13ac27e4015801e00540578303015602740bc843e860702bc21183bf170902be02f80590846098402d8935088e233200ac3030846098402f805b0a6e02bc00a833112d228141e0847e802b017c057805b145a281c4b58369038e083c129801501ba268421e860b0b9914de211826100ba016c194832713da25b4504848386e6013c0a583c50c12018606281c7041e15c42a18521000a018223fc1c70c91111e1e0862e8607017c181844706520c9c50f4447943a0cc450d443f8846098402d805911da24f4468843d078a19fa1c0ca1b04a60e044de43838a3e29b2181c05f00b224744908325123d06ce08c8b7e82d72664193899a81bb02ac04e8178815f017c02e89eb171e27a200ac9bf066226f2007c631001e02bc02f805912660e0c057800f002a016412988f481b7113c25b846c802b02bc00a88c9088e16cc2ee8a410c79025e26b84d107c9005600780af00ba01644828015127a0ffc21f868d0902250200ac059015e24fc18e83eb151e24ac16580390c0a244c02d8059119e04f402e890502fe231c0e180c9012e083c02785370ade0054241847f01b6037426785d909fa18f204bc05d00b2))) (q (q (ReplayFast.packedGroup 6 0x23640e808d00f2208422c883b81e2188c0164821800e2cda40ec00708ae2cda3eec9a7141a0afc2cb44fb856a06fc27d82210bf702dc2efc4310226105a003c35b000e024c57d801e800f1264003436f81e2293a16ac4f702fe1372135c8211039093e13582d50a06093a16ac26b0bb617942b6858503fe12e44338aaf109909ae14b829b1075093e44a889b111e21a444c884f083a138c2ef400781ee001c1ad88910bf61f74127887f10e6211c443888909c6107414b84bd15e5093e1fc835b08f211cc02382df00f2102c31180f102660dbc13e824f05aa00b40ca826b031a0e3c1d786f48fbb224400388f1116a001c44888f10cf211e4239804700f2102c078813306de09f4127890d005a065413187dd054a1bc2486c35b05a923c61ad88f1111604cc54b48f186b611e4239804705be01e4205862301e204cc1b7827d049e0b54016819504d6098c0c687dd071e0a941d786e485ab0b5420d489186b6001c0f7813315f607a405880b515761062424c90d11e226c44d447058e0a2cea0fdc22703f520b61ff88488fbb27fc4dc81f113ed1f6e13b80ed81da13722efc2a516850dbe4fd89b703e227d2105c4f9124105f6078802c800f0d6c0038afb08f211cc049804700f2195c07b82eb02fa13c40c8c241048600b20bec657008e00ec03c8257047a2b4c205892701e204cc016819504d2098c0be417f848e20b20bec20b02fa05fc15289b9144224944ff897312c20334018819084172714506894512ea25bc01880c5032307242ef417f8fb612f43ee417d91221fb2003cafb08f211cc0498aff03d2087405a8ad1041602c40f5819102fa150c23c803b08ce09540998a8f157609f412b8927000e0dbc28689b913c224944ff81c3006205fa1b7c9c5141a25145128a3513e228e44ba80cd03920dbc5494927924e22d2486cb85121920b6124802c8c8f003c32347038e060fec383406180aa018240fc9db124627f44af85471329207642382af1059120608b841a86e329b41c185d9054a0aa4521881f143a2072003ca3b1386282c5198a2f13de250c51b83710902070c0628006970b07240e188fa97070a8c14a88e896db13e41cf824909b92d66049835e90cb136c1394567854a159a1fcc86310d221cc1fc887e90c7218c1fe83fb10c928f61528a3c921b27244d8890c801b015c0064823907a0abc411482185520a9441040e581ca039c26e4b5381d60f925a8c3a3082d2d3e1528596967311545764b37834611ea53cc4e714810ea627384e114820ea446c49538e2a0fc438e49278d8a0ff4361491d8e2a0ff438548b387ca2b1c1ef4657801e195a401c1d11005227e08c841a800f0c9c0034803868e12aa2e5c0a1013e0aea2e2c2d10631169e273892687132ab41c44565941a254c0fb89c489e309f412a437f8c061442171c2e31535007e2d3801f0e42169c00f837f0e51131e1fa871a86ff08fc1bf81190736172a1bfc37f098e159420e85a7003e171444f811909ce2472263c565003e169c1bf85c5098e12e427845c591660fd444f44c786fe169c00f8119051e0a84263880314f20fd4278c5c50ff5131e26f84c709e129e62d3801f10060a6c1fa85c510d9200e43a829b1005169e11f85a694b713d426e855f88ba157a524c2ef06b928c6571802c8acb0e5408c85cb0ac9169e2d3872506fe139c2d386c911861ad24ccc4ed1185172e537828f0326172c133825492cb00ac0d3437f81ee0dfa493c4b70332249a461c44f096e286228fc4e70a3d21de4cc846c8bff29345a785fe8b97046459b8431045115961ca85648b4f03dc1bf85cb0b4d194614d8b6c8bd712dc49345cb883a0fec2e2c4e702320a3c15084fd0bb617642d28a43075a28c453d45a786fe1c5408c829303a20a3c15084e70b52046459b84190e1e0d1c328437f847e0dfc00f88bd110a22b427188c5101e12e420e829b0b2a17ac2fe85c51636230c08c828f0542293445b839b09ea064a1bfc5a7101a21fc14d823f100a046428a8293054207443df8199044e0dfc16045818ada16022d3c717100a172c11f81190a2a29bc1508a6104ce064c2d3839b0e3d201625d84b71025172e38b841d047e2d4408c8515052608a415081d114f22cdc20c834710ee201427089650536172a518c423071e2bda4b2c8890536294411387c2924f13f45248b5292070fc438c48d584fa2982457c2a90581026604c85af085922860cc88a09147093457048a1844e07f2448c4bd0fd51fc622784a88327064c570456582322bdc20d88a306f513c644f84f10ac915be52d8b6a86ff16042b681fc85e313844b2401f81ee04642b7801f0a2a0a844558499124d007e08c8a3101ee08fc28a80f514de2b84015801f08f60bc446a888a803f08fc08c8a6f14c21454149821d03a22b84015801f054203d45a8856f146203dc23d82f1151e235424c831904fa22bc15985030bb2290c1bf8a4d11410dfe28185e50b0a176c2e387f106fe16a6211838286ff12e420c837f068e04dc255816308a22ce4437456f8b52046451880f7047e145407a8a6f15c200ac23d82f10ade2354448456f823208fc5378a6115c228c423d82f1151e145401580f50b5203dc46a8499063209f418282670ade2d622d4c5a9023228c411f8a6f12061cba2f8c0a3086516a608c8515047e29bc570802b0542) (ReplayFast.packedGroup 6 0x13dc13d4811947e1fc60e88202810f021c10447e596a622ca3efc19901b51b161e58a568d17106c2d684148d13076c149468791ea0ca44de4685865a280a105c2f707750736105802c831f0abc27681cd031e29b20b0c15b02c107360d781cc818b031406480cd11d51a0e22d84ae8cff038c5a8467989a6219233bc4e308421652339c03100c519ae06c8100845f04fc28f420d841a08ba332c48d09b917d6017806284370d1c20a412182b604820ddc0cb0be9062e0c5821b037519860508a5482af03a40ab465b884a1bdc0b3869c8caf0c94545464d86aa106a116c0c5045a019228dc51b015d182e1b283868bff107c59845ef87ea17fa287ca4315c913a627484bd0a1d130614e89aa89131b241fd86c4890f0d6420a444d873e0f9221dc2990b2910ae026836e86eb03341c342cf86da0b3c183430988760504467423788b62bb211ac603110d0736119825c839710741fd893a8337017402d84d909a209da007c64d001e1a22027c3911691003e0078673093e1a0c2f7868509d213fc2ed85b9089a013c0cd80db08de1a1c16f8a748337017c02c81c3038a245a027c1cd001e19cc24f86830cb617bc34284e909fe176452185e10b8615a4335844d0c16017402d804f090e12241ba8235046e130425e85130d0e108c0cd8657032e19fc0e5842b078a08ac2f4895a846f17bc342865b0cd6003c339849f0d0613a427f81cd0bc2170c2268487046a12241ba85e50b0a176452180ad0156017402d80590cca0a5416082c304560ae428988fd12b2277c1e284c8846b0a8411a82a50cc908d6122828d097a077c34341cd8cd6198415485ef0d0a13a433584ff0bb215d43308b870bc2170c0078673093e1a0c22684890bb615a42dc860b00ba0164027825d046e08d40e6819704fa21220e6c46f039a072c165803304560c22337c2330546097232fc24515d5196e2f78685001e19cc24f8683089a13a432d84bb1431195e02d805f07362c122fec5db0b4a272a2f7c00f093a19ca095c29d025516461b3859086c3024c1b045bb896e1fc205fc4b716d500d605f80348aff03843454565827615fa288c32d0066018a264c591064e15142dd8011000a1322286c4e1119910fe270859488272bbc27f43f982ce107c22241b780f601e40db43b180f201fc1b04305820e0f9444783e2841705fc105421d84ce1372044c08906bd044e20a841b085e056c05b40078226001c0d1820883f713e458a41f5847a2c9a089c0f7022622d4089800707f229b42ed85e50af616140fa81fb14da17942c285db0af611541b182eb060a08744438163026e12bc086883a860b08fc078843f082507ee337800f07f619ca0fac01f03ea058c443821c83eb007c09b810d124e236c48e81fb03d3074c585411381ee126400383631612044c33c82df07620bec175801f000e11e4239835f00fe2c4c0c8834d081609540fa8565151a07a413e80a1016216cc0bc83050866143459043b1803e1f7c400880d0fde204c40882a5083a13bc25e85110bfa16941d8447f82a617bc0bc443f80f601f4149441381ea115401683af83ca12ba089c113000e0d7a0dbc09b014a2c7a089c007022611e41b14113868e140c2ed85c70af61264584801f022613641208243047a11ec21f836f0cee195c448847e822701fc24c8b09000e03d4205825501e22dbc311827d06c60b7c23982d306de0d343ee8113082221a2089c01f0c460d1c28185e50b0a176c2d2811302c604c420b838f075e06dc443885710aa197c3e941b78fca21c443784bd0ac9044e12b807f026e03542098113016e137408581b704ce208440e87e50aca1436286882c86df01fc1b7416182c20a3a0fac84b13e6253c0fa89b490d30d8c21f847302fe16cc46481369097212c0f881f71299212e4a481f3135d20ee0e88b0a905b270c4a881f714151f1615482a50f891f963f187e10fca19d453847dd82fe16ca33ac7e3083a1f9a334c41d0891191e08b8b508b670e6c5b844fb808201b20abc157021511d6133828e86f700dc46541fb83f621421b7c2d3005908760fd884b07fa21420fdc3fb105907b637483fb0dc9023610e81ec800f03dc00380f500f20dbc04681a308f6134422b845901e216cc016408d86de22d4003808d003e115423d8a6d0bb615b40fd437187be213a0fdc19f032e007c22a80f500f2020425781d103f60dc21b7c08d01ea001c24c807906de2ce40d1847b08ae11640788135005a102c33b800f0cf219a433a84bd0fb90dbe046811906dd07ee32b86470cd20a6c0fd436f800e023400f845508f60dbc33c837a87bf082c5ba436f800e023400f845508f6145415085030bca16141b7837b833e03d403c8371836205f21b7c6570c8e19a4127c29b117d08861bd841a811b21a4046800700f22c2412783eb11160fe441d819f03d60e6c003849908ea213c15a81bf044201e4044835d16f62c4c1b7842308620dc433c80b686df0e6c1ef826109f5093e5848869011a001c24c8079107601e4040819706de093c33448918972129a447c37d062d093e32b800f0c8e089c127483b88f6116407a883a910f0a5415282c2903b095c2058821103a14343ee4869800e211a141c2950505213e11e8b70908f0d441ae482193c227fc49289970a8e258213cc27904e1197e25c865e903b269451182bf1415)) (q (ReplayFast.packedGroup 6 0xb1656f84a084e3024c103426189da27ca0d6c2f9035909763268355051212c20efc1df159a22aa12cc00d02322bdc07a89fa843300343308487005906b6006864d023e0eba0cdc17b09b905f60b3870682f70034560416981ea00343338af703b619820b2c00d01ea05f2056c0e1021502ae47e810a813b0b2c172409791c6248c21e891e80c308cc0d682ad04b9017e191899e801f1614127400d801a18f413e823d14da1764521805f14f6108c007862f077e16ca02fc00d0c7a017c31a860f14da176452185db0b8e16e413e823d0c3a0a8415289fd0c2e18dc57485390c26077c31c84b71635003e31e85ef001d017e24f862280bb0b7c588405b8126082202cc3f10a3610844ff400d801a18ac311861d00be016c007805908020e4c1308097109e03dc21186150c06183202cc00d0c5603dc31e800f0c5e02bc2f185b507ea13ac30e860d02ce01641fc400d8c7a003c006805b00ba09c4150819b09a6213c2f7862e80b3017c0bd898f00b625541e2861d00be017402d805902f6190c4aa898f12fe238c14e848312610036006804f07f61874055809d00be017402d80590c0a05e430a8955131e25fc47184ed0a0209640e585e506e6052c2c280610589003602783fb0c3a05a40b286150a02176c2ec85a5148615d430a841d0c460c7430e80ad0156017c02c83ad099a0aec34084f3084e0aa45398919043200345084a03960e135c57c49ff87e2272a4fec05d00b609f411e88128393072448349fb89b619840f282928307107c550403f8e1e060c24e803e83f70d941c28aad010907360fd81cc93ef1374330c3a3074200b201fc03f0cc127d61b5838a8cc319840de41dd88c6077425749f389be2a8a0a3c073028d27c61e0864892130dac48449ef856a092c114421d82fe08724f0c2e7108d277e53386488b271c14386455386da164c167412b8256107c2a943e986be0fa41ae4805900a203c25c88c4938b082c26b8afe850b0744142456f89c215ba4e1c2a5137b0b0c4dccaab14d926de0ec84b08eab1d5415282af0ead26c62458ad08a17107c28549af883e10ea443c167110d269e42582a50ec117fe0b385fe9097212c210841d0ed924fe39084b70e4924d60b3837e8c03269c28142178c021a0210ac217042a271a499c93f0e4919ae09d866a8bf713bc2fd492b827a040a32bc0cb0cad04861a8812086eb0dac1ba412d883e04b21b6c36d16bd245e1b389169253080454145f5817617d21efc23d07bd0ea625b83a88fb709243ed48cd848e2b8a428c049150919ae05e88508c93050c33544d389a61922190c929119a0ca41928321125524a649a8929065e0cac4994929944e0cc44944935926a28a210fcb2b1435070610f81c0927f24fc37f46018c020fe2027c4eb07f61074027460382ce180a4d5c1b90329236626f88d8934f2aac44346038d02180c2604935926a28b2084c2790211269625b84bb0fd917ee2288b60845f0504117411382260d5c2fd4997893e001a4cac3550d160e8c07d804b00862da23b1c04b0ec525f62298a7c92f30f9407088b292ef09d413b821f03190dc611e83708e93107c3a4497587362be24b9c367070d21a61528a910a06147c2f2843710d102be1fa80ae89930a94526418586ce132204ac39506aa1a2a022c45503ce24b45b48185008a080404a475f8ebe1d1414a87428ebf0a6c14b875e92df2b5418a49618036009c07d495f8096205a4adc06506ce2e4a481c23d03ea28c2470caf5166d20962b38824836300ac0d881ea91bf0fec55048dd91ba237c47081c512f9237e0e481c311bd23764bc88dd038e25da0d3c0270032069a387c03f00d90fb638787270e2e0fb438f470f8e1e240c388470f87f61c3a49ac8cd065a24d24a4c05d129125661c9820a8503074c11982af052e0a024a8c2a9049d253e24d80069157077c25943af805a118c1d741e786aa12ca04ac095014229d40f347838f06108420f88aa84e71364268827292770da40a685708677032449d403d807a0cea4a6c0cb159d0d3e1a78ade8be70b442f94949830623c24a1c2d1062901961938064831b06340de493b84262aa2496c45508f5249e0a08ab6924b091c56c8ae29243030c031491d870a16742c783488d1b168c3464917863e2992486c493037923f607580ec91eb04fc108857091e3179c59448db82be042a032c0c700c92336466892d064e28aa466c31f064624f245ac8b50e071c0c46d83ff0e21232e34d869f07f61a9a40dc81b10520abc421481b85520a9440d4841879e0f2426e47c58f8a1f1c15787ce904f209c1578840917f1224368465786ce195a44dc0c71591056614981590519206615282a910311ce620e841f0e71226635a86af02ce1a3a44acb55016d22460de827a8cf7049c5b24645872629f22bcc5010af228fa320c6410842107c33d46418c821074322486f85ee0ec2435c07900fa081a434c585110d215605380a510a9219603e807b158521562f682b890a304940b6476387720bfa2f6c07d00f617b23b0c8510ec610743b04851883e1084428412180520e8420d81210829212e435841f0ed11e2e55280be8f071e0c20e878a8efb107c20e877c907720b40ed8b40905b00b408f829086ff0a941bf888690430a7c20f8594903b108c57c4511818e14422b7c4b70add104e27684129027) (ReplayFast.packedGroup 6 0x194c3e5844f10ee02fc0cb82df12a906fe1168992830724dc00340978306090413e81bf0486094427684fd0bb605d4165809708160b244c9409789da13f414e81750bca16142f185b504fa0d1445786c90d86059c1fc841f114a0bdc21184490e1e26341968096868b13b427e85e50b0a226426042cb8486060c13e81bf04a213b427e85e50b0a0b2c4a88690859713b427e85e50b0a22645b18730830709f40df824304a213b40c186968593059c3648711097218d20c1c8330d8212e40c14251969a068c587825505da0942121c1bf000e090624f81bf848206fc121874d09da13f42f285850bb6137c43682c905962e0c16387d9044e1e92165c76f0f1a21e44d78842859321b43a6827d14c21bec02488e90c0e2dfa128c677157d090e12081bf0df613b427e85e50b0a09f40ba886d132608b43b2881b058508b60f78a610bf2238c0c5897f045a101420583bd067e0ce44c6898f132200cc16588a9038e261a116c3b9131a26440198987065a071c116418b950e062c57441bf8482090c0df84ed09fa176c2bd801f128d06fe12084ed09fa090c07b85010bb615ec3c585011022094407883bd0342067413e81b711b60ad440d816508160b241ce833f06720d140df8a0f1422246450989cf006622a40e389f8902309f420288da8f172044375450191aa03d40ce80f107630c2c1b78b5884871bec120c4ed04fa12dc1d88241048617ac0cb8a610cc209843c585010ec11e2e1d8827d09da17ac0cb8a6116aa048447884f08a0314042f285850bb215d427682a3170619bc16081c31131090e12083b1096e13b413e84fd0bb616e406d819714c219843c587e504851e2e3a281990e6d090e3f381990f5109061d884ed04fa13f42ed85b901b6065c12a8a610482090c10480790086048401643b189da17ac0cb878b04fa0b7c1d88955908e1f324a6c923017d1f9620f8a908307060c37c430d89aa1f941868190928f1b2c22386ea9247065c16f836092130a7414d8740920712e441048a595fe21bc1cc412f914a04ba301c0f301f2180a08dc021023504562f6811484b32d5c12c416996ae05a247ec0cd13e90616061818491eb138428b48df883a237a470c21312110f7e26b83de82270e6c08948a9864e256a453c0c911e9200e0a0894c89a72cf42694603969a180a279cb3d09e50d86138880306c1229649984b710db1a844a386fa908b012c55f483d85360a5435f47e3908a1f8c14b883c908b0a6c14a87d285330a6414e82950d2920de3f688338d2e0a7c36047578eae0a7c3e342998d2e0a6437047d593961f523f6c29b053a1a423a8c7510fda0a7c3b9475185360a743a847c58f8a211414c87728f8b0a7414a8766899f0fdc38e431189ea13641888190892f206c25d87c4874f137c2278a41074e133a188c311092d175e5a5839b0bad20c6454841f0f011fee418841d10651e1e403841d0ff50c3e18784f5106d1d963c38765053a210a3c3c29505321dba3bfc1d11701131e263872089071c8420f86a0872f03cc1cb83ac85770aec20e84210f0d0aee453841f0efd0a4636e82a90df508b6107822c82b32ba40ac82ba823b0474148841909b60582148c11d0835046e014801909060a440eb811b016d1fa60b082288f2b21e420e886c8e9b1d343f4876e8ee31e5439b829b0e611d3e3f5874f05361dc23f5c29d053e1faa451c11f1145220e014801d01f520de1c9897885030a04369482f852e1b023f2c4db0fc91f3612a80f503211d6e027883e8eb31d6c417841f0eb11dae027876a85031bfc36082810dc11ece3d987cb096e1f323d9c4b9097620da3c6c9a5140a220a3beca770f1918de3be863711491ce647087390f650bb617688f18482190a3f4c29f0fd122be11388ae91c3108420e873a8f2b0a7c14e87948eb710843ad48db856a206c50a489787fa1c4a44ac0e111b522365a3820281cb039407d4851873e0c1217ec2ed05f9116630784148437129c211821a8733115c22c42fd88a60bf41cc47f5912e12e43fa483b968e12ba182c4f9060920b635181670e45116622c86428fbb2274219474d85360a743a6475f8e420fec38946618ebe198414c829f0f9d177e1cd85de8be3027c2f84785872a13721ccc39905a91de60d0867780860822158c2b10ced1dde122811d05660a3a33bc2b3016d190e07c86428ccf10cc0ad841a8cc30a743af45ff853a17fa321c0f3005918f61138ab08c73183c2b146378efa10843c24635853a19da1cec39d0bad188e07180fa86e70d4c1ae43238646188c3bb4115847e03d457e811506e518be1aa8b588c57068401646238646107c446461d853e143209bc093026d185e56a85ce8c2b107c4f946138726175a0b8c0a3016605c2055c0ab04f5003600689f68c1f003433041cd801a0732306c00d10a10876006821c8c0b00344f74113801a044a301c00d11c1157e006855e8baf003452d4563801a240a28dc00d11e110ae006842a89e7003441d42d5801a0b52269c00d105913360068af4890f003444a4483801a2d021b7c00d06dd0f7e00683de87e300343ee4371801a0dc20c8c00d032105fe006817e849700341254291801a0a421e2c00d0ac50efe0068b2e875f00342eb43ad801a293a05bc00d016d00b6006802c873300341cc437382f62bb2191c421083a1de2077c0ef0831)))) (q (q (q (ReplayFast.packedGroup 6 0x1fd405884b9097a1f443f08747126a1fca058c84d0ef6219c443889280db01b42c0823d08e901b603688a505f6258431180fb03d6039c20b82210be202c40de81f080db22942c0823d08aa01b42d9888a80db13ec03688a50b02115407284f91076101c0e3406d893e1604452823d00da24b423d84d709a20fdc0c985998c46164e021836287ef229438188a500da24b433083f70e722a421fbc6a909721ae2036c8a500da0fdc4b082ca87ef22942c0806d0e061ce433084e71542140c2ed85a505be08f41fb847588e616ca1fbc5050d5212e43da89cb0f7101b62c088a5047a1154256806d14c207e602580e50c4611d2036c2df05f6160433084e708aa2294036870303f21ce455041f98a0a140c2ed85a503f2213c1c783ab0d6507e620386b10d520e5c0fc83f68b032c2402e45798f3210743cb456b8bce11920f8c4050ba20fb40ba81c711321aa44bd898503e226222b3c0151202070c488450b853a142a0fec29b03fa1604127446594b211921fac3f50dd10a0e13e82828aab09540ce864287eb0fd437341c9834e072228ac791083e2302032c753083e2032018c03100c906c60bd81b10059130626284c0899f107442e43738bda0dcc32143d98d92107c34841139032209a044c3550112044a095c8890f22159c09588c082d7133c0b587ee855f2c4c578888f07b22c8a0b5c4cf0aa9017e2cc816b065a017a135c6a7083e1c9a12cc4231405046608c87e904b101663aa8515055e016413544ad962612b22b3c889053a1e42263c4c70d4d15964ce89a3065a23b22b0c701052a1bc21acc11907420d6420d44af88c206c60d884ae855f20941578567107d155614e87528a2b208c15282a91029133e14f829b0ee9131e39381670e0105f60be86f2896b08fc0c881b109691306270896286e70ba41b944b589b212bc0c844b39182109445c44b186f212d2257c35309650886110841686af0d5c217449b8f9a06740b243a988f21282186c3a906190c3e187849b065e0cc4500449b92260cac487430f861e245222dc48b1081111e22d8644882700a417f43ff8d760ffc35a43fd92da259c46843f7922a28241938a0687e70fac588439d873a23ea164c5930e0a0b221d4c3a9120a0cbc4f243a986620cac47f40e588aa039449641c98c0e07221cec9d3064e275a0e4c4af096201fc0bd41c78392158447b81c7136907264e681c91359039602580e4872f23dc4e08327137d0d86025888305fd0d1602582fe861f1a14504430d920e279c19689ec85ab11e416a40bd817a155217ac2f5120a0c9448042f586520cc44f442eb920e27ac19389ec85ab259417f42cb847e2b8402586228547123c4b7421f95aa297c4b74105843e0a8c082891e85931c9c1f9871e8547285c18f891a85072c3c0d1884485030fdc38d4121848a04840bf4261964e157c16a425f92121d5a128c831083a10843c4424389fe177447a4241889e290449180da83db0434114408790d6021c05b41d5818e018a01dc03b0411018642383ac80bb017436f805d00c2075438a83fb0e49075602e80f70dfe1a9427684ff0bca161449984c0837f254c267851d0e15062e14e81be80bb01840c5805d03da1b7436b83fd03a907b60c5806100ba1b5c36981ed0d260a741d441ed8316018402e86d70da6139c22784b7148213fc1d48a4b05be176c14d81970b8e0d8435e405d80c20fac02e895900ba062c03086d907ee075624f86d480bb062c03083eb0dba139c02e418b80c2137c276818b03aa07b412087ed09fe176c24484b913e6090c21088ca848712e434d88210e2107b60ea818b00c2090427684ff0bb615ec45f801f088e07b2120c1d500c2218c0c586c1097229b42ed85d90af6171c5218281047e2c6c37e86af0936266437d41d580c207541f5886f138a0e5c10541d589da01841f584ff0bb616e40ea8393152a0eec16f80bf12821c820eac06109da09020c5c18b03aa09f412841d583aa062c03088cb0ebe12dc119829d04c2107c210871084671bd41fd86f883ab07540c584ed00c20fac119824107262a54121829d04be098425b8941127d097e55a848284871a7c1ff869884830fac263805d80ba2902119c3eb0d2e1be437d83ff07ea107c37986f7096e13b427f89f30bb6176414c85c714860c3c11f8b1b0df907560d18b4d0c060bb427841bf8552104a0d5c2f50c05062e27684ff0bb6171c03083eb01ee1c0c1f681ab03161d7a0d5cb4d034613c407a830c831712dc2278a411246292a04bc19706c1018604b86df012e09f427684fd0bca161437f86b900c21b3c113824f05420a8c3778a6103161454336895c80c3025c37f86b904fa01840d586ef12662e0a0d5c27d012e1bfc35c81bf00c307bc27684fd0bb215d42ed857b02460904377829504660a8c141866f0af2018412f8565035615ac0ea42418c7629840ce816502320e841a8841a837f09f44998175037d08b61758846812f025c36986ab0a06176c2f2856d0b0a090435e829b0972089c55985a715221b7411686930eb2049c0ff8197114908b604b86ab0da6090413e822c8483025c369827d04821a4c14e824304a21b72121c693096e1f9436d4241812e09044cb86dc8483140c2ed85c70b7212dc227894d10ed08b611689970f6508b64cb80f7045a0a6c2d387fb152108b628185db0b72) (ReplayFast.packedGroup 6 0x86c1098053027a14b2111c31d13ae0e744e9831f09f6274210dc0350bf226a2102c125082225c2056c0ad12ad0216042808303e6048c59f89c683d310444ea416987aa146a06fc59b0c1100e60b48500801b00344cb803903de07b406f822303d200e412883b5040a29b420e85e5043621c2111c00d132e2d541aa811715be12840ab817b160d081601c8251076a121c43e41e9807207a410284e714da230c2f287950476086e2c2863c840b081415282ca83d300e410d820503a607a210dc03909ce29b446185e5001e1e520f4c0390a0a0b2c10d819903f9037e006803903de07b40918509072209641a982a514da270c1c185970bb61794211843706ee05042bd85850c9e192c5018ab10f7a088c0e981e90a9e28f406f810e84e3160c29c42598f4610743d04251801a00e40f7801f10ae107442f409381262da408b8b0703ba1364268851b041108ee267885282d306cc1508383084605a201cc00d007203d4078823b033a016a11dc00d076200e211cc0f101ea0ec40ce837f04e104de53689c3054a176c0b1857b026e04341428b66843722b420e88bc840b216420e88608353183c240802c8073094400681ed035219d428482a509ce0964211859706ee29b44de8a030bb617642f28437028208142dc85850af2197432c87f9097e12f4160821b0456253c3c383a71482036c11d823900720b8212cc251001a07b40d480dd0ce90946400841d1019045e08b83a30c9907b60f6801e8437202420e87fc840b202c20e87fe83531f4c20e87d6801b00340d4863700b21e0a0d4c00d0b021e0a006c78314da139c2ec8a430352108c28989a70f06139c53685d9148606a421185130542176c2b6800d040a14142848245051a074410d86370e722284425421b835209143c184e714da176452184230a260a84147840f16122c941288a1d057506a63c184e71406094410d84bd0576003410287830e72230c0d4421b94061e0c2cb89a70f06165c150825114da176452185db0b8e1414122828d1636074415d85bb0353126431b400d8f0629b400685d903be290c3b0884b016309641d9400d891a18dc128844f0f06141446b8197016219dc00640b1891a18dc3c184e714820b7c53685d9148617842e185db0b8e113c28280b1057617ec25e821b03521dfc25440b18162123e0e8892f068e0d72006c6410f0629b42ec8a430bb6171c273860f04360aec006845d0abe19fc21185130542134c4d3421b8a0a086c274400d8c82048427b800c891b2c24128848d09320aea246c78314da176c2e3850508a212f42cb84a905422c5c4d34487937218f21bfc1db03ca007a194c2a503f90c9e378837f0e01056611f815885eb0bd419388eb064a23b2193c3270652268a17ac99f11ce0cc44d042eb85ea0baa11ac235099111d60d1806c872f0e5c3438331064a23ca03ec86500f90f4e18b848f0b9e0f4c4b743dd8d660fec35a43d587aa0f7452c4459863e25ca061c03300c61444061898083fb089c0fe44138032104a22bc3251225112600c8249102d057e024819f02be0dc2221c1670cd110860ed80b082bf135c22b84f902fe057c01643ef87de108417887c288431ebc14e873e87df1efc20f873e876b22c420e88c087231efc20e87b686a71e9c20e87a8840b08143fc84210e950886224865b0885055e179808f16d102360ab808d04410b2e439841d10fd0b161c883ef0b7d08861ca8220840b10743a4407d848a098203cc07d00f20812139c855091a09ca12fc4db0399072602c81c900ba2d641a9807f0595072602c805d08ce06dc12f82c503910b2e13e849a858b023c477425f89e203d425a425d89ae05ec08b864c84870d4c01641ed83da135c58341f98c8e07e20f6c355113d03be12c851e80b301741aa8b5b15be0b141768a7505be03bc0ef836f00b20fda077c05d13c229d4179819106aa0d7c04082df05da139c27f85d914860fa404f81ed06460174176884b01de0ed43a7824281df01741aa846701de0b2c58341ed89ce13fc2ed85510b7201741aa846704be11643ac825d04861d043e480ef03da04b2162c05d06aa119c162425d89ce13fc2f285850bb616e425d825d0a722acc3ae8167106909763ce825d0e65116641587c70a721e6a1fbcb070706135c40e436f86aa0e6c5bd8a9715f2056c1af808b136e121a191c2590d0106b60d68a7481df125c2d480ee860b0d5456f42fb821a193212ec41f11b1077e1aa88ab03be135c12e42ed86aa0e5454a82ef15e219340ad87dc8597135c230846314ea097417984d285071004588424389be090c26285bc848f00a442840b188be02c210cc29510d107ee065892683f32d5c10c41f1898227ca0f5c36f08b1057e0838976818303040fd40e5816a15da00ac0150ace23ca058c247135502360af85cc80db265c046823d00da2d3426c847b05da0a0a046c08d114a03941508383084619fc05880fa81cb0a3c31180b185f6164a046c06d01621de4452805d01f603844b0820909322234072847b09a209ec046820281cb039c1ad868a816322944ca406d932e1264452858100da08f4058892d12c2166457040b194c2258411e81f9059501b624f88a50e0601b423d845709ae22942c080b108160c142c980fa8163140c2f2858500da24b423d8457114a101c18c8b6f0642139c330832311b2)) (q (ReplayFast.packedGroup 6 0x5e2038c03713b2275c192870700d300dc28e403d912a255a01bc9d7074a00041dc89d1007a00dc020c5d111f500de01b80330a22148c2c4809d0672274a01ec9d70772274401b83a500021c1c03788fb0066144429085230a82162404e82e513a6004416689d514ae1b141de83d113b610a40808956806f000418f832d13a600f447d403580021742018c00100dd000e03d8b7d16f60ac2000c003000100be2d785a10715002e346855c800717c44eb83bd0006274400588fb0a2214842c585410b0e245c4e983db12ae19244b8841106922752005c06913ae033c069800b1392252c4bf89d300e20f6c4ab8053027a23844ee400b80062744067894b006e275c1de89170b1a163c29780308007275c01a83bd0016275c001802f13b20f2c1e689d312ae0d0447d80850b2225fc2a2864912e20a1c23f402f800600bc1f5800b09aa136c04d804101060f94168824b02fe2a22041c00b09aa136c13680eb07b622ca017c003001623ec017895704da172a017c9d7005e25fc04180ad0a91020e017897f077a002c495864904ae2cb44b8402f877a002c03480a3013e02841d7894b0bea14842a0802f12ae19244b88287127100be005826d01d62b1a001c3bd00d2273c001894b005e25fc06988fb139208440418145029225c44ab83db13a617d4290858b059e07a2041c8fb00a201c403480b90ae214842fa402f939e00bc47d808306822762041c9c9057e084409f80031296275c22080710c3602f2017c13f0006252c03883bd001601a44eb80b900a200bc04289d90882020c49085210a4e15042b8855b042a0a9c33588cf020625c4091895705162b6a001c06913ae02e406780d111f627244bf82bf027e02144ec80830006030a042c3cb010a274a041c44102de2482005c9d7001600d61b589dc8017020c4a5800b13b200d447d80d112fe275c220889b13ba0014004800301320ef400589d90106252c068897f13ae11044e4800100d2084c47e83030b3e255c55383db060e274a04cc9d70132274c1b380831296002c4ec803511f603444bf89c9000201a405180c11242000c0618ad7139d030e02888a701bd03064eb809913a60d9c041894b0016276401a88fb01a225fc29580ad8b46182204cc09913a2028c2f940998016276401a88fb0106252c068897f13ae11044e48069018614ac2d188fd13b9020e4e4803511f6002c4ec806913ae17d429585a30ba6277201ac00b13b2000403489d70172033c069894b12fe110401a89d1010608144ea83651239020e067894b13ae00d44e8800b13b2034c4bf844100d202e41bd853300c7168c1c64035806a274c00080a305a20cdc1e9403593ae0d9c069897f001627640008069013e195c2cf859d154e163c297803100120c1c1de83c3015900c6067894b01a6018c4bf400b808e252c00589d7139201a44ee83750b3a14bc10d400b808e252c4eb800b13a6000403480a3010625fc018803513a202644ea88c9077a154a01ac97f0146275c05c84590b3e2a9c46483bd122d00c64e489a9006214c401a409985a60cfc23c87628107058c06a40638172020c1b68112808f002c4e9800113ae033c03189d1008e0264018833f0772022c16a409993ae002c4e9836700d202e429585a3070d02161de83cd030a255a031c0cf11f6274c03480b90066018c29585250b46275c068897f13920d9c02b80690172182c4ea841112e201cc09d833b13b9002e00080a307960ce41518b228003002c000406b86720f3c1e486168017276c04f80a10146275c21e897f075e252c03880d311f601444e4806913ba10a4470400193b600044e9800b129627744e4807100ae275c1b480690172084c47e81fb0b3a166c4bf852f0ae224ec0a380d30296273c4b888fb12ae00bc07480848017002c4ed403191f6212401889a88017275c1b4806901720e2c068897f019e23ec4eb80690172002c03540018016000203bc12512e1002e4e4821313b900064eb89db06d200044a580cf01a2002c47d897f13ae01a405c806b80a2167c2cd85251006000c031400b80d2275c05c838a8003275c4ed836900d202e4038800112ae014c0a583e6800301c44eb89db06d202e4000897f01a623ec0288077028e24ec4b889cf01d223ec01789c900d202e42fa85230a5e0212000c07113ae276c1b48069014201ac1de80770b0e200c000800b139202644ea80c1069607bc0fb81f3094626a457389c68133014447d833d14ad01de03489d701722ae2035c9db028201c44eb836901720264034805111f60cf4338406993ae028c18e806913b20cc4195832511f627444e980cf01a60b444e4894b12fe0c544ee8441077a084c11189db00d605042e7807707ae014c4ab422393ae01a44ec833111f6272419289d3065627444ee821306d60c74069897f0882033c4a58071017217dc4ab8053027a17a2089c20513a901ae4eb806913b20cac4e8833111f6010419289d305a2026c0bf824b01a625fc220806b0226273a03bc9d706d201c405c809880d3088c051809b13ba01a44e88ad10666116c025831080d7027c050809b049605fc15e406980d2276c4eb836b01720cb447d80cf01a627244a5897f043610f41c4406993ae0dac111831d0172028c04f86630d8a0f2c4e889d5062a0cb403b8029003a23ec03480cf00d625fc4e4894b12ae) (ReplayFast.packedGroup 6 0xfbc17880db051a01942e082a1001d01063c78885117a20e410b82a90846109457888b7047e03e41a385d7006b1fdc3964019802207b45aa82df00320e5417b82e905f2092c0d6803b0082184c2b188d500ba065c303816b100a2ba415080350086012445b87c1101e22f441c84250ca101260b5856f017e0fbc032800f0b81010e28a8a5d1189010600c82f705de128201ec1e111a500ee01388a28033012c00c801103da2d544b5896103d50066008803b002200dc08e81ed07d2028c55d811f0be20e6c050802b045a0b4417382d70942006403e8a1e807700dc08e81ed07d2028c55d811f16aa00b40f68960806f2d541a68351082200dc1cd843106aa0d44208824b032613e4114403795ae092c14740359112221454e856e803313d42504011802200645aa835f006a00ec048803d081e199c101811f047e00dc0d185d713c2128201fc26f031900ee01a8019113a02d40088b5506be024401e840f040611e408f803702b227840fa84a0802300645aa835f012200f408f811d0116077c0ed81d70516080401680b7045a211c4f0842f05d2179c4458403001a128401d80110922071c02e87b10f821f0c3dd82c50f6d00f620d84db0d12183a00cc01906a200d4208807f007a061c315403d8412080c04881db0059006601e8355006a10341a8834d082201fc0138019049a134c0b08293077e022c10483630c0a05d456b83f109f2041c06a847708ca094c01f89e2807b00d41a8841100fe016c0c38164806b2d5c01a8419082a0e845ab835f012225ac01b403592d60d4401a8779006f13cc0168289033a080a01ac23f06a225ac14981db0ef200b2004ca6114de038c0044033883a29d41aa82df06be0eac040838f05f604b2018c2a501dd00be08b835506be2d64044808f02f606c40f181e6802f055c12e8b0680232d5431c40058976176c2f085e50b7215b42b48585153607fc0e78ab30066049c002400b8bfa02ba004c0fb00922982002c5f501762b2a000c03113ae005c4ec802f13a2012c00589db000211044bf8155000a03845298a990afe04c427c823d15a60f542f3842b14be2aea002c95713ae005c4ec800b13b600bc4e88037063a00444e983c3068623ec2c885450c9225c4208855313a9000600589db005e27444eb8037000a00244ab800106ce0cd44e9400981c22a642bf863309f208f40b48ad28003002c4ed8005002e276400083bd0786274c1be88c880030014000801113a600240a18082802300bc4e88335006d002600b89d913ae00dc18e8a690012148400881d511f500465238005805e274400b89d913ae00dc18e800112fe001419b806713a6255c1e18367027a00242cd86568013162c2a0830700220402002c9d712fe00bc4e8804b006e0c7447d8005001200d44a5400981960004562835b13aa0d941c2859f0b3a14942c789210ce600244d4834b04021292002c8fb13ae25fc01b831d024600f4002894a807b032c2fa85230a5e2cca002c12311f6005c4ec89d7006e0c740998971027606ec2ac85570a4a15344908005021d002e00b89d913ae00dc0008051024600f44ab806711f60104005897e808300f44ab8051084604c458c857e80170c740058308807b275c1b4801713b210e401b804311f6010401e4043802e27641e080fd13ae10e4211802f13a2010c01b405193ae0da400b89d90872108c01789d1009600dc0188a5312ae0f04020803d11f6010e19b83e10e3100f618e803c80830f040a58536807b031c1b48439157100d6018862300ee1a7a017c01713b2275c01b831d000200d44ed843906d200f44bf802f12ae019c47d85110a56168c118402f82820da421c83c1085a032c017403d8002020c01a89db002e27644eb804112ae0f0401b89f1007a15144e985270a220cf447d4041800205440338040806b00d44bf8a47000200d44bf815513ae010647d806902e500d6020803511f501064eb801713b211040658037063a1444031852a802f275c0008051002e010201ec9df122d005e03d89d112fe032c01b831d0a2214ac2d18099002e03fc4ed4017810a00f409e89d10a2214ac2d180cb006e0c7404e80431296005c1c64043810a144429585a301960c744b9812513a625c41be815b0865005e0b38031002e220c4e885110a5215cc065800100862b140c881ef161e095449489c7041a272204ec5110a42152c01888c71296010c07d862301ae043c4b8409980f6274428885270ab625fc06580310246231c4a5813312e204ec0b6843d13b60214202407b867e00da028c9d7006e014419f89d080a3014452388fa80a3000402880c70a2214842a0854b00d22af40b989db027205440a7815306d2255c4b889cf01b22a7c0a382ad022101a6091813500d101c60be869880d3231c4a54037806200dc45a89d8806f102c018c9d7006e276403480990e0e01c44e980ad05a20edc4eb803111f600dc4ec8069013a255c04c8001088210e44bf89db06fa0554447831514d60ef403d89710c92151429385f5129604d40b9407b809601ec09880e3078a16b2056c037162100c603480308133000404c409d80d200dc4ec89d70002027404cc3310131027601b89d913ae01a403889d3013a276c21c8706813b17dc588409980de23ea041c971026205da038c03713b2275c0008071088210e44bf89db02aa))) (q (q (ReplayFast.packedGroup 6 0x2dcc0d1886b073101f603f824280f71594198805080ef0e4c427846108c608f422380f901e6190c52f809b014a029c435885516ee094c0848b0280e301c408384f900ee0cd42264077867e01c6014807101e60d12038c39f04922a3c592824680d311e459a406790b60a9443a406587d606fc1f683eb072a2c4428e820b05be001453c828080c7068c12a40518aca23ac197899a80931a4436081670d91010e14d84bb0ada19ec21f40178de2005c374803d16121bba00bc6eb0086178c2da80170dce1bc430c86e10dd20fd4212803d07f21bbc34a80930dd2010c378803d0dde176c2dc86bf00920c1437640498a7200ca021ca6d0de1005e37880170dde00f43744017802e2c24375401780a203dc378805114da176c2e385b909ce005c35f804900861bba024c049002f1b943788051006629b42ed85b90c321f7c17186ef002e0012028c2990de21a5427380510c2a1ba2028c4b709761bbc024c36f0d7d00f60078063161a014402486bf007a03743604049801e018c02484b708ea1bac3508a6d0bca161444386fa80c7003c02484b70a0e018c0c186eb026e1bea031cb0d00a2012425b89970d95012658685c70b72139c03280490482019458685b9089e11ac16f84df00ce018c2ca800f0531018e20f806280cf139c13f829911be185434d869707e60862024cb0d0946014426f8049003e1afc07b86c1117e0862032cb0d00a201943658997161a014403284df00930f640244065961a137c23a80650d42120c21d806680cb11d40328067801e1baa032c475161a137c0308595052a1bea031c00f0d29014626f805104fe240c0f78a6d0bb2290c031803d07661a5a031c4df0972014414b859500c303dc006405189be240c25c84e7001e1a5402888df01ee1b92028c29b0dc1012641b8594807b139c5ae84230b8e00f4024866109ce27cc30a800d07b21a543518af103a60d1c24c892f0905012625b84b90d961264366403d8cc2109421184e708a212f4536803d0bc212e42e186c70d7e12141cd8b19056e0c0456d8b050d7900f627384a713e60d1c578800c802309c41274005800a1c2438686f300221b54003869900e2062a008c0330de61c34024870b000a1c2422a8627000e11d4036837100e21fb436182c909ce0042002c6f30e1a119c024870b14da00142ec85e514861614019803d03be012431286210dc60a544e18ab107662d3c112822b06ee050429f857d098611f4250400594da00cc00286c300a21b8c14a89c3026e01c2028c46714da00cc00286c300921c2c11b84a0800b0a6c0024035897200d2024c0490e1a00cc53685db000e16e42e38709017e1f7c25b844f11ae0b7c04b86c280931a6438680490de60a7453684e70bca16140288071058d0146379829d044e1b0c23a8709096e1854383403986aa199c57c40338d5e1ad435d80330d6e29b42ec8a430bb6012401c800f0d5a04dc1d989c30d5210dc28640498d7629b42f285850d5e1a3c35a8887009100de01b851c80731abc14a86ad05361aa414e868f00721aea019c03307fe127c35840338d76140c01985da8093003c356403380661ad435d84df00da11d40cf86a9132e1a3c481804906e61ae2024c6a90c22240c35c84af0c8500ce35d83dd0a06176c2d285510d661ad426f849f000e1a3c23a86a90d5e240c01986b8808f09540af845306e1010e25b82408003070400040418c021ba201fc39516d20254099864c807b1c240cc86c2800b176c11380050a1900de07b8037007e010436884bb0079010601f8037067e06ac39584b714ea1cba01fc0370d4e100438f8727084a0fac24f872b09c217fc380403d893e1caa01bc49f007a100438d803707d600fc28185d914861bec02085ef09920a840d986ea8083140c2f185b5090621b447c403f807a00dc20083eb0a06127c2ec871b0dba143c37d403d801e03dc524834705da00dc1f585030bc616d4200803d007e1c74352841f126623e201fc5030bb6171c2dc80db125e065c3f8403d8a06176452185db0cc200f425b87e50d3a1a5c2648694807b1a94367841f0c3900de1768037093e1c8201bc037093a1c8a01bc72508021c6427583eb09fa176c2dc80db017e11a42e384a7068e292201ac1d30651006627783268023089c498400f8032164c0088b5503da00641ae835500760d440168961003200440f68b55072a0eec53a83eb0076010400780f90eee158c1ae8175068e0d341a880370c86105c086803d06c602dc040851909422a5401a81d10a86181c01f893311ba1ae201fc175007e140c2ed85510b8e24bc3a6886d11ba04a439e403f82ea20143968451095617242db86bb11ba1b443ef886c806b023401e8519010205d4122825707d60e5414682a1007e010c3c2821d032a1394023881f032e014401a81750bd61d34436804880a305d43a8893309660126471898713062de40c0404382ea06240218751126623743e18b790f59010e01a85030bb615442e380430a0e1414097877c8087010c48584a70fd61f9443d404382ea010c5bc88dd0ee1010e253882c806b201401a404180222d5400c8a7500760184452400f80320e5453a805d07760fac00881ed100a08fc46a8a6f021a003c46284e10255003e46a819700ba20140f6816b007601040078a9d05e1003e02e816b047e03e446a81970c0e) (ReplayFast.packedGroup 6 0x8bc0648009081600042614019804a095c02c805d00320c144404019804a095c02c87ab031e003c42140098afa16c4004801900aa096a012c25709da017427f85d914860c8a011c75f007e122200ac42700290086001805c803f08440668014803b1f543e9400188fa0aa40d7800114290066039853c802b01cc29a400980e614fa001c005002a00240018b6f0641005600a80090006102420580f700ee05d41298b6f00be131c036801c802b002400181050e1e2b4a004c0190932006427b8009047a005402580e112be0edc26e827304c1005600c823d09ee179c1a280030012006400f80f704d213ec5478023002a226200fc253009a13dc11e85e700d200844928b550059006600184a108f2001c03684c70045002600c801f00121282011c17509f62a3c17a401f803e08f407b84f70932257a00fc01f09320d8200fc04b09ee08f407983b7003e09ec42a8260803f13dc11e8664803b131c00dc049007e21b200cc253047a006427b89bb04ea215412a81b909ee08f44a48069047a0bf4010401989420ea4004c06d0021000e00e801b00120b4400f800310aa0062001c00905a208f431880030036007401280230069009600f82d10c6208f4025821e803f0b440018631047a007c4a180b501ca243413d401f80060b44318823d003e008e05a80e50626224200fc2d116da0c5c229801e803b00241688631047a0074076802507ae213a00ec009003a122c2e2401d8012006c08389b105a2012c52f401b80120b44318823d0036008c013801d08be133418c8b13062e205c07b80a300ee0fa200ec02705a218c411e801d004a0f5c26e4025928602cc085401d8046006c1688631047a009418b81b904ee09ec00e821c804b009c011801b00060b44318823d01ca09ec4a481b9063200445b9806d05fd0076013802300360b4411e8317062a184c17f801107be01b2001c003003a118c01281e50961007600182d1003a00a42568b6d069e250a014c455003f03cc209400385a2000c00f803b0039007e001802501460de400f83e8804b006c1688317062a23341c9838080070b44318800301460c5c18a8025033a1082012c077047a0074073897d0891000e168800301660acc4b4811b03b60072001c025047a0a4c57482d10bda012c071802d033a10841038003063100961688631047a17b40ed801d01ce1374321816508e60d8200ec5ed0033012c0164009803200a416e801d047a00940158009039a0b6c130831b016602d40de82790942094c23d400980320b7416d82d9003a00a4012802b047a011c0e6826106360394250806315f6001c1578008808f08f41338ad48033006411e804701460142023c019008e2154318806105620de41be806b15e2101a035c3130792128458e86430815018600c804701ca08f4028c06b062900660398019008e0994131823d04ae018404f80b30272054c0378317062a173c028830d08fa0e4c45a83fd04a60c3c0e3820f018a151c03a81b480c3006402382650c6208f40308079168a0f8a03cc39b00c101d649e836b128901860238315016a003c15c40478c6208f40238315063202cc249848b0155011e318823d00c20f441e4827b008e0c5c05a818c80c3018401a80a906261284123800702e201441d6806d098d018603780a3006b00d418b4047847a0f444208495102500d611e8a6307ae124c40940198c6208f400c823d09420c6418b80a9008d0066531848b09261f6c33c89bb02ba0f5c0854011806a1c7c00c836f002100d639380110e02003c00b823500ea131a00cc011001e005c38082a500321c5c07b80350e3e1c9c2638234806b01dc15a827d02ea131c4c540198e5e1c9c2718011001e005c38082a500321cac25b80750a161a9a00cc00f132e1264263872d097a0062008c00f002e1c04152856100661b4411380350e2e138c008872f09720184528401180222c2439540118e0200cc00780170da20a9400840358e0200cc00780170da20a9403c872b0023066425d8011006a07f4396872f03a21a0a03cc6d10e02003c00b8033114a0bdc0cb81a5033e00d41ae80f300fa1cba030c06104d501d607b800d132e1cac03a82390ac218bc2b7872e80eb0b7c185407380e6176c03a4073801e005c2bd80730c3d01d6536863e80e701cc03a8b0a808708fc08c4021804200a42aa81a6807f01ec53685db0b7212ec273800f03de19844f98079008601fc39b88c3153600fc3b9407f94da17645218043097601fc39d8735043210d41d9407f94da17942c285db0b72139c03c80430c7a230c54d8767007f0b7c01f407b81ee01e603d804303de01e414d8297010601fc374875b0fc5020e3b6876b0ed101fe0f781ec80f701e414d823300f20a5c14d807b001e1e7a03dc1c9047a12ec0cc8877089616ca03cc4e7001a12ec4f940438976010c0cc829f11b2048c14f841f11321ea44e1800f0dd1010e14f84bb03e2107c53685db0bca16e42c280db08da112c03c8043160e21f203ccb070f79010e0218ab280a301e42b2832b00a100561cb82eb038607140e38457002901e603d88e480ef020c03b823d00fe01e414184f907262964200856b0a76041c2ea851a80f301fc2508393047a2c9c27c808301e601e43064083952a08f45b9808310d601fc321845f0941020e11e8b7300fe1174250407f847a)) (q (ReplayFast.packedGroup 5 0x3c01981a1033a00144218881009e063c37b800710510056001871280270054001801310f1005601a8003136622ea009c5d91486003c005800900021ba41d9842301ea07740fc400d86ae177c010400b8002265c00480170052000c000800f0ebe003453685e50b0a0024019800b100e18f443c400980120004021800e80130004432800f001207941ac81648013091456e8001800229b42f28585001e00cc0018009093e004c403886d156621e2009c003000200dc24f871307ee000c0008037093e003453685e30b6a0c743a6886d11b2009c009801e801300240078003000200dc23a875f001a21b400a81df0049005653685e30b6a000c1fb8b010542197c1b78066801300540018008801f00540018729001e00f43748001000621e45a784bd093a22ea00ac49f0001004e2118974800b176452181f908460ecc0024007847a13e400380f10335000e00089e1002629b42ed85b901b6065c05f82df0b8e000c24782028027003c0008015003a000c5368023003600dc4b08091005a003404085dd09be1f1428b8933001a29b42f185b50bb61544233867f0032108c3c488cb00261e0200dc0150006000401b81c9003a008c1048363000606840cb8a6d0bb616942dc82df003611bc2388065099614141d587148047126c129805a803b000c53685db0b7221ac0cb80db0c75005653a800306de005200dc07101f5005600082e705e6000c0e4800f06aa07745aa81a9060a0484307864d15f22c1c01c8adb14fe134405a818d04f5000e007802b000600ec53685e30bca00fc2da858500020c7400d87430caa1f3c3c9816709ce00dc16382c30fa6084411582ab07f6110c00a81ca8037000c233803f0056007400d8744803b000c01d8a6d0bca161401f88870d81000e01f80f700062c3401584df001a165425b86ce8007003c01f8a6d0bb2290c58685a5000600dc00e802301621f9a011c00f08ce0074006802300172d540178a7500621bdc16f800b0de900760068b55007e1ba43e983fb005e29d416f801c8007000c0e4403b801e00ac233803f0fce1ba400dc01b138500d624e80008057003c00b883d105d00a601b8000804f0fec2224025808221e2010c20303b2021a000c0030001007e28383ed14da17942c285e30b6a17642d5800d04420da40a68021058e007c02980570c520f1c3164021884a1bda00cc507025d001e26b825e80030004010806d000e12641d4804480030724000800980321b72000c0f70002017436e86fb00320a6c14a86cb000b045400b4001800a225c28185e50b0a17642ba8a4304fa017425186dd05221bec5408a4511d20b0401983770426) (ReplayFast.packedGroup 1 0x11001611d400980010016003c00180290ebe005428185db0b4a0014006867d0e35001601a8003002600a43af85030012005400081b70016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17070 : (runProg 6 (evenMask 217) (s17070,get4 s17070 0) p17070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H3_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4013 := (m.poolC true [11, 42] [2] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h63 h64 h74 h76 h84 h90 h94 h102 h109 h116 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u109 (R u102 Z2382 102) 109) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have u128 := (R u126 (R (R (R (R (R Z3210 u94 94) u110 110) u118 118) u122 122) u125 125) 126)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u112 := (R u128 (R u126 (R u120 Z3304 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u119 := (R u128 (R u120 (R u116 Z2909 116) 120) 128)
  have u104 := (R u128 (R u120 (R u116 Z2921 116) 120) 128)
  have u88 := (R u128 (R u120 (R u116 Z2922 116) 120) 128)
  have good : Claims4 f s17070 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5275 u124 124),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1108,(R (R Z7707 u88 88) u104 104),Z1108,Z1108⟩,Z2270,Z3885⟩,⟨⟨Z247,(R Z5638 u96 96),Z247,Z247⟩,(R Z1469 u61 61),Z2632,(R Z4614 u124 124)⟩,⟨⟨(R Z515 u12 12),Z6811,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1765,(R (R Z3094 u28 28) u64 64),(R (R (R (R Z4836 u12 12) u76 76) u96 96) u124 124)⟩,⟨⟨(R u1 Z823 1),(R Z7418 u104 104),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2035,Z3615,Z5017⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5429 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1177 u88 88) u119 119),(R Z7787 u104 104),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,(R u62 Z2367 62),(R (R Z4001 u12 12) u76 76)⟩,⟨⟨(R u71 Z321 71),Z5757,(R u71 Z321 71),(R u71 Z321 71)⟩,Z1553,(R (R u116 (R Z2716 u84 84) 116) u124 124),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z646,(R Z6844 u28 28),Z646,Z646⟩,Z1820,Z3351,(R (R (R Z4883 u12 12) u76 76) u112 112)⟩,⟨⟨(R u90 Z907 90),Z7470,(R u90 Z907 90),(R u90 Z907 90)⟩,(R u121 (R u109 Z2126 109) 121),Z3692,(R Z5105 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5514 u96 96) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 (R u90 Z1270 90) 121),Z2472,Z4084⟩,⟨⟨(R u7 Z338 7),(R (R Z5848 u112 112) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,(R (R Z1628 u28 28) u64 64),(R u63 Z2843 63),(R (R (R Z4771 u12 12) u76 76) u96 96)⟩,⟨⟨(R u7 Z714 7),(R (R Z6877 u104 104) u119 119),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1859,Z3422,Z4922⟩,⟨⟨(R Z968 u84 84),(R Z7557 u104 104),(R Z968 u84 84),(R Z968 u84 84)⟩,Z2196,Z3783,(R (R Z5181 u84 84) u124 124)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5570 u112 112) u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,(R Z1366 u28 28),(R u121 Z2550 121),(R Z4342 u112 112)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),(R Z6782 u88 88),(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,Z1720,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4813 u12 12) u76 76) u96 96)⟩,⟨⟨(R u71 Z751 71),Z7261,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R (R u102 Z1975 102) u110 110) u118 118),Z3498,Z4969⟩,⟨⟨Z1060,Z7601,Z1060,Z1060⟩,Z2237,Z3862,(R Z5235 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5293 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R Z7723 u88 88) u104 104),(R (R (R Z1128 u88 88) u94 94) u118 118),(R (R (R Z1128 u88 88) u94 94) u118 118)⟩,(R (R (R Z2293 u76 76) u112 112) u124 124),Z3939⟩,⟨⟨(R u102 Z288 102),(R (R Z5648 u96 96) u124 124),(R u102 Z288 102),(R u102 Z288 102)⟩,Z1487,(R Z2637 u52 52),(R (R Z4666 u112 112) u124 124)⟩,⟨⟨(R Z540 u76 76),Z6815,(R Z540 u76 76),(R Z540 u76 76)⟩,Z1788,(R u62 Z3193 62),(R (R Z4843 u12 12) u76 76)⟩,⟨⟨(R u65 Z847 65),(R Z7440 u88 88),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z2054 u38 38) u56 56),Z3633,(R Z5038 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5437 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1196,Z7799,Z1196,Z1196⟩,(R u63 Z2411 63),(R (R Z4009 u12 12) u76 76)⟩,⟨⟨(R u71 Z326 71),(R Z5770 u112 112),(R u71 Z326 71),(R u71 Z326 71)⟩,(R u63 Z1560 63),(R Z2741 u61 61),(R (R (R Z4751 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z673 u10 10),Z6856,(R Z673 u10 10),(R Z673 u10 10)⟩,Z1827,Z3357,(R (R Z4890 u12 12) u76 76)⟩,⟨⟨Z917,(R Z7491 u28 28),Z917,Z917⟩,Z2147,Z3713,(R (R (R Z5120 u84 84) u96 96) u112 112)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z5522,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,(R u121 Z1277 121),(R Z2480 u64 64),(R Z4154 u84 84)⟩,⟨⟨(R u7 Z342 7),Z6751,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1659,(R u57 Z2941 57),(R (R (R Z4777 u12 12) u76 76) u112 112)⟩,⟨⟨(R u7 Z722 7),Z6955,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1893 u38 38) u45 45),Z3430,Z4927⟩,⟨⟨Z982,(R (R Z7578 u28 28) u88 88),Z982,Z982⟩,Z2217,Z3805,(R Z5215 u112 112)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5596 u96 96) u124 124),(R Z189 u76 76),(R Z189 u76 76)⟩,Z1375,Z2579,(R Z4422 u96 96)⟩,⟨⟨(R u65 Z424 65),Z6787,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u102 Z1743 102),(R u57 Z3020 57),(R (R (R Z4819 u12 12) u76 76) u112 112)⟩,⟨⟨Z778,(R Z7273 u104 104),Z778,Z778⟩,(R u7 Z1986 7),Z3512,(R Z4981 u96 96)⟩,⟨⟨Z1073,(R Z7613 u104 104),Z1073,Z1073⟩,Z2241,Z3868,(R Z5241 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5305 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u7 Z1137 7),(R Z7734 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u109 Z2336 109),(R (R (R Z3980 u12 12) u76 76) u84 84)⟩,⟨⟨(R u102 Z292 102),(R Z5673 u112 112),(R u102 Z292 102),(R u102 Z292 102)⟩,(R (R Z1497 u94 94) u125 125),(R u116 Z2648 116),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨(R Z625 u45 45),(R Z6832 u88 88),(R Z625 u45 45),(R Z625 u45 45)⟩,Z1805,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R (R Z4861 u12 12) u76 76) u112 112)⟩,⟨⟨(R u65 Z854 65),(R (R Z7448 u28 28) u104 104),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u57 Z2086 57),Z3647,(R Z5052 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5467,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1207 u56 56),(R Z7829 u119 119),(R Z1207 u56 56),(R Z1207 u56 56)⟩,(R u109 Z2440 109),(R (R (R Z4022 u12 12) u76 76) u112 112)⟩,⟨⟨(R u71 Z330 71),(R Z5784 u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1590,(R (R (R Z2769 u118 118) u119 119) u125 125),(R (R (R Z4756 u12 12) u76 76) u84 84)⟩,⟨⟨(R u74 Z679 74),(R Z6862 u119 119),(R u74 Z679 74),(R u74 Z679 74)⟩,Z1836,Z3375,(R Z4904 u84 84)⟩,⟨⟨Z938,(R (R Z7512 u28 28) u88 88),Z938,Z938⟩,(R Z2162 u10 10),Z3756,(R (R Z5136 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5544 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u90 (R u74 Z1322 74) 90),(R u57 Z2518 57),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R u71 Z362 71),Z6760,(R u71 Z362 71),(R u71 Z362 71)⟩,(R u65 Z1689 65),(R u121 Z2955 121),(R (R (R Z4782 u12 12) u76 76) u124 124)⟩,⟨⟨(R u71 Z736 71),Z7031,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u109 (R u102 Z1902 102) 109),Z3452,Z4933⟩,⟨⟨Z1023,(R Z7589 u28 28),Z1023,Z1023⟩,Z2224,Z3825,Z5223⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5613 u96 96),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,Z1388,(R Z2586 u52 52),(R Z4485 u112 112)⟩,⟨⟨(R u90 (R u74 Z472 74) 90),(R Z6796 u28 28),(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,(R u102 Z1750 102),(R u63 (R u57 Z3030 57) 63),(R (R (R Z4824 u12 12) u76 76) u124 124)⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z7322 u28 28),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,(R u7 Z1993 7),Z3547,(R Z4986 u96 96)⟩,⟨⟨Z1077,(R Z7629 u119 119),Z1077,Z1077⟩,Z2245,Z3876,Z5248⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5424 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1148 7),(R (R Z7743 u28 28) u104 104),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R Z3996 u12 12) u76 76)⟩,⟨⟨(R u7 Z317 7),(R Z5700 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u62 Z1510 62),(R u120 (R u116 Z2693 116) 120),(R (R Z4739 u12 12) u76 76)⟩,⟨⟨(R u109 Z635 109),(R Z6839 u28 28),(R u109 Z635 109),(R u109 Z635 109)⟩,Z1815,Z3326,(R (R (R Z4869 u12 12) u76 76) u112 112)⟩,⟨⟨Z877,Z7461,Z877,Z877⟩,(R u121 Z2119 121),Z3670,(R (R Z5066 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5497 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1253 57),(R (R Z7845 u104 104) u119 119),(R u57 Z1253 57),(R u57 Z1253 57)⟩,Z2459,(R (R Z4034 u12 12) u76 76)⟩,⟨⟨Z334,(R Z5812 u124 124),Z334,Z334⟩,(R (R Z1603 u96 96) u127 127),(R u62 Z2781 62),(R (R (R Z4764 u12 12) u76 76) u84 84)⟩,⟨⟨Z705,(R Z6868 u119 119),Z705,Z705⟩,(R u116 Z1852 116),Z3385,(R Z4911 u84 84)⟩,⟨⟨Z958,Z7535,Z958,Z958⟩,(R u74 Z2177 74),Z3776,(R Z5161 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5549 u124 124),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1358,(R u121 Z2542 121),(R Z4225 u112 112)⟩,⟨⟨(R u1 Z398 1),(R Z6774 u104 104),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u65 Z1698 65),(R u121 Z2962 121),(R (R Z4804 u12 12) u76 76)⟩,⟨⟨(R u71 Z745 71),Z7218,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u109 Z1914 109),Z3471,Z4956⟩,⟨⟨Z1053,(R Z7593 u28 28),Z1053,Z1053⟩,Z2232,Z3858,Z5229⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5632 u96 96) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1392,(R u116 Z2602 116),(R Z4506 u124 124)⟩,⟨⟨(R u90 (R u74 Z486 74) 90),(R Z6807 u88 88),(R u90 (R u74 Z486 74) 90),(R u90 (R u74 Z486 74) 90)⟩,(R u102 Z1756 102),(R u121 Z3060 121),(R (R (R (R Z4831 u12 12) u76 76) u96 96) u112 112)⟩,⟨⟨(R (R (R Z809 u76 76) u96 96) u112 112),(R Z7400 u88 88),(R (R (R Z809 u76 76) u96 96) u112 112),(R (R (R Z809 u76 76) u96 96) u112 112)⟩,(R u71 Z2016 71),Z3589,(R Z4995 u112 112)⟩,⟨⟨Z1089,(R (R Z7688 u28 28) u88 88),Z1089,Z1089⟩,Z2253,Z3880,(R Z5270 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5279,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R Z1124 u88 88) u94 94) u118 118),(R Z7708 u88 88),(R (R (R Z1124 u88 88) u94 94) u118 118),(R (R (R Z1124 u88 88) u94 94) u118 118)⟩,(R (R Z2289 u112 112) u124 124),Z3886⟩,⟨⟨(R Z269 u38 38),(R Z5639 u96 96),(R Z269 u38 38),(R Z269 u38 38)⟩,(R Z1470 u61 61),Z2633,(R Z4650 u112 112)⟩,⟨⟨(R Z518 u12 12),Z6812,(R Z518 u12 12),(R Z518 u12 12)⟩,Z1771,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4839 u12 12) u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z7424 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2048,Z3616,(R Z5019 u124 124)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5433 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1184,Z7791,Z1184,Z1184⟩,Z2401,(R (R Z4002 u12 12) u76 76)⟩,⟨⟨(R u71 Z322 71),(R Z5759 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1554,Z2719,(R (R Z4746 u12 12) u76 76)⟩,⟨⟨Z652,(R Z6845 u28 28),Z652,Z652⟩,Z1822,Z3352,(R (R (R Z4884 u12 12) u76 76) u112 112)⟩,⟨⟨(R u90 Z908 90),(R Z7479 u104 104),(R u90 Z908 90),(R u90 Z908 90)⟩,(R u121 (R u109 Z2128 109) 121),Z3696,(R (R Z5108 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z5515 u96 96),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,(R u121 (R u90 Z1271 90) 121),(R Z2475 u64 64),Z4086⟩,⟨⟨(R u7 Z339 7),(R Z5855 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,(R (R Z1629 u28 28) u64 64),(R Z2848 u56 56),(R (R Z4772 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),Z6878,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u116 Z1860 116),Z3425,Z4923⟩,⟨⟨Z971,Z7561,Z971,Z971⟩,Z2198,Z3789,(R (R Z5188 u84 84) u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5588 u96 96),(R Z163 u12 12),(R Z163 u12 12)⟩,Z1372,(R u121 Z2551 121),Z4350⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z6783 u28 28),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,Z1726,(R u62 (R u57 Z2971 57) 62),(R (R Z4814 u12 12) u76 76)⟩,⟨⟨Z758,Z7265,Z758,Z758⟩,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z3500,(R Z4972 u112 112)⟩,⟨⟨Z1062,Z7605,Z1062,Z1062⟩,Z2238,Z3863,(R Z5237 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z5294 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1129,(R Z7727 u88 88),Z1129,Z1129⟩,(R (R (R Z2294 u76 76) u112 112) u124 124),(R Z3947 u112 112)⟩,⟨⟨(R u102 Z289 102),Z5663,(R u102 Z289 102),(R u102 Z289 102)⟩,Z1490,(R u116 Z2642 116),Z4694⟩,⟨⟨(R Z541 u76 76),(R Z6817 u119 119),(R Z541 u76 76),(R Z541 u76 76)⟩,Z1791,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z4845 u12 12) u76 76)⟩,⟨⟨(R u65 Z849 65),(R Z7444 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2055 u56 56),Z3642,(R (R Z5040 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5438 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1199,(R Z7808 u104 104),Z1199,Z1199⟩,(R u63 Z2420 63),(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R u71 Z327 71),(R (R Z5772 u112 112) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,(R u63 Z1563 63),(R Z2744 u61 61),(R (R (R Z4753 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z675 u10 10),(R Z6858 u104 104),(R Z675 u10 10),(R Z675 u10 10)⟩,Z1829,Z3359,(R (R (R Z4892 u12 12) u76 76) u124 124)⟩,⟨⟨Z919,Z7494,Z919,Z919⟩,Z2157,Z3716,(R (R Z5121 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z5525 u112 112),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,(R u121 Z1279 121),Z2507,(R (R Z4161 u84 84) u112 112)⟩,⟨⟨(R u7 Z343 7),Z6756,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u1 Z1663 1),(R u57 Z2945 57),(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R u7 Z723 7),(R Z6961 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1894 u38 38),Z3441,(R Z4930 u112 112)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z7581 u88 88),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,Z2220,Z3806,Z5216⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5610 u96 96) u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,Z1376,(R Z2581 u52 52),(R (R Z4442 u96 96) u112 112)⟩,⟨⟨(R u65 Z427 65),(R Z6788 u104 104),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u102 Z1744 102),(R u57 Z3021 57),(R (R Z4820 u12 12) u76 76)⟩,⟨⟨(R Z779 u12 12),Z7274,(R Z779 u12 12),(R Z779 u12 12)⟩,(R u7 Z1987 7),Z3522,(R Z4982 u96 96)⟩,⟨⟨Z1074,Z7614,Z1074,Z1074⟩,Z2242,Z3873,(R Z5242 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5308 u124 124),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u7 Z1139 7),(R (R Z7736 u28 28) u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u109 Z2339 109),(R (R Z3982 u12 12) u76 76)⟩,⟨⟨(R u102 Z293 102),(R Z5689 u112 112),(R u102 Z293 102),(R u102 Z293 102)⟩,(R (R Z1498 u94 94) u125 125),(R u116 Z2649 116),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R u109 Z629 109),(R (R Z6834 u88 88) u104 104),(R u109 Z629 109),(R u109 Z629 109)⟩,Z1808,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z7449 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 Z2112 121),Z3649,(R Z5059 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5488 u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1248 57),Z7837,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2452 u112 112) u127 127),(R (R (R Z4024 u12 12) u76 76) u112 112)⟩,⟨⟨(R u71 Z331 71),(R Z5796 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1591,(R (R Z2770 u118 118) u125 125),(R (R (R Z4758 u12 12) u76 76) u84 84)⟩,⟨⟨(R u74 Z683 74),(R Z6864 u104 104),(R u74 Z683 74),(R u74 Z683 74)⟩,Z1846,Z3380,(R Z4906 u84 84)⟩,⟨⟨Z940,(R Z7515 u88 88),Z940,Z940⟩,Z2164,Z3760,(R (R Z5150 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5545,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u90 (R u74 Z1328 74) 90),(R u121 Z2535 121),Z4196⟩,⟨⟨(R u71 Z365 71),Z6761,(R u71 Z365 71),(R u71 Z365 71)⟩,(R u65 Z1692 65),(R u121 Z2956 121),(R (R (R Z4800 u12 12) u76 76) u96 96)⟩,⟨⟨(R u71 Z739 71),(R Z7033 u119 119),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u102 Z1903 102),Z3456,(R Z4935 u124 124)⟩,⟨⟨Z1032,(R Z7590 u28 28),Z1032,Z1032⟩,Z2226,Z3830,Z5225⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5615 u96 96) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1389,(R u116 Z2589 116),(R Z4486 u112 112)⟩,⟨⟨(R u90 (R u74 Z476 74) 90),Z6799,(R u90 (R u74 Z476 74) 90),(R u90 (R u74 Z476 74) 90)⟩,(R u102 Z1751 102),(R u63 (R u57 Z3031 57) 63),(R (R (R Z4826 u12 12) u76 76) u96 96)⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z7366,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,(R u7 Z1995 7),Z3550,(R Z4987 u96 96)⟩,⟨⟨Z1079,(R Z7639 u88 88),Z1079,Z1079⟩,Z2247,Z3877,(R Z5251 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5425,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1167 71),(R (R Z7749 u28 28) u104 104),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R Z3997 u12 12) u76 76) u96 96)⟩,⟨⟨(R u71 Z318 71),(R Z5703 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u62 Z1515 62),(R u116 Z2695 116),(R (R Z4741 u12 12) u76 76)⟩,⟨⟨Z637,(R Z6840 u28 28),Z637,Z637⟩,Z1816,Z3337,(R (R Z4870 u12 12) u76 76)⟩,⟨⟨(R Z888 u26 26),(R Z7463 u104 104),(R Z888 u26 26),(R Z888 u26 26)⟩,(R u121 (R u109 Z2121 109) 121),Z3689,(R (R Z5089 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5509 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1254 57),(R Z7850 u119 119),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2461,(R (R Z4036 u12 12) u76 76)⟩,⟨⟨(R u7 Z335 7),(R Z5838 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1604 u96 96) u127 127),(R u62 Z2790 62),(R (R (R (R Z4766 u12 12) u76 76) u84 84) u124 124)⟩,⟨⟨(R u7 Z707 7),(R Z6869 u104 104),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1853,Z3386,(R (R Z4914 u84 84) u112 112)⟩,⟨⟨(R Z964 u84 84),(R Z7541 u104 104),(R Z964 u84 84),(R Z964 u84 84)⟩,(R (R Z2183 u110 110) u122 122),Z3778,(R (R Z5163 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5553,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1362 u28 28),(R u121 Z2544 121),(R Z4226 u112 112)⟩,⟨⟨(R u1 Z401 1),Z6775,(R u1 Z401 1),(R u1 Z401 1)⟩,(R u65 Z1700 65),(R u121 Z2963 121),(R (R (R Z4806 u12 12) u76 76) u112 112)⟩,⟨⟨(R u71 Z746 71),(R Z7222 u104 104),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u102 Z1957 102),Z3472,(R Z4959 u112 112)⟩,⟨⟨Z1054,(R Z7594 u28 28),Z1054,Z1054⟩,Z2233,Z3859,Z5230⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5633 u96 96) u112 112),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,Z1393,(R (R Z2611 u118 118) u122 122),(R Z4564 u112 112)⟩,⟨⟨(R (R u74 Z488 74) u76 76),(R Z6808 u28 28),(R (R u74 Z488 74) u76 76),(R (R u74 Z488 74) u76 76)⟩,(R u102 Z1757 102),(R (R Z3069 u124 124) u127 127),(R (R (R Z4832 u12 12) u76 76) u96 96)⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z7407,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,(R u71 Z2018 71),Z3591,Z4998⟩,⟨⟨Z1097,(R (R Z7693 u28 28) u88 88),Z1097,Z1097⟩,Z2254,Z3881,Z5271⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5283 u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R Z7713 u88 88) u104 104),(R (R (R Z1126 u88 88) u94 94) u118 118),(R (R (R Z1126 u88 88) u94 94) u118 118)⟩,(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R Z3895 u12 12) u76 76)⟩,⟨⟨(R Z270 u38 38),(R (R Z5641 u96 96) u124 124),(R Z270 u38 38),(R Z270 u38 38)⟩,(R Z1471 u61 61),(R Z2634 u52 52),(R Z4654 u112 112)⟩,⟨⟨Z519,(R Z6813 u104 104),Z519,Z519⟩,Z1773,(R u62 Z3191 62),(R (R Z4840 u12 12) u76 76)⟩,⟨⟨(R u65 Z843 65),Z7430,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2052 u38 38),Z3619,(R Z5036 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5434 u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1187,(R Z7793 u119 119),Z1187,Z1187⟩,(R u63 Z2407 63),(R (R Z4003 u12 12) u76 76)⟩,⟨⟨(R u71 Z324 71),(R Z5768 u112 112),(R u71 Z324 71),(R u71 Z324 71)⟩,(R u63 Z1557 63),Z2735,(R (R Z4747 u12 12) u76 76)⟩,⟨⟨Z654,Z6852,Z654,Z654⟩,Z1823,Z3353,(R (R (R Z4885 u12 12) u76 76) u112 112)⟩,⟨⟨(R u90 Z910 90),Z7483,(R u90 Z910 90),(R u90 Z910 90)⟩,Z2136,Z3708,(R Z5109 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5517 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,(R u121 Z1274 121),(R Z2477 u64 64),(R Z4096 u112 112)⟩,⟨⟨(R u7 Z340 7),(R Z5858 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,(R (R Z1631 u28 28) u64 64),(R u57 Z2939 57),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),(R Z6880 u119 119),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u116 Z1864 116),Z3427,(R Z4924 u96 96)⟩,⟨⟨Z973,(R Z7563 u119 119),Z973,Z973⟩,Z2207,Z3801,Z5208⟩⟩,⟨⟨⟨Z164,(R (R Z5591 u96 96) u112 112),Z164,Z164⟩,Z1373,Z2556,(R Z4394 u112 112)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z6785,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,(R Z1734 u38 38),Z3018,(R (R Z4816 u12 12) u76 76)⟩,⟨⟨Z768,(R Z7267 u104 104),Z768,Z768⟩,(R u7 Z1981 7),Z3501,Z4973⟩,⟨⟨Z1067,(R Z7607 u104 104),Z1067,Z1067⟩,Z2239,Z3864,(R Z5238 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5296 u112 112) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z1132 7),(R (R Z7729 u88 88) u119 119),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u109 Z2332 109),(R (R Z3974 u12 12) u76 76)⟩,⟨⟨Z290,(R Z5665 u112 112),Z290,Z290⟩,(R (R Z1495 u94 94) u125 125),(R u116 Z2643 116),(R Z4702 u124 124)⟩,⟨⟨Z599,(R (R Z6829 u28 28) u88 88),Z599,Z599⟩,Z1793,(R u63 Z3231 63),(R (R (R Z4847 u12 12) u76 76) u124 124)⟩,⟨⟨(R u65 Z851 65),(R Z7445 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z2056 u38 38) u56 56),Z3644,Z5043⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5441 u96 96) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1205 u56 56),(R Z7823 u104 104),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R Z2423 u45 45),(R (R Z4013 u12 12) u76 76)⟩,⟨⟨(R u71 Z328 71),(R Z5777 u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1564,(R (R (R Z2766 u118 118) u119 119) u125 125),(R (R (R Z4754 u12 12) u76 76) u84 84)⟩,⟨⟨Z676,Z6859,Z676,Z676⟩,Z1831,Z3372,(R (R (R Z4896 u12 12) u76 76) u124 124)⟩,⟨⟨Z922,Z7497,Z922,Z922⟩,(R Z2159 u10 10),Z3750,(R (R Z5123 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5528,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u121 Z1280 121),(R u57 Z2509 57),(R (R Z4162 u84 84) u112 112)⟩,⟨⟨(R u7 Z344 7),Z6757,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u1 Z1666 1),(R u57 Z2947 57),(R (R Z4779 u12 12) u76 76)⟩,⟨⟨(R u7 Z725 7),Z6978,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u109 (R u102 Z1899 102) 109),Z3443,Z4931⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z7584 u88 88),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,Z2222,Z3823,Z5218⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z5611 u96 96),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,Z1379,(R Z2582 u52 52),(R Z4450 u96 96)⟩,⟨⟨(R u65 Z428 65),Z6789,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1746,(R u57 Z3022 57),(R (R Z4821 u12 12) u76 76)⟩,⟨⟨(R Z780 u12 12),(R Z7283 u104 104),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u7 Z1990 7),Z3528,(R (R Z4984 u96 96) u112 112)⟩,⟨⟨Z1075,(R Z7623 u104 104),Z1075,Z1075⟩,Z2243,Z3874,(R Z5243 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5421,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u7 Z1143 7),(R Z7737 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R Z3990 u12 12) u76 76)⟩,⟨⟨Z294,(R (R Z5691 u112 112) u124 124),Z294,Z294⟩,(R u62 Z1504 62),Z2655,(R (R Z4737 u12 12) u76 76)⟩,⟨⟨Z631,(R Z6835 u88 88),Z631,Z631⟩,Z1813,Z3318,(R (R Z4864 u12 12) u76 76)⟩,⟨⟨Z859,(R Z7450 u28 28),Z859,Z859⟩,(R u121 (R u109 Z2115 109) 121),Z3661,(R (R Z5060 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5489 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1250 57),(R Z7839 u119 119),(R u57 Z1250 57),(R u57 Z1250 57)⟩,Z2455,(R (R Z4026 u12 12) u76 76)⟩,⟨⟨(R u71 Z332 71),(R (R Z5800 u112 112) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1601 u96 96) u127 127),(R (R Z2771 u119 119) u125 125),(R (R (R (R Z4761 u12 12) u76 76) u84 84) u112 112)⟩,⟨⟨(R u74 Z689 74),Z6865,(R u74 Z689 74),(R u74 Z689 74)⟩,(R u116 Z1847 116),Z3382,(R Z4907 u84 84)⟩,⟨⟨Z942,(R Z7518 u88 88),Z942,Z942⟩,(R u74 Z2166 74),Z3762,(R Z5153 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5546,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R u90 Z1336 90) u94 94) u122 122),(R u121 Z2538 121),Z4197⟩,⟨⟨(R (R Z386 u88 88) u104 104),Z6771,(R (R Z386 u88 88) u104 104),(R (R Z386 u88 88) u104 104)⟩,(R u65 Z1694 65),(R u121 Z2957 121),(R (R Z4801 u12 12) u76 76)⟩,⟨⟨(R u71 Z740 71),(R Z7192 u28 28),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u109 (R u102 Z1905 102) 109),Z3469,Z4952⟩,⟨⟨Z1046,(R Z7591 u28 28),Z1046,Z1046⟩,Z2228,Z3833,Z5226⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5619 u96 96),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1390,(R u116 Z2590 116),Z4494⟩,⟨⟨(R u90 (R u74 Z483 74) 90),(R Z6801 u104 104),(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,Z1752,(R u121 Z3058 121),(R (R (R Z4828 u12 12) u76 76) u96 96)⟩,⟨⟨(R (R (R Z807 u76 76) u96 96) u112 112),(R Z7394 u119 119),(R (R (R Z807 u76 76) u96 96) u112 112),(R (R (R Z807 u76 76) u96 96) u112 112)⟩,(R u7 Z1996 7),Z3572,(R (R Z4989 u96 96) u124 124)⟩,⟨⟨Z1082,(R Z7648 u28 28),Z1082,Z1082⟩,Z2248,Z3878,Z5253⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5426,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z1169 71),(R Z7750 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u62 Z2360 62),(R (R (R Z3998 u12 12) u76 76) u96 96)⟩,⟨⟨(R u71 Z319 71),(R Z5754 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,(R u62 Z1516 62),(R u120 (R u116 Z2698 116) 120),(R (R Z4742 u12 12) u76 76)⟩,⟨⟨(R u109 Z641 109),(R Z6841 u28 28),(R u109 Z641 109),(R u109 Z641 109)⟩,Z1818,Z3339,(R (R Z4872 u12 12) u76 76)⟩,⟨⟨(R u90 Z895 90),Z7464,(R u90 Z895 90),(R u90 Z895 90)⟩,(R u121 Z2123 121),Z3690,(R (R Z5095 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R Z5511 u96 96),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,(R u121 (R u90 Z1265 90) 121),Z2463,(R (R (R Z4042 u12 12) u76 76) u124 124)⟩,⟨⟨(R u7 Z336 7),(R (R Z5841 u112 112) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,(R Z1605 u127 127),(R u63 Z2836 63),(R (R Z4769 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),(R Z6874 u104 104),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u116 Z1854 116),Z3388,(R Z4915 u84 84)⟩,⟨⟨(R Z966 u84 84),(R Z7547 u104 104),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2189,Z3780,(R (R Z5174 u84 84) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5566 u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1363 u28 28),(R u121 Z2547 121),(R Z4227 u112 112)⟩,⟨⟨(R u1 Z402 1),Z6779,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u65 Z1701 65),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4807 u12 12) u76 76)⟩,⟨⟨(R u71 Z748 71),(R (R Z7238 u28 28) u88 88),(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z3475,Z4961⟩,⟨⟨Z1056,(R (R Z7596 u28 28) u119 119),Z1056,Z1056⟩,Z2234,Z3860,Z5231⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5634 u96 96) u112 112),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),Z2613,(R Z4582 u124 124)⟩,⟨⟨Z493,Z6809,Z493,Z493⟩,Z1758,(R (R Z3092 u52 52) u64 64),(R (R (R Z4833 u12 12) u76 76) u96 96)⟩,⟨⟨Z811,(R Z7412 u88 88),Z811,Z811⟩,(R u71 Z2021 71),Z3613,Z5015⟩,⟨⟨Z1098,(R (R Z7694 u28 28) u88 88),Z1098,Z1098⟩,Z2256,Z3882,Z5272⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5292 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z7714 u88 88),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,(R (R Z2292 u76 76) u124 124),Z3915⟩,⟨⟨Z287,(R (R Z5645 u96 96) u124 124),Z287,Z287⟩,Z1485,(R Z2635 u52 52),(R Z4658 u112 112)⟩,⟨⟨Z535,Z6814,Z535,Z535⟩,Z1787,(R u62 Z3192 62),(R (R (R Z4842 u12 12) u76 76) u112 112)⟩,⟨⟨(R u65 Z845 65),(R (R Z7434 u28 28) u88 88),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z2053 u38 38) u56 56),Z3620,(R Z5037 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5436 u96 96) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1193,(R Z7798 u104 104),Z1193,Z1193⟩,(R u63 Z2409 63),(R (R Z4004 u12 12) u76 76)⟩,⟨⟨(R u71 Z325 71),(R Z5769 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1558,(R Z2740 u61 61),(R (R (R Z4749 u12 12) u76 76) u124 124)⟩,⟨⟨Z667,Z6853,Z667,Z667⟩,Z1825,Z3355,(R (R (R (R Z4887 u12 12) u76 76) u112 112) u124 124)⟩,⟨⟨(R Z913 u84 84),(R Z7485 u119 119),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2141,Z3710,(R (R Z5117 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5519 u96 96) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u121 Z1276 121),(R Z2479 u64 64),(R Z4142 u84 84)⟩,⟨⟨(R u7 Z341 7),(R Z6009 u104 104),(R u7 Z341 7),(R u7 Z341 7)⟩,(R (R Z1632 u28 28) u64 64),(R u57 Z2940 57),(R (R Z4775 u12 12) u76 76)⟩,⟨⟨(R u7 Z720 7),(R Z6882 u119 119),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1871,Z3428,Z4925⟩,⟨⟨Z976,(R Z7568 u28 28),Z976,Z976⟩,Z2213,Z3803,(R Z5209 u96 96)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z5594 u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,Z1374,Z2560,Z4402⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z6786,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,(R u102 Z1739 102),(R u63 (R u57 Z3019 57) 63),(R (R Z4817 u12 12) u76 76)⟩,⟨⟨Z774,Z7268,Z774,Z774⟩,(R u7 Z1984 7),Z3505,Z4975⟩,⟨⟨Z1072,Z7608,Z1072,Z1072⟩,Z2240,Z3866,(R (R Z5240 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5301 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u7 Z1135 7),(R Z7733 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u109 Z2334 109),(R (R (R Z3978 u12 12) u76 76) u84 84)⟩,⟨⟨(R u102 Z291 102),(R Z5670 u124 124),(R u102 Z291 102),(R u102 Z291 102)⟩,(R (R Z1496 u94 94) u125 125),(R u116 Z2647 116),(R (R (R Z4733 u12 12) u76 76) u84 84)⟩,⟨⟨(R Z621 u45 45),(R Z6831 u88 88),(R Z621 u45 45),(R Z621 u45 45)⟩,Z1799,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z4859 u12 12) u76 76)⟩,⟨⟨(R u65 Z853 65),(R Z7446 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2083,Z3645,(R Z5045 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5466 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1206 u56 56),Z7827,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u109 Z2438 109),(R (R Z4014 u12 12) u76 76)⟩,⟨⟨(R u71 Z329 71),(R Z5781 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,(R u63 Z1566 63),(R (R (R Z2767 u118 118) u119 119) u125 125),(R (R (R (R Z4755 u12 12) u76 76) u84 84) u96 96)⟩,⟨⟨(R Z678 u10 10),Z6860,(R Z678 u10 10),(R Z678 u10 10)⟩,Z1833,Z3373,(R (R (R Z4899 u12 12) u76 76) u124 124)⟩,⟨⟨Z926,Z7508,Z926,Z926⟩,(R Z2160 u10 10),Z3754,(R (R (R Z5125 u84 84) u96 96) u124 124)⟩⟩,⟨⟨⟨Z88,(R Z5530 u124 124),Z88,Z88⟩,(R u90 (R u74 Z1317 74) 90),(R u57 Z2512 57),(R (R Z4163 u84 84) u112 112)⟩,⟨⟨(R u71 Z361 71),(R Z6759 u104 104),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u1 Z1672 1),(R (R u57 Z2948 57) u61 61),(R (R Z4780 u12 12) u76 76)⟩,⟨⟨(R u71 Z733 71),(R Z6988 u88 88),(R u71 Z733 71),(R u71 Z733 71)⟩,(R u102 Z1900 102),Z3446,Z4932⟩,⟨⟨(R (R Z996 u28 28) u52 52),(R Z7588 u28 28),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,Z2223,Z3824,(R Z5222 u96 96)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R Z5612 u96 96),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,Z1385,(R Z2584 u52 52),Z4474⟩,⟨⟨(R u65 Z431 65),(R Z6792 u119 119),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u102 Z1749 102),(R u63 (R u57 Z3029 57) 63),(R (R Z4822 u12 12) u76 76)⟩,⟨⟨(R Z783 u12 12),(R Z7289 u119 119),(R Z783 u12 12),(R Z783 u12 12)⟩,(R u7 Z1992 7),Z3545,(R Z4985 u96 96)⟩,⟨⟨Z1076,Z7627,Z1076,Z1076⟩,Z2244,Z3875,(R (R Z5245 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5422,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z1146 7),(R Z7741 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R Z3994 u12 12) u76 76)⟩,⟨⟨(R u7 Z310 7),Z5698,(R u7 Z310 7),(R u7 Z310 7)⟩,(R u62 Z1509 62),(R Z2665 u119 119),(R (R (R Z4738 u12 12) u76 76) u96 96)⟩,⟨⟨(R u109 Z632 109),(R (R Z6838 u88 88) u119 119),(R u109 Z632 109),(R u109 Z632 109)⟩,Z1814,Z3319,(R (R (R Z4866 u12 12) u76 76) u124 124)⟩,⟨⟨Z864,Z7457,Z864,Z864⟩,(R u121 Z2117 121),Z3663,(R Z5063 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5495,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u57 Z1251 57),(R Z7843 u104 104),(R u57 Z1251 57),(R u57 Z1251 57)⟩,Z2458,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R u71 Z333 71),(R Z5805 u124 124),(R u71 Z333 71),(R u71 Z333 71)⟩,(R (R Z1602 u96 96) u127 127),(R u62 Z2777 62),(R (R (R Z4762 u12 12) u76 76) u84 84)⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z6866,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1848,Z3384,(R (R Z4908 u84 84) u96 96)⟩,⟨⟨Z954,(R Z7527 u28 28),Z954,Z954⟩,(R u74 Z2171 74),Z3763,(R (R Z5155 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5547,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1341,(R u121 Z2541 121),Z4206⟩,⟨⟨Z387,Z6772,Z387,Z387⟩,(R u65 Z1695 65),(R u121 Z2961 121),(R (R Z4803 u12 12) u76 76)⟩,⟨⟨(R u71 Z742 71),(R Z7217 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u109 Z1911 109),Z3470,(R Z4953 u96 96)⟩,⟨⟨Z1051,(R (R Z7592 u28 28) u104 104),Z1051,Z1051⟩,Z2230,Z3854,(R Z5228 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5623 u96 96) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1391,Z2596,Z4498⟩,⟨⟨(R u90 (R u74 Z485 74) 90),Z6802,(R u90 (R u74 Z485 74) 90),(R u90 (R u74 Z485 74) 90)⟩,(R u102 Z1755 102),(R u121 Z3059 121),(R (R (R Z4829 u12 12) u76 76) u96 96)⟩,⟨⟨(R (R Z808 u96 96) u112 112),Z7398,(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,(R u7 Z1997 7),Z3579,Z4992⟩,⟨⟨Z1088,Z7656,Z1088,Z1088⟩,Z2250,Z3879,Z5268⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5427,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z1172 71),(R (R Z7759 u28 28) u104 104),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u62 Z2364 62),(R (R (R Z3999 u12 12) u76 76) u96 96)⟩,⟨⟨(R u71 Z320 71),Z5755,(R u71 Z320 71),(R u71 Z320 71)⟩,(R u62 Z1520 62),(R u120 (R u116 Z2704 116) 120),(R (R (R Z4744 u12 12) u76 76) u112 112)⟩,⟨⟨(R u109 Z644 109),(R (R Z6843 u28 28) u104 104),(R u109 Z644 109),(R u109 Z644 109)⟩,Z1819,Z3341,(R (R (R Z4874 u12 12) u76 76) u124 124)⟩,⟨⟨(R u90 Z899 90),(R Z7469 u104 104),(R u90 Z899 90),(R u90 Z899 90)⟩,(R u121 Z2125 121),Z3691,(R (R Z5102 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5512 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u121 (R u90 Z1268 90) 121),Z2469,(R (R (R Z4043 u12 12) u76 76) u124 124)⟩,⟨⟨(R u7 Z337 7),(R (R Z5845 u112 112) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1614,(R u63 Z2840 63),(R (R Z4770 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),(R Z6875 u104 104),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u116 Z1858 116),Z3390,(R (R Z4919 u84 84) u124 124)⟩,⟨⟨(R Z967 u84 84),Z7548,(R Z967 u84 84),(R Z967 u84 84)⟩,Z2194,Z3782,(R (R (R Z5176 u84 84) u112 112) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5568 u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1364 u28 28),(R u121 Z2548 121),Z4234⟩,⟨⟨(R u1 Z404 1),Z6780,(R u1 Z404 1),(R u1 Z404 1)⟩,Z1712,(R u62 (R u57 Z2966 57) 62),(R (R Z4809 u12 12) u76 76)⟩,⟨⟨(R u71 Z749 71),(R Z7254 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z3489,(R Z4966 u96 96)⟩,⟨⟨Z1058,(R Z7600 u104 104),Z1058,Z1058⟩,Z2236,Z3861,(R Z5233 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5636 u96 96) u112 112) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1447,Z2629,(R Z4594 u112 112)⟩,⟨⟨(R Z514 u12 12),Z6810,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1762,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z4834 u12 12) u76 76) u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z7413 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z2024 u104 104) u119 119),Z3614,Z5016⟩,⟨⟨Z1102,(R Z7701 u88 88),Z1102,Z1102⟩,Z2259,Z3883,Z5273⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17070 ok17070)
